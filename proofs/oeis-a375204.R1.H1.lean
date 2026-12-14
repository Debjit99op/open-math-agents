import OMAReductions.R_oeis_a375204_R1

/-!
Source: https://github.com/lefttosolve2/open-math-agents/blob/967bb3416fd83637c00bd4428d1349660698263a/proofs/oeis-a375204.R1.H1.lean

At `3 * 4 ^ k`, every coordinate of a three-square representation is divisible by `2 ^ k`.
After dividing out, the three squares sum to `3`, so no coordinate is zero. For a smaller
input, any representation has a coordinate of absolute value less than `2 ^ k`.
-/

namespace OMA.PowRec


private theorem sq4 (x : Int) : x ^ 2 % 4 = x % 2 := by
  rw [Int.pow_succ, Int.pow_one, Int.mul_emod]
  have h : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
  rcases h with h | h | h | h <;> rw [h] <;> omega
private theorem par4 (x y z : Int) :
    (x ^ 2 + y ^ 2 + z ^ 2) % 4 = x % 2 + y % 2 + z % 2 := by
  have := sq4 x
  have := sq4 y
  have := sq4 z
  omega

/-- Each coordinate representing `3 * (2 ^ k) ^ 2` has absolute value at least `2 ^ k`. -/
private lemma coordinate_lower (k : ℕ) (x y z : ℤ)
    (h : x ^ 2 + y ^ 2 + z ^ 2 = 3 * ((2 : ℤ) ^ k) ^ 2) : (2 : ℤ) ^ k ≤ |x| := by
  induction k generalizing x y z with
  | zero =>
    have hm := par4 x y z
    rw [h] at hm
    norm_num at hm ⊢
    have := abs_pos.mpr (show x ≠ 0 by omega)
    omega
  | succ k ih =>
    have hm := par4 x y z
    rw [h, Int.pow_succ (2 : Int) k, Int.mul_pow, ← Int.mul_assoc] at hm
    change (_ * (4 : Int)) % 4 = _ at hm
    obtain ⟨X, rfl⟩ : 2 ∣ x := Int.dvd_iff_emod_eq_zero.mpr (by omega)
    obtain ⟨Y, rfl⟩ : 2 ∣ y := Int.dvd_iff_emod_eq_zero.mpr (by omega)
    obtain ⟨Z, rfl⟩ : 2 ∣ z := Int.dvd_iff_emod_eq_zero.mpr (by omega)
    rw [pow_succ (2 : ℤ) k] at h ⊢
    have hl := ih X Y Z (by nlinarith only [h])
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 2)]
    omega

end OMA.PowRec

open OMA.S_oeis_a375204 OMA.PowRec in
/-- The least possible first coordinate sets a record at `3 * 4 ^ k`. -/
theorem OMA.solution : OMA.R_oeis_a375204_R1.H1 := by
  classical
  intro k
  let t : ℕ := 2 ^ k
  let m : ℕ := 3 * t ^ 2
  have witness : ∃ y z : ℤ, (m : ℤ) = (t : ℤ) ^ 2 + y ^ 2 + z ^ 2 :=
    ⟨t, t, by dsimp [m]; ring⟩
  refine ⟨m, ?_, ?_⟩
  · have h : ∃ x : ℕ, ∃ y z : ℤ, (m : ℤ) = (x : ℤ) ^ 2 + y ^ 2 + z ^ 2 := ⟨t, witness⟩
    unfold a
    rw [dif_pos h]
    obtain ⟨y, z, hyz⟩ := Nat.find_spec h
    have hl := coordinate_lower k (Nat.find h : ℤ) y z (by
      simpa [m, t] using hyz.symm)
    rw [abs_of_nonneg (by positivity)] at hl
    have eq : Nat.find h = t := le_antisymm (Nat.find_min' h witness) (by exact_mod_cast hl)
    simp [t, eq]
  · intro j hj
    unfold a
    split_ifs with h
    · obtain ⟨y, z, hyz⟩ := Nat.find_spec h
      have hy : Nat.find h ≤ y.natAbs := Nat.find_min' h ⟨Nat.find h, z, hyz.trans (by
        rw [Int.natCast_natAbs, sq_abs]; ring)⟩
      have hz : Nat.find h ≤ z.natAbs := Nat.find_min' h ⟨y, Nat.find h, hyz.trans (by
        rw [Int.natCast_natAbs, sq_abs]; ring)⟩
      by_contra! hl
      have hsquare {u : ℤ} (hu : Nat.find h ≤ u.natAbs) : ((2 : ℤ) ^ k) ^ 2 ≤ u ^ 2 := by
        rw [← sq_abs u, ← Int.natCast_natAbs]
        exact pow_le_pow_left₀ (by positivity) (hl.trans (by exact_mod_cast hu)) 2
      have hsmall : (j : ℤ) < 3 * ((2 : ℤ) ^ k) ^ 2 := by exact_mod_cast hj
      nlinarith only [hyz, hsmall, hsquare hy, hsquare hz,
        pow_le_pow_left₀ (by positivity) hl 2]
    · exact lt_of_lt_of_le (show (-1 : ℤ) < 0 by decide) (by positivity)

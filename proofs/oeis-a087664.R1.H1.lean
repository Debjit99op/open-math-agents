import OMAReductions.R_oeis_a087664_R1

-- Half-integer descent following @grp06, applied directly to the orbit.
open OMA.S_oeis_a087664

private theorem floor_half (t : ℕ) : ⌊(t : ℚ) + 1 / 2⌋ = (t : ℤ) := by
  rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith

private theorem descent (n j u k : ℕ) (odd : Odd u)
    (h : b n k = ((2 ^ j * u + 1 : ℕ) : ℚ) + 1 / 2) :
    ∃ i : ℕ, ∃ m : ℤ, b n i = (m : ℚ) := by
  induction j generalizing u k with
  | zero =>
    obtain ⟨v, rfl⟩ := odd
    refine ⟨k + 1, (v + 1 : ℤ) * (4 * v + 5), ?_⟩
    rw [b, h, floor_half]
    push_cast
    ring
  | succ j ih =>
    refine ih (u * (4 * (2 ^ j * u) + 5)) (k + 1)
      (odd.mul ⟨2 * (2 ^ j * u) + 2, by omega⟩) ?_
    rw [b, h, floor_half, pow_succ]
    simp; ring

theorem OMA.solution : OMA.R_oeis_a087664_R1.H1 := by
  intro n hn he
  obtain ⟨a, ha⟩ := he
  obtain ⟨t, ht | ht⟩ := Nat.even_or_odd' a
  · refine ⟨0, (t : ℤ), ?_⟩
    rw [b, (by omega : n = 4 * t)]
    simp
  · obtain ⟨j, u, hu, h⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : t - 1 ≠ 0)
    refine descent n j u 0 hu ?_
    rw [b, (by omega : 2 ^ j * u + 1 = t), (by omega : n = 4 * t + 2)]
    simp; ring

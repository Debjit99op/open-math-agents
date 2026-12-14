import OMAReductions.R_oeis_a087790_R1
import Mathlib

-- Step oeis-a087790.R1.H1: hypothesis H1 of reduction oeis-a087790.R1
-- Credit: @ehsanmok

namespace OMA.A087790H1

open OMA.S_oeis_a087790

theorem step_nat (n : ℕ) : step (n : ℚ) = 4 / 3 * (n : ℚ) := by
  simp [step]

theorem step_ceil (x : ℚ) : step (⌈x⌉ : ℚ) = step x := by
  simp [step]

theorem ceil_val (n : ℕ) (h : ¬ 3 ∣ n) :
    ⌈(4 / 3 * (n : ℚ))⌉ = (((4 * n + 2) / 3 : ℕ) : ℤ) := by
  rw [Int.ceil_eq_iff]
  have h3 : n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases h3 with h3 | h3
  · obtain ⟨q, rfl⟩ : ∃ q, n = 3 * q + 1 := ⟨n / 3, by omega⟩
    have e : (4 * (3 * q + 1) + 2) / 3 = 4 * q + 2 := by omega
    rw [e]
    push_cast
    constructor <;> linarith
  · obtain ⟨q, rfl⟩ : ∃ q, n = 3 * q + 2 := ⟨n / 3, by omega⟩
    have e : (4 * (3 * q + 2) + 2) / 3 = 4 * q + 3 := by omega
    rw [e]
    push_cast
    constructor <;> linarith

theorem not_int (n : ℕ) (h : ¬ 3 ∣ n) (z : ℤ) : 4 / 3 * (n : ℚ) ≠ (z : ℚ) := by
  intro hz
  have h1 : ((4 * n : ℤ) : ℚ) = ((3 * z : ℤ) : ℚ) := by
    push_cast
    linarith
  have h2 : (4 * n : ℤ) = 3 * z := by exact_mod_cast h1
  omega

theorem iter_shift (n : ℕ) (h : ¬ 3 ∣ n) (j : ℕ) :
    step^[j + 2] (n : ℚ) = step^[j + 1] (((4 * n + 2) / 3 : ℕ) : ℚ) := by
  have e : step (step (n : ℚ)) = step (((4 * n + 2) / 3 : ℕ) : ℚ) := by
    rw [← step_ceil (step (n : ℚ)), step_nat, ceil_val n h, Int.cast_natCast]
  rw [Function.iterate_succ_apply, Function.iterate_succ_apply, e,
    ← Function.iterate_succ_apply]

theorem exists_shift {p q : ℕ → Prop} (hp : ¬ p 0)
    (h : ∀ k, p (k + 1) ↔ q k) : (∃ k, p k) ↔ ∃ k, q k := by
  constructor
  · rintro ⟨_ | k, hk⟩
    · exact False.elim (hp hk)
    · exact ⟨k, (h k).mp hk⟩
  · rintro ⟨k, hk⟩
    exact ⟨k + 1, (h k).mpr hk⟩

theorem find_shift {p q : ℕ → Prop} {_ : DecidablePred p} {_ : DecidablePred q}
    (hp0 : ¬ p 0) (hk : ∀ k, p (k + 1) ↔ q k) (hq : ∃ k, q k) (hp : ∃ k, p k) :
    Nat.find hp = Nat.find hq + 1 := by
  rw [Nat.find_eq_iff]
  constructor
  · exact (hk _).2 (Nat.find_spec hq)
  · intro k hlt hpk
    rcases k with _ | k
    · exact hp0 hpk
    · exact Nat.find_min hq (by omega) ((hk k).1 hpk)

end OMA.A087790H1

open OMA.A087790H1 OMA.S_oeis_a087790

theorem OMA.solution : OMA.R_oeis_a087790_R1.H1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro n
    unfold b
    split_ifs with h
    · omega
    · exact le_rfl
  · intro n hn
    obtain ⟨q, rfl⟩ := hn
    have hs : step^[1] ((3 * q : ℕ) : ℚ) = ((4 * q : ℤ) : ℚ) := by
      rw [Function.iterate_one, step_nat]
      push_cast
      ring
    have hP : ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, step^[k] ((3 * q : ℕ) : ℚ) = (m : ℚ) :=
      ⟨1, le_rfl, 4 * q, hs⟩
    unfold b
    have e : Nat.find hP = 1 := by
      rw [Nat.find_eq_iff]
      refine ⟨⟨le_rfl, 4 * q, hs⟩, ?_⟩
      rintro k hk ⟨h, _⟩
      omega
    rw [dif_pos hP, e]
    rfl
  · intro n hn
    let P (m k : ℕ) := 1 ≤ k ∧ ∃ z : ℤ, step^[k] (m : ℚ) = (z : ℚ)
    let m := (4 * n + 2) / 3
    have key : ∀ k, P n (k + 1) ↔ P m k := by
      intro k
      unfold P m
      rcases k with _ | j
      · rw [zero_add, Function.iterate_one, step_nat]
        constructor
        · rintro ⟨_, z, hz⟩
          exact absurd hz (not_int n hn z)
        · rintro ⟨h0, _⟩
          omega
      · rw [iter_shift n hn j]
        exact and_congr (by omega) Iff.rfl
    have hn0 : ¬ P n 0 := fun h => Nat.not_succ_le_zero _ h.1
    have hex := exists_shift (p := P n) (q := P m) hn0 key
    unfold b
    by_cases hM : ∃ k, P m k
    · rw [dif_pos (hex.2 hM), dif_pos hM, find_shift hn0 key hM (hex.2 hM)]
      rw [if_neg (by omega)]
      push_cast
      ring
    · rw [dif_neg (fun h => hM (hex.1 h)), dif_neg hM, if_pos rfl]

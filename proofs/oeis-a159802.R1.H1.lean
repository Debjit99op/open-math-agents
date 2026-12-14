import OMAReductions.R_oeis_a159802_R1
import Mathlib

/-! The finite range `1 ≤ m ≤ 500`: a kernel search for a prime `4 m ^ 2 + 1 + k` with `k < 2 m`,
using a trial-division primality test proved equal to `Nat.Prime`. -/

namespace A159802H1

def go (n : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | d, f+1 => if n < d*d then true else if n % d = 0 then false else go n (d+1) f

lemma go_sound (n : ℕ) : ∀ f d, n < (d+f)*(d+f) →
    go n d f = true → ∀ m, d ≤ m → m*m ≤ n → ¬ m ∣ n := by
  intro f
  induction f with
  | zero =>
    intro d h _ m hm hs
    exact absurd (Nat.le_trans (Nat.mul_le_mul hm hm) hs) (Nat.not_le_of_lt h)
  | succ f ih =>
    intro d h hg m hm hs hd
    have hle := Nat.le_trans (Nat.mul_le_mul hm hm) hs
    rw [go, if_neg (Nat.not_lt_of_ge hle)] at hg
    split at hg
    · contradiction
    · rcases Nat.eq_or_lt_of_le hm with rfl | ht
      · exact ‹n % d ≠ 0› (Nat.mod_eq_zero_of_dvd hd)
      · exact ih (d+1) (by rw [show d+1+f = d+(f+1) by omega]; exact h) hg m ht hs hd

def ptest (n : ℕ) : Bool := 2 ≤ n && go n 2 n

lemma ptest_sound (n : ℕ) (h : ptest n = true) : n.Prime := by
  rw [ptest, Bool.and_eq_true, decide_eq_true_iff] at h
  rw [Nat.prime_def_le_sqrt]
  exact ⟨h.1, fun m hm hs => go_sound n n 2 (by nlinarith) h.2 m hm (Nat.le_sqrt.mp hs)⟩

def chk (m : ℕ) : Bool := (List.range (min (2 * m) 100)).any fun k => ptest (4 * m ^ 2 + 1 + k)

lemma chk_sound (m : ℕ) (h : chk m = true) :
    ∃ p : ℕ, Nat.Prime p ∧ 4 * m ^ 2 + 1 ≤ p ∧ p < (2 * m + 1) ^ 2 - 2 * m := by
  simp only [chk, List.any_eq_true, List.mem_range] at h
  obtain ⟨k, hk, hp⟩ := h
  have := Nat.lt_of_lt_of_le hk (Nat.min_le_left _ _)
  refine ⟨4 * m ^ 2 + 1 + k, ptest_sound _ hp, by omega, ?_⟩
  have : (2 * m + 1) ^ 2 = 4 * m ^ 2 + 4 * m + 1 := by ring
  omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem block (b : ℕ) (hb : b < 50) :
    (List.range' (b * 10 + 1) 10).all chk = true := by
  interval_cases b
  all_goals decide +kernel

end A159802H1

theorem OMA.solution : OMA.R_oeis_a159802_R1.H1 := by
  intro m hm1 hm
  apply A159802H1.chk_sound
  apply List.all_eq_true.mp (A159802H1.block ((m-1)/10) (by omega))
  exact List.mem_range'_1.mpr ⟨by omega, by omega⟩

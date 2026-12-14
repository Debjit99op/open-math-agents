import OMAReductions.R_oeis_a227908_R1
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7a8ef54539f242e035eb7cfef50e12276d7cb252/proofs/oeis-a227908.R1.H1.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0d42acadff35d56c841ef854cab1103b4c554678/proofs/oeis-a231725.R1.H1.lean (via LTS Wiki)
namespace OMA.Auto
def pl : Nat → Nat → Nat → Bool
  | 0, x, d => Nat.blt x (d * d)
  | f + 1, x, d => Nat.blt x (d * d) || (Nat.blt 0 (x % d) && pl f x (d + 1))

theorem pl_sound : ∀ f x d, pl f x d = true → ∀ m, d ≤ m → m * m ≤ x → ¬m ∣ x := by
  intro f
  induction f with
  | zero =>
    intro x d h m hm hs
    simp only [pl, Nat.blt_eq] at h
    exact absurd (Nat.le_trans (Nat.mul_le_mul hm hm) hs) (Nat.not_le_of_gt h)
  | succ f ih =>
    intro x d h m hm hs
    simp only [pl, Bool.or_eq_true, Nat.blt_eq, Bool.and_eq_true] at h
    rcases h with h | ⟨hp, h⟩
    · exact absurd (Nat.le_trans (Nat.mul_le_mul hm hm) hs) (Nat.not_le_of_gt h)
    rcases Nat.eq_or_lt_of_le hm with rfl | hl
    · exact fun hd => (Nat.ne_of_gt hp) (Nat.mod_eq_zero_of_dvd hd)
    exact ih x _ h m hl hs

def pr (x : Nat) := Nat.blt 1 x && pl x x 2
theorem pr_prime (x : Nat) (h : pr x = true) : Nat.Prime x := by
  simp only [pr, Bool.and_eq_true, Nat.blt_eq] at h
  exact Nat.prime_def_le_sqrt.mpr ⟨h.1, fun m hm hs => pl_sound x x 2 h.2 m hm (Nat.le_sqrt.mp hs)⟩
end OMA.Auto
set_option maxHeartbeats 0 in
set_option maxRecDepth 9999 in
open OMA.Auto in
theorem OMA.solution : OMA.R_oeis_a227908_R1.H1 := λ n a b c => ((by decide +kernel : ∀ n ≤ 643, 1 ≤ n → n ∉ ({1, 16, 292} : Finset ℕ) → ∃ p ∈ [131, 31, 41, 211, 181, 3, 19, 53, 61, 71, 29, 101, 223, 311, 151, 7, 43, 281, 599, 241, 331, 5, 11, 439, 503, 103, 251, 271, 139, 191, 769, 821, 37, 47, 449, 2, 13, 17, 73, 107, 421, 461, 541, 601], p < 2 * n ∧ pr (2 * n - p) = true ∧ pr ((p - 1) ^ 2 + (2 * n - p) ^ 2) = true ∧ pr p = true) n c a b).elim λ p h => ⟨p, 2 * n - p, pr_prime _ h.2.2.2.2, pr_prime _ h.2.2.1, by have := h.2.1; omega, pr_prime _ h.2.2.2.1⟩

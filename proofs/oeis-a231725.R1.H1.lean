import OMAReductions.R_oeis_a231725_R1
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

def pr (x : Nat) := pl x x 2
theorem pr_prime (x : Nat) (hx : 2 ≤ x) (h : pr x = true) : Nat.Prime x :=
  Nat.prime_def_le_sqrt.mpr ⟨hx, fun m hm hs => pl_sound x x 2 h m hm (Nat.le_sqrt.mp hs)⟩
end OMA.Auto
set_option maxHeartbeats 0 in
set_option maxRecDepth 9999 in
open OMA.Auto in
theorem OMA.solution : OMA.R_oeis_a231725_R1.H1 := λ n a b => ((by decide +kernel : ∀ n ≤ 73, 3 < n → ∃ k ∈ [1, 2, 3, 4, 5, 8, 10, 11, 22], 0 < k ∧ k < n ∧ pr (n + k + 2 ^ k) = true) n b a).elim λ k h => ⟨k, h.2.1, h.2.2.1, pr_prime _ (Nat.le_trans (Nat.le_trans (by decide : 2 ≤ 4) a) (Nat.le_trans (Nat.le_add_right n k) (Nat.le_add_right _ _))) h.2.2.2⟩

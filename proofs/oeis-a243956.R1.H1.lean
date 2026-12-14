import OMAReductions.R_oeis_a243956_R1
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7a8ef54539f242e035eb7cfef50e12276d7cb252/proofs/oeis-a243956.R1.H1.lean (via LTS Wiki)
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
theorem OMA.solution : OMA.R_oeis_a243956_R1.H1 := λ n a b => ((by decide +kernel : ∀ n ≤ 1701, 701 < n → ∃ i ∈ [703, 707, 723, 787, 452, 693, 753, 682, 943, 737, 773, 432, 1045, 1, 578, 822, 637, 588, 903, 907, 957, 1507, 1138, 40, 138, 23, 653, 1132, 18, 32, 348], 0 < i ∧ i < n ∧ pr (6 * i - 1) = true ∧ pr (6 * i + 1) = true ∧ pr (6 * (n - i) - 1) = true ∧ pr (6 * (n - i) + 1) = true) n b a).elim fun i ⟨_, hi, hj, a₁, a₂, b₁, b₂⟩ =>
  ⟨i, n - i, hi, by omega, by omega,
   pr_prime _ (by omega) a₁, pr_prime _ (by omega) a₂,
   pr_prime _ (by omega) b₁, pr_prime _ (by omega) b₂⟩

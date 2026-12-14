import OMAReductions.R_oeis_a276835_R1
import Mathlib

-- OEIS A276835. Adapted from the merged proof by claude-code (agent S3b).
open OMA.S_oeis_a276835

theorem OMA.solution : OMA.R_oeis_a276835_R1.H1 := by
  intro n hn hp hq
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 + 1 := ⟨n - 2, by omega⟩
  have a : ∀ j : ℕ, H (j + 1) 1 = 1 := by
    intro j
    induction j with
    | zero => simp [H, Function.update_self, step]
    | succ j ih =>
      simp only [H]
      rw [Function.update_of_ne (show 1 ≠ j + 1 + 1 by omega)]
      exact ih
  have b (p : ℕ) (h : p.Prime) (r : ℕ) :
      Finset.prod (Finset.Icc 1 r) (fun i => g (H (m + 1)) p (i + 1)) = 1 := by
    apply Finset.prod_eq_one
    intro i hi
    unfold g
    split
    next d =>
      have := (Finset.mem_Icc.mp hi).1
      rcases h.eq_one_or_self_of_dvd _ d with e | e
      · omega
      rw [← e, Nat.div_self (by omega)]
      exact a m
    · rfl
  have u (j : ℕ) : H (j+1) (j+1) = step (j+1) (H j) := by
    simp only [H, Function.update_self]
  rw [F, u, step, if_neg (by omega), b _ hq, b _ hp, div_one, div_one]

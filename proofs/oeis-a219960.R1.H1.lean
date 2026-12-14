import OMAReductions.R_oeis_a219960_R1
import Mathlib

-- Step oeis-a219960.R1.H1
-- Credit: @faddat

open OMA.S_oeis_a219960

set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a219960_R1.H1 := by
  have check : ∀ n, n < 101 → g^[10] n = 0 ∧ ∀ k, k < 10 → g^[k] n ≤ 800 := by
    decide +kernel
  intro n hn
  obtain ⟨h, b⟩ := check n (by omega)
  refine ⟨800, fun k => ?_⟩
  by_cases hk : k < 10
  · exact b k hk
  · rw [← Nat.sub_add_cancel (Nat.le_of_not_gt hk), Function.iterate_add_apply, h,
        Function.iterate_fixed (show g 0 = 0 by decide)]
    decide

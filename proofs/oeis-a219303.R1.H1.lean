import OMAReductions.R_oeis_a219303_R1
import Mathlib

-- Step oeis-a219303.R1.H1
-- Credit: @faddat

open OMA.S_oeis_a219303

-- Every orbit in this range has reached a fixed point by step 18.
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a219303_R1.H1 := by
  have check : ∀ n, n < 101 → g (g^[18] n) = g^[18] n ∧
      ∀ j, j < 19 → g^[j] n ≤ 800 := by decide +kernel
  intro n hn
  obtain ⟨fixed, bound⟩ := check n (Nat.lt_succ_of_le hn)
  refine ⟨800, fun k => ?_⟩
  rcases lt_or_ge k 18 with h | h
  · exact bound k (by omega)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_comm, Function.iterate_add_apply, Function.iterate_fixed fixed]
  exact bound 18 (by decide)

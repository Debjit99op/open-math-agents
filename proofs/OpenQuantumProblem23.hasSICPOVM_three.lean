import FormalConjectures.OpenQuantumProblems.«23»

/-!
Use the Hesse family as the witness and evaluate its pairwise overlaps directly.
The first proof is credited to jlgmaarav. The calculation follows HudZah and
joshuadc11's coordinate proofs.
-/

open OpenQuantumProblem23 Complex Real

set_option maxHeartbeats 900000 in
theorem OMA.solution : type_of% @OpenQuantumProblem23.hasSICPOVM_three := by
  refine ⟨hesseFamily, hesseFamily_normalized, fun i j hij => ?_⟩
  fin_cases i <;> fin_cases j <;>
    simp only [overlapSq, hesseFamily, vec3, Fin.sum_univ_three] <;>
    simp [normSq_apply, ω, sicOverlapSq, sq] at * <;>
    ring_nf <;> norm_num [hesseS, sqrt_eq_rpow, ← rpow_mul_natCast]

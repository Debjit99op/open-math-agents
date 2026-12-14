import OMAReductions.R_oeis_a341362_R1
import Mathlib

open OMA.S_oeis_a341362

private def hitsOne : Nat → Nat → Bool
  | 0, n => n == 1
  | k + 1, n => n == 1 || hitsOne k (collatz n)

private theorem soundHits (k n : Nat) (h : hitsOne k n = true) :
    ∃ t, Nat.iterate collatz t n = 1 := by
  induction k generalizing n with
  | zero => exact ⟨0, beq_iff_eq.mp h⟩
  | succ k ih =>
    simp only [hitsOne, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with e | e
    · exact ⟨0, e⟩
    obtain ⟨t, ht⟩ := ih _ e
    exact ⟨t + 1, ht⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a341362_R1.H1 := by
  intro n hn lt
  have h : (List.range 999).all (fun i => hitsOne 178 (i + 1)) = true := by decide +kernel
  cases n with
  | zero => omega
  | succ i => exact soundHits 178 _ (List.all_eq_true.mp h i (List.mem_range.mpr (by omega)))

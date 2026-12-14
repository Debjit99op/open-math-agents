import OMAReductions.R_oeis_a014701_R1
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7a8ef54539f242e035eb7cfef50e12276d7cb252/proofs/oeis-a014701.R1.H1.lean
namespace OMA.W2A014701
open OMA.S_oeis_a014701

lemma chain_map : ∀ s : List ℕ, stepChain s → stepChain (s.map (2 * ·))
  | [], _ => trivial
  | [_], _ => trivial
  | u :: v :: r, h => by
    obtain ⟨h1, h2⟩ := h
    refine ⟨?_, chain_map (v :: r) h2⟩
    rcases h1 with h1 | h1 <;> simp [h1]

lemma sum_map (s : List ℕ) : (s.map (2 * ·)).sum = 2 * s.sum := by
  induction s with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.sum_cons, ih]; omega

lemma valid_one (s : List ℕ) (h : validSteps s) : validSteps (1 :: s.map (2 * ·)) := by
  match s, h with
  | [], _ => exact ⟨rfl, trivial⟩
  | x :: xs, h =>
    obtain ⟨rfl, hc⟩ := h
    exact ⟨rfl, Or.inr rfl, chain_map (1 :: xs) hc⟩

end OMA.W2A014701

open OMA.S_oeis_a014701 OMA.W2A014701 in
theorem OMA.solution : OMA.R_oeis_a014701_R1.H1 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n = 0
    · subst n
      exact ⟨[], trivial, rfl, by rw [chandah]; simp⟩
    obtain ⟨s, hs, e, l⟩ := ih ((n+1)/2-1) (by omega)
    have v := valid_one s hs
    rw [show (n+1)/2-1+1 = (n+1)/2 by omega] at l
    by_cases p : (n+1)%2 = 0
    · refine ⟨1 :: s.map (2 * ·), v, ?_, ?_⟩
      · rw [List.sum_cons, sum_map]; omega
      · rw [List.length_cons, List.length_map, chandah, l, if_neg (by omega), if_pos p]
    · refine ⟨1 :: 1 :: s.map (2 * ·), ⟨rfl, Or.inl rfl, v.2⟩, ?_, ?_⟩
      · rw [List.sum_cons, List.sum_cons, sum_map]; omega
      · rw [List.length_cons, List.length_cons, List.length_map, chandah, l, if_neg (by omega), if_neg p]

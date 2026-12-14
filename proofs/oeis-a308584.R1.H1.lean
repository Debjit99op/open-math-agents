import OMAReductions.R_oeis_a308584_R1

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a308584_R1.H1 := by
  let w (i : Fin 200) :=
    let k := 6587552810277807537365663485922832975492058772363051528068372592679261022286711541890812258612171618401548805870226024764528272540722060188783515073336076997864117822887150291746673675272935077269611289734765880725087250681551418807606287219289734319141844549834946098525678769117407729641147852050825168216942767633176839 / 41 ^ i.val % 41
    let a := k % 9
    let c := k / 9 % 4
    let d := k / 36
    let b := Nat.sqrt (8 * (i.val + 1 - a * (a + 1) / 2 - 5 ^ c * 8 ^ d) + 1) / 2
    (a, b, c, d)
  have h : ∀ i : Fin 200, (w i).1 * ((w i).1 + 1) / 2 +
      (w i).2.1 * ((w i).2.1 + 1) / 2 + 5 ^ (w i).2.2.1 * 8 ^ (w i).2.2.2 =
        i.val + 1 := by
    unfold w
    decide +kernel
  intro n hn hpos
  let i : Fin 200 := ⟨n - 1, by omega⟩
  exact ⟨(w i).1, (w i).2.1, (w i).2.2.1, (w i).2.2.2,
    (h i).trans (Nat.sub_add_cancel hpos)⟩

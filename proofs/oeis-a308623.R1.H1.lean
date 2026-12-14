import OMAReductions.R_oeis_a308623_R1

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a308623_R1.H1 := by
  let w (i : Fin 200) :=
    let k := 110633323161845260249573830219133567533958523566198298003642557536331618691532928091046268828687536871237568302278151467845676552828772501285561038771521307122392141126783022022201870988458409340166822054691758901576076660232300231215721768473453979843835805850655252046355184404880019165820630203571019005379497052734811817566503013372552060228474813032797567261014900 / 70 ^ i.val % 70
    let a := k % 9
    let c := k / 9
    let b := Nat.sqrt (8 * (i.val + 1 - a * (a + 1) / 2 - 2 ^ c) + 1) / 2
    (a, b, c)
  have h : ∀ i : Fin 200, (w i).1 * ((w i).1 + 1) / 2 +
      (w i).2.1 * ((w i).2.1 + 1) / 2 + 2 ^ (w i).2.2 =
        i.val + 1 := by
    unfold w
    decide +kernel
  intro n hn hpos
  let i : Fin 200 := ⟨n - 1, by omega⟩
  exact ⟨(w i).1, (w i).2.1, (w i).2.2, 0,
    by simpa using ((h i).trans (Nat.sub_add_cancel hpos)).symm⟩

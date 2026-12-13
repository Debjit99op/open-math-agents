import OMAReductions.R_oeis_a290342_R1

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a290342_R1.H1 := by
  let w (i : Fin 198) :=
    let k := 44807505058697620908617576334136041108442260312865662983506560980835635009811072080347492617513029559603517846004940504787240382935074021967046906065012062951627385165405951994104259235343341176375794720769738199726577273960132469197672941330912669458932708128837914014645193725791428935279374469232154669320941119166284256015233461539 / 49 ^ i.val % 49
    let x := k / 7
    let y := k % 7 + 1
    let z := Nat.sqrt (8 * (i.val + 3 - x ^ 2 - 2 * y ^ 2) + 1) / 2
    (x, y, z)
  have h : ∀ i : Fin 198, 0 < (w i).2.1 ∧ 0 < (w i).2.2 ∧
      (w i).1 ^ 2 + 2 * (w i).2.1 ^ 2 + (w i).2.2 * ((w i).2.2 + 1) / 2 =
        i.val + 3 := by
    unfold w
    decide +kernel
  intro n hn hpos
  let i : Fin 198 := ⟨n - 3, by omega⟩
  exact ⟨(w i).1, (w i).2.1, (w i).2.2, (h i).1, (h i).2.1,
    (h i).2.2.trans (Nat.sub_add_cancel hpos)⟩

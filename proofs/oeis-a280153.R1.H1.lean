import OMAReductions.R_oeis_a280153_R1

-- Step oeis-a280153.R1.H1: hypothesis H1 of reduction oeis-a280153.R1
-- Credit: @josusanmartin

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a280153_R1.H1 := by
  -- Digit i encodes x - 1, y, and k for n = i + 2.
  let w (i : Fin 199) :=
    let d := 170592269486062629261514985100838188259959260446214775531971669879999542541722745488343874047815564406473067386406027123225824520532770860458402729964768218796664576265956761818332918135309692297739256319817733745326790581922541403708911446755145646954229616422198852388276982881442114002678991298810439918643691304145313147382030774985880115671103114782889188153168586783990 / 77 ^ i.val % 77
    let x := d % 5 + 1
    let y := d / 5 % 5
    let k := d / 25
    let z := Nat.sqrt (i.val + 2 - x ^ 3 - 2 * y ^ 3 - 4 ^ k)
    (x, y, z, k)
  have h : ∀ i : Fin 199, 0 < (w i).1 ∧
      i.val + 2 = (w i).1 ^ 3 + 2 * (w i).2.1 ^ 3 + (w i).2.2.1 ^ 2 + 4 ^ (w i).2.2.2 := by
    unfold w
    decide +kernel
  intro n hn h1
  let i : Fin 199 := ⟨n - 2, by omega⟩
  exact ⟨(w i).1, (w i).2.1, (w i).2.2.1, (w i).2.2.2, (h i).1,
    (Nat.sub_add_cancel h1).symm.trans (h i).2⟩

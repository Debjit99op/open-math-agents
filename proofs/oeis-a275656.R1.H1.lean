import OMAReductions.R_oeis_a275656_R1

-- Step oeis-a275656.R1.H1: hypothesis H1 of reduction oeis-a275656.R1
-- Credit: @kingwarthur

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a275656_R1.H1 := by
  -- Digit i encodes x, y, and k for n = i + 1.
  let w (i : Fin 200) :=
    let d := 1304097344657441191434006021051008987360237056246590463332126341281346003366894378914447451004340921650099439375133629867933506757249326271344067147720150991900955024871779363947005433682576342544360474272911043979399418560037062065840871879095813000473756458105411926231376085992570242901323629246133986855813288841433048241451592150443638698253348145529246179130987745451771928310012832435250879108867535822425357283659814416685769539678425983985238928450577848093895888664925565668287 / 271 ^ i.val % 271
    let x := d % 9
    let y := d / 9 % 10
    let k := d / 90
    let z := Nat.sqrt (i.val + 1 - 4 ^ k * (1 + x ^ 2 + y ^ 2))
    (k, x, y, z)
  have h : ∀ i : Fin 200, (w i).2.1 ≤ (w i).2.2.1 ∧
      (w i).2.2.1 ≤ (w i).2.2.2 ∧
      4 ^ (w i).1 * (1 + (w i).2.1 ^ 2 + (w i).2.2.1 ^ 2) +
        (w i).2.2.2 ^ 2 = i.val + 1 := by
    unfold w
    decide +kernel
  intro n hn hpos
  let i : Fin 200 := ⟨n - 1, by omega⟩
  exact ⟨(w i).1, (w i).2.1, (w i).2.2.1, (w i).2.2.2, (h i).1, (h i).2.1,
    (h i).2.2.trans (Nat.sub_add_cancel hpos)⟩

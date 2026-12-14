import OMAReductions.R_oeis_a262956_R1

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a262956_R1.H1 := by
  -- Each base-48 digit encodes x and w. Recover y from the larger residual.
  let witness (i : Fin 300) :=
    let k := 602208873620316261269742721615811700586977816325319847349691806576909238896220737404452715771292906349352197482065975033894693595402376249588558218199573662565350755761209982536914369599621420431921123874411325316753779045637036471179215330543225805991294126216454748724075512615863455278988174853117287103413305140448848065469669715838536541177448170516294119398791191263151267795408709385255642781050068961046415003978381936551148814084909425554322808854197470920737511538150394726287658585195393024 / 48 ^ i.val % 48
    let x := k / 16
    let w := k % 16
    let y := (Nat.sqrt (8 * (i.val + 2 - x ^ 4 - w ^ 2) + 1) - 1) / 2
    (x, w, y)
  have checked : ∀ i : Fin 300,
      0 < (witness i).2.2 ∧
      let sum := (witness i).1 ^ 4 + (witness i).2.1 ^ 2 +
        (witness i).2.2 * ((witness i).2.2 + 1) / 2
      (i.val + 1 = sum ∨ i.val + 1 + 1 = sum) := by
    unfold witness
    decide +kernel
  intro n hn hpos
  let i : Fin 300 := ⟨n - 1, by omega⟩
  have hi : i.val + 1 = n := Nat.sub_add_cancel hpos
  exact ⟨(witness i).1, (witness i).2.1, (witness i).2.2, (checked i).1,
    by simpa only [hi] using (checked i).2⟩

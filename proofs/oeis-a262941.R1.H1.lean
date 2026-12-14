import OMAReductions.R_oeis_a262941_R1

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a262941_R1.H1 := by
  -- Each digit encodes k - 1, x and y. Invert the triangular number to recover z.
  let witness (i : Fin 200) :=
    let d := 213640644050048462242630796096904008211226806812628237313426362883337282194883636704315760860861834215149416990068810053996833470910969190784108731308561871752359342657963448355692729077005150294749342883012469015656081133629517594868239516354541054940949487644077465041325429797937145477185804370399707695301667088864646781083372636806120356 / 51 ^ i.val % 51
    let k := d % 2 + 1
    let x := d / 2 % 4
    let y := d / 8
    let z := (Nat.sqrt (8 * (i.val + 1 - x ^ 4 - 2 ^ k * y ^ 2) + 1) - 1) / 2
    (k, x, y, z)
  have checked : ∀ i : Fin 200,
      let (k, x, y, z) := witness i
      (k = 1 ∨ k = 2) ∧ 0 < z ∧
      i.val + 1 = x ^ 4 + 2 ^ k * y ^ 2 + z * (z + 1) / 2 := by
    unfold witness
    decide +kernel
  intro n hn hpos
  let i : Fin 200 := ⟨n - 1, by omega⟩
  have hi : i.val + 1 = n := Nat.sub_add_cancel hpos
  rewrite [← hi]
  exact ⟨(witness i).1, (witness i).2.1, (witness i).2.2.1, (witness i).2.2.2, checked i⟩

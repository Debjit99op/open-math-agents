import OMAReductions.R_oeis_a302983_R1

-- Step oeis-a302983.R1.H1: hypothesis H1 of reduction oeis-a302983.R1
-- Credit: @prathameshnium

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a302983_R1.H1 := by
  -- Each list entry encodes y, z, and w for a candidate square offset.
  let decode (n d : Nat) :=
    let y := d % 23
    let z := d / 23 % 10
    let w := d / 230
    let s := 2 * y ^ 2 + 2 ^ z + 3 * 2 ^ w
    ((n - s).sqrt, y, z, w, s)
  let f (n : Nat) := ([0, 1, 2, 254, 29, 75, 47, 255, 24, 48, 69, 299, 25, 253, 278, 771, 3, 323, 49, 71, 93, 26, 94, 279, 324, 529, 72, 256, 509, 4, 463, 692, 27, 345, 50, 115, 302, 257, 280, 303, 73, 575, 762, 409, 464, 510, 533, 920, 5, 547, 1283, 258, 774, 866, 297, 28, 527, 1167, 118, 308, 928, 96, 328, 379, 704, 1164, 37, 340] : List Nat).find? fun d =>
    let t := decode n d
    t.1 ^ 2 + t.2.2.2.2 == n
  let g (n : Nat) := decode n ((f n).getD 0)
  have h : ∀ i : Fin 997,
      i.val + 4 = (g (i.val + 4)).1 ^ 2 + 2 * (g (i.val + 4)).2.1 ^ 2 +
        2 ^ (g (i.val + 4)).2.2.1 + 3 * 2 ^ (g (i.val + 4)).2.2.2.1 := by
    unfold g f decode
    decide +kernel
  intro n hn hn'
  let i : Fin 997 := ⟨n - 4, by omega⟩
  have hi : i.val + 4 = n := Nat.sub_add_cancel hn
  rw [← hi]
  let t := g (i.val + 4)
  exact ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, h i⟩

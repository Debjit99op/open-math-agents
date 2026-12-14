import OMAReductions.R_oeis_a075248_R1

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a075248_R1.H1 := by
  let f (i : Fin 299) :=
    let n := i.val + 2
    let d := 900423646683365419869894546767314672066680056757667474919173176650340644441742165880006454877355413632122989231408593466684276343287638361494735276141883243104857806026150993904069336588561552323999619120884124896279976662048574557826891505052767327652206115217200070981268247330429622646699257191216816325743056072409931532785847366427591033838875353355628127517256422658982522273431654210707687795151 / 31 ^ i.val % 31
    let x := n / 5 + d % 3 + 1
    let y := n * x / (5 * x - n) + d / 3 + 1
    (x, y, n * x * y / (5 * x * y - n * (x + y)))
  have h : ∀ i : Fin 299,
      let (x, y, z) := f i
      0 < x ∧ 0 < y ∧ 0 < z ∧
      5 * x * y * z = (i.val + 2) * (x * y + y * z + z * x) := by
    unfold f
    decide +kernel
  intro n hn hmax
  let i : Fin 299 := ⟨n - 2, by omega⟩
  rw [show n = i.val + 2 from (Nat.sub_add_cancel hn).symm]
  exact ⟨(f i).1, (f i).2.1, (f i).2.2, h i⟩

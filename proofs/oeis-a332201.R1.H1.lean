import OMAReductions.R_oeis_a332201_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a332201_R1.H1 := by
  intro n hn h4 h5
  have bounds := abs_le.mp hn
  let w : List (ℤ × ℤ × ℤ) :=
    [(-3,2,2),(-2,-1,-1),(-2,-1,0),(-2,0,0),(-2,1,0),(-2,1,1),
     (0,0,0),(0,0,0),(-1,-1,-1),(-1,-1,0),(-1,0,0),(0,0,0),
     (1,0,0),(1,1,0),(1,1,1),(0,0,0),(0,0,0),(2,-1,-1),(2,-1,0),
     (2,0,0),(2,1,0),(2,1,1),(3,-2,-2)]
  have check : ∀ i : Fin 23, let m := (i.val : ℤ) - 11
                             let t := w[i.val]!
                             m % 9 ≠ 4 → m % 9 ≠ 5 →
                             t.1 ^ 3 + t.2.1 ^ 3 + t.2.2 ^ 3 = m := by
    unfold w
    decide
  let i : Fin 23 := ⟨(n+11).toNat, by omega⟩
  have e : (i.val : ℤ) - 11 = n := by dsimp only [i]; omega
  have h := check i
  dsimp only at h
  rw [e] at h
  exact ⟨_, _, _, h h4 h5⟩

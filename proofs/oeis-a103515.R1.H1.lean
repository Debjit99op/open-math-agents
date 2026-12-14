import OMAReductions.R_oeis_a103515_R1
import Mathlib

namespace OMA.Sol_oeis_a103515_R1_H1

theorem witness (k q p n : ℕ) (hq : Nat.Prime q)
    (hc : Nat.count Nat.Prime q = k - 1) (hp : primorial q = p)
    (h : (p * 2 ^ n - 1).Prime) :
    ∃ m : ℕ, (primorial (Nat.nth Nat.Prime (k - 1)) * 2 ^ m - 1).Prime := by
  rw [← hc, Nat.nth_count hq, hp]
  exact ⟨n, h⟩

end OMA.Sol_oeis_a103515_R1_H1

open OMA.Sol_oeis_a103515_R1_H1 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem OMA.solution : OMA.R_oeis_a103515_R1.H1 := by
  intro k h1 h2
  interval_cases k
  · exact witness 2 3 6 0 (by norm_num) (by decide) (by decide) (by norm_num)
  · exact witness 3 5 30 0 (by norm_num) (by decide) (by decide) (by norm_num)
  · exact witness 4 7 210 1 (by norm_num) (by decide) (by decide) (by norm_num)
  · exact witness 5 11 2310 0 (by norm_num) (by decide) (by decide) (by norm_num)
  · exact witness 6 13 30030 0 (by norm_num) (by decide) (by decide) (by norm_num)
  · exact witness 7 17 510510 1 (by norm_num) (by decide) (by decide) (by norm_num)
  · exact witness 8 19 9699690 1 (by norm_num) (by decide) (by decide) (by norm_num)
  · exact witness 9 23 223092870 2 (by norm_num) (by decide) (by decide) (by norm_num)
  · exact witness 10 29 6469693230 3 (by norm_num) (by decide) (by decide) (by norm_num)

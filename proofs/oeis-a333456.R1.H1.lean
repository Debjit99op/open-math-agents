import OMAReductions.R_oeis_a333456_R1
import Mathlib

open OMA.S_oeis_a333456 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem OMA.solution : OMA.R_oeis_a333456_R1.H1 := by
  intro n h1 h2
  refine ⟨[0, 1, 2, 4, 6, 45, 12, 30, 24, 36, 84, 60, 72, 400, 144, 120,
    216, 180, 240, 420, 504, 600, 960, 360, 900, 840, 1200, 1512, 720, 1620, 4500][n]!, ?_⟩
  interval_cases n <;> decide +kernel

import OMAReductions.R_oeis_a265416_R1

namespace OMA.PiOrbitBound

open OMA.S_oeis_a265416

private def step (x : ℕ) : ℕ :=
  if x % 2 = 0 then x / 2 else 177245385 * x / 100000000 + 1

/-- The starting values up to 100 and all additional states reached from them. -/
private def states : List ℕ :=
  List.range 101 ++
    [102, 105, 109, 111, 112, 116, 118, 119, 122, 123, 125, 126, 130, 133, 134, 136,
     137, 138, 141, 144, 148, 150, 151, 153, 155, 158, 162, 165, 166, 169, 172, 175,
     176, 180, 187, 191, 194, 197, 203, 211, 219, 222, 229, 236, 243, 244, 250, 260,
     268, 272, 275, 276, 293, 300, 306, 311, 332, 339, 345, 350, 360, 374, 382, 389,
     406, 431, 458, 488, 520, 533, 552, 601, 612, 690, 764, 916, 945, 1066, 1675,
     1832, 2067, 2969, 3664, 4134, 5263, 8268, 9329, 16536]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem certificate :
    states.all (fun x => states.contains (step x) && decide (x ≤ 16536) &&
      decide (x % 2 = 0 ∨ step x * 100000000 ≤ 177245385 * x + 100000000 ∧
        177245386 * x < step x * 100000000)) = true := by
  decide +kernel

private theorem closes {x : ℕ} (hx : x ∈ states) : T x ∈ states ∧ x ≤ 16536 := by
  have h := List.all_eq_true.mp certificate x hx
  simp only [Bool.and_eq_true, List.contains_iff_mem, decide_eq_true_eq] at h
  suffices T x = step x by rw [this]; exact h.1
  simp only [T, Nat.even_iff]
  split
  · rename_i he
    simp [step, he]
  rename_i ho
  obtain ⟨a, b⟩ := h.2.resolve_left ho
  have ha : (step x : ℝ) * 100000000 ≤ 177245385 * x + 100000000 := by exact_mod_cast a
  have hb : 177245386 * (x : ℝ) < step x * 100000000 := by exact_mod_cast b
  have hn := Real.sqrt_nonneg Real.pi
  have hs := Real.sq_sqrt Real.pi_pos.le
  have lo : 177245385 ≤ Real.sqrt Real.pi * 100000000 := by nlinarith [Real.pi_gt_d20]
  have hi : Real.sqrt Real.pi * 100000000 ≤ 177245386 := by nlinarith [Real.pi_lt_d20]
  apply (Nat.floor_eq_iff (by positivity)).mpr
  have hx' := Nat.cast_nonneg (α := ℝ) x
  constructor <;> linarith [mul_le_mul_of_nonneg_right lo hx', mul_le_mul_of_nonneg_right hi hx']

end OMA.PiOrbitBound

open OMA.PiOrbitBound OMA.S_oeis_a265416

theorem OMA.solution : OMA.R_oeis_a265416_R1.H1 := by
  intro n hb _
  refine ⟨16536, fun k => (closes ?_).2⟩
  induction k with
  | zero => exact List.mem_append_left _ (List.mem_range.mpr (Nat.lt_succ_of_le hb))
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (closes ih).1

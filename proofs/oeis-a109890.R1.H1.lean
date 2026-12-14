import OMAReductions.R_oeis_a109890_R1
import Mathlib

/-!
Step `oeis-a109890.R1.H1`: every `m` with `1 ≤ m ≤ 30` occurs among the first 67 terms.
The first 67 terms are computed by the greedy rule: each term is pinned down by `IsLeast`
from the earlier ones, and the finite checks are done by kernel `decide`.
-/

namespace OMA.A109890First

open OMA.S_oeis_a109890

/-- The first 67 terms `a 1, …, a 67`. -/
def tbl : List ℕ := [1, 2, 3, 6, 4, 8, 12, 9, 5, 10, 15, 25, 20, 24, 16, 32, 48, 30, 18, 36,
  27, 13, 7, 53, 106, 265, 159, 318, 212, 14, 107, 321, 214, 428, 642, 535, 35, 21, 181, 11,
  33, 22, 23, 59, 70, 28, 151, 29, 19, 233, 466, 2563, 699, 932, 40, 26, 38, 31, 61, 39, 49,
  98, 42, 56, 50, 197, 17]

/-- `v n` is the `n`-th term of the table (`v 1 = 1`). -/
def v (n : ℕ) : ℕ := tbl.getD (n - 1) 0

/-- `T n = v 1 + … + v (n-1)`. -/
def T (n : ℕ) : ℕ := (tbl.take (n - 1)).sum

theorem F1 : ∀ n < 68, 2 ≤ n → prevSum v n = T n := by
  unfold prevSum
  decide +kernel

theorem F2 : ∀ n < 68, 2 ≤ n →
    1 ≤ v n ∧ (∀ i ∈ Finset.Ico 1 n, v i ≠ v n) ∧ (v n ∣ T n ∨ T n ∣ v n) := by
  decide +kernel

theorem F3 : ∀ n < 68, 2 ≤ n →
    ∀ m < v n, m = 0 ∨ (¬ m ∣ T n ∧ ¬ T n ∣ m) ∨ ∃ i ∈ Finset.Ico 1 n, v i = m := by
  decide +kernel

theorem F4 : ∀ m < 31, 1 ≤ m → ∃ n < 68, 1 ≤ n ∧ v n = m := by
  decide +kernel

end OMA.A109890First

open OMA.A109890First OMA.S_oeis_a109890 in
theorem OMA.solution : OMA.R_oeis_a109890_R1.H1 := by
  intro a ha m hm h30
  obtain ⟨n, hn, h1, rfl⟩ := F4 m (by omega) hm
  refine ⟨n, h1, ?_⟩
  clear hm h30
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases (show n = 1 ∨ 2 ≤ n by omega) with rfl | h
    · exact ha.1
    have p : ∀ i ∈ Finset.Ico 1 n, a i = v i := by
      intro i hi
      rw [Finset.mem_Ico] at hi
      exact ih i hi.2 (by omega) hi.1
    have s : prevSum a n = T n := by
      rw [← F1 n hn h]
      exact Finset.sum_congr rfl p
    obtain ⟨⟨ha1, fresh, d⟩, low⟩ := ha.2 n h
    obtain ⟨pos, new, dvd⟩ := F2 n hn h
    have le : a n ≤ v n :=
      low ⟨pos, fun i hi => fun e => new i hi ((p i hi).symm.trans e), s.symm ▸ dvd⟩
    apply Nat.le_antisymm le
    apply Nat.le_of_not_gt
    intro lt
    rw [s] at d
    rcases F3 n hn h (a n) lt with z | ⟨x, y⟩ | ⟨i, hi, e⟩
    · omega
    · exact d.elim x y
    · exact fresh i hi ((p i hi).trans e)

import OMAReductions.R_oeis_a109890_R1
import Mathlib

/-!
Step `oeis-a109890.R1.H1`: every `m` with `1 ≤ m ≤ 30` occurs among the first 67 terms.
The first 67 terms are computed by the greedy rule: each term is pinned down by `IsLeast`
from the earlier ones (`agree`), and the finite checks are done by kernel `decide`.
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

theorem agree (a : ℕ → ℕ) (ha : IsA109890 a) : ∀ n, 1 ≤ n → n < 68 → a n = v n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro h1 h68
    rcases (show n = 1 ∨ 2 ≤ n by omega) with rfl | h2
    · rw [ha.1]
      rfl
    · have hp : ∀ i ∈ Finset.Ico 1 n, a i = v i := by
        intro i hi
        rw [Finset.mem_Ico] at hi
        exact ih i hi.2 hi.1 (by omega)
      have hs : prevSum a n = T n :=
        (Finset.sum_congr rfl hp).trans (F1 n h68 h2)
      obtain ⟨⟨hx, hy, hz⟩, low⟩ := ha.2 n h2
      obtain ⟨p, q, r⟩ := F2 n h68 h2
      have le : a n ≤ v n :=
        low ⟨p, fun i hi e => q i hi ((hp i hi).symm.trans e), by rw [hs]; exact r⟩
      by_contra ne
      rw [hs] at hz
      rcases F3 n h68 h2 _ (lt_of_le_of_ne le ne) with h | ⟨u, w⟩ | ⟨i, hi, e⟩
      · omega
      · exact hz.elim u w
      · exact hy i hi ((hp i hi).trans e)

end OMA.A109890First

open OMA.A109890First in
theorem OMA.solution : OMA.R_oeis_a109890_R1.H1 := by
  intro a ha m hm1 hm30
  obtain ⟨n, hn68, hn1, hvn⟩ := F4 m (by omega) hm1
  exact ⟨n, hn1, by rw [agree a ha n hn1 hn68]; exact hvn⟩

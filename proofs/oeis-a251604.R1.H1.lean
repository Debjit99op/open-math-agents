import OMAReductions.R_oeis_a251604_R1

namespace OMA.Sol_oeis_a251604_R1_H1

open OMA.S_oeis_a251604

theorem pre_length : ∀ n, (pre n).length = n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    show (pre n ++ [next (pre n)]).length = n + 1
    simp [ih]

theorem exists_adm (l : List ℕ) (x y : ℕ) (hx : 0 < x) (hy : 0 < y) (hc : Nat.Coprime x y) :
    ∃ m, 0 < m ∧ m ∉ l ∧ 1 < Nat.gcd m (x + y) ∧ Nat.Coprime m x := by
  have hs : 1 < x + y := by omega
  refine ⟨(x + y) ^ (l.sum + 1), Nat.pow_pos (by omega), ?_, ?_, ?_⟩
  · intro hm
    have h₁ : (x + y) ^ (l.sum + 1) ≤ l.sum := List.le_sum_of_mem hm
    have h₂ : l.sum + 1 < (x + y) ^ (l.sum + 1) := Nat.lt_pow_self hs
    omega
  · rw [Nat.pow_succ, Nat.gcd_mul_left_left]
    exact hs
  · apply Nat.Coprime.pow_left
    change Nat.gcd (x + y) x = 1
    rw [Nat.add_comm, Nat.gcd_add_self_left]
    exact hc.symm.gcd_eq_one

theorem next_mem (l : List ℕ) (hlen : 3 ≤ l.length) (hx : 0 < l.getLastD 0)
    (hy : 0 < l.dropLast.getLastD 0)
    (hc : Nat.Coprime (l.getLastD 0) (l.dropLast.getLastD 0)) :
    0 < next l ∧ next l ∉ l ∧ 1 < Nat.gcd (next l) (l.getLastD 0 + l.dropLast.getLastD 0) ∧
      Nat.Coprime (next l) (l.getLastD 0) := by
  have hne : ¬ l.length < 3 := by omega
  obtain ⟨m, hm⟩ := exists_adm l _ _ hx hy hc
  have hmem := Nat.sInf_mem (s := {m | 0 < m ∧ m ∉ l ∧
    1 < Nat.gcd m (l.getLastD 0 + l.dropLast.getLastD 0) ∧ Nat.Coprime m (l.getLastD 0)})
    ⟨m, hm⟩
  rw [next, if_neg hne]
  exact hmem

theorem pre_inv : ∀ n, 3 ≤ n → 0 < (pre n).getLastD 0 ∧ 0 < (pre n).dropLast.getLastD 0 ∧
    Nat.Coprime ((pre n).getLastD 0) ((pre n).dropLast.getLastD 0) := by
  intro n hn
  induction hn with
  | refl =>
    change 0 < 3 ∧ 0 < 2 ∧ Nat.Coprime 3 2
    decide
  | @step n hn ih =>
    obtain ⟨hx, hy, hc⟩ := ih
    have hlen : 3 ≤ (pre n).length := by rw [pre_length]; exact hn
    obtain ⟨h1, _, _, h4⟩ := next_mem (pre n) hlen hx hy hc
    rw [pre, List.getLastD_concat, List.dropLast_concat]
    exact ⟨h1, hx, h4⟩

end OMA.Sol_oeis_a251604_R1_H1

open OMA.S_oeis_a251604 OMA.Sol_oeis_a251604_R1_H1

theorem OMA.solution : OMA.R_oeis_a251604_R1.H1 := by
  show ∀ n, 0 < a n ∧ a n ∉ pre n
  intro n
  rcases Nat.lt_or_ge n 3 with h | h
  · have : n = 0 ∨ n = 1 ∨ n = 2 := by omega
    rcases this with rfl | rfl | rfl <;> simp [a, pre, next]
  · obtain ⟨hx, hy, hc⟩ := pre_inv n h
    have hlen : 3 ≤ (pre n).length := by rw [pre_length]; exact h
    obtain ⟨h1, h2, _, _⟩ := next_mem (pre n) hlen hx hy hc
    exact ⟨h1, h2⟩

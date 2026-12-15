import OMAReductions.R_oeis_a225538_R1

open OMA.S_oeis_a225538


def d : ℕ → ℕ → List ℕ
  | 0, n => Nat.digits 10 n
  | k + 1, n => if n = 0 then [] else n % 10 :: d k (n / 10)

theorem de (k n) : d k n = Nat.digits 10 n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    by_cases h : n = 0
    · simp [d, h]
    · rw [d, if_neg h, ih, ← Nat.digits_eq_cons_digits_div (by decide) h]

def b : ℕ → ℕ → Bool
  | 0, _ => false
  | k + 1, n =>
    let v := n + 1 + Nat.ofDigits 10 (d 16 (n + 1)).reverse
    let l := d 16 v
    l.reverse == l || b k v

theorem ok {k n} (h : b k n = true) :
    ∃ m, 0 < m ∧ m ≤ k ∧ IsPal (step^[m] n) := by
  induction k generalizing n with
  | zero => simp [b] at h
  | succ k ih =>
    simp only [b, de, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with p | q
    · exact ⟨1, Nat.zero_lt_one, by omega, p⟩
    · obtain ⟨m, _, hk, hp⟩ := ih q
      exact ⟨m + 1, by omega, by omega, hp⟩


set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_oeis_a225538_R1.H1 := by
  have t : ∀ i : Fin 8, ∀ j : Fin 500, let n := 500 * i.val + j.val
    (n = 1895 ∨ n = 1985 ∨ n = 2894 ∨ n = 2984 ∨ n = 3893 ∨ n = 3983) ∨
      b 23 n = true := by
    iterate 8 (rw [Fin.forall_fin_succ]; constructor; · decide +kernel)
    decide +kernel
  intro n hn he
  specialize t ⟨n / 500, by omega⟩ ⟨n % 500, by omega⟩
  simp only [Nat.div_add_mod] at t
  obtain ⟨m, hm, hb, hp⟩ := ok (t.resolve_left he)
  exact ⟨⟨m, by omega⟩, hm, hp⟩

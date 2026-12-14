import OMAReductions.R_oeis_a330715_R1

open OMA.S_oeis_a330715

theorem OMA.solution : OMA.R_oeis_a330715_R1.H1 := by
  intro n hn
  -- Consecutive two-step differences grow by one.
  have h (k : Nat) : k + 2 ≤ a (k + 6) ∧ k + 3 ≤ a (k + 7) ∧
      k + 4 ≤ a (k + 8) ∧ a (k + 8) = a (k + 6) + (k + 1) := by
    induction k with
    | zero => decide
    | succ k ih =>
      have e : a (k + 9) = a (k + 8) % a (k + 6) + a (k + 7) + 1 := rfl
      rw [ih.2.2.2, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at e
      change k + 3 ≤ a (k + 7) ∧ k + 4 ≤ a (k + 8) ∧ k + 5 ≤ a (k + 9) ∧ a (k + 9) = a (k + 7) + (k + 2)
      omega
  obtain ⟨k, rfl⟩ : ∃ k : Nat, n = k + 10 := ⟨n - 10, by omega⟩
  have := h k
  have h1 : a (k + 9) = a (k + 7) + (k + 2) := (h (k + 1)).2.2.2
  have h2 : a (k + 10) = a (k + 8) + (k + 3) := (h (k + 2)).2.2.2
  change (a (k + 10) : Int) = 2 * (a (k + 9) : Int) - 2 * a (k + 7) + a (k + 6)
  omega

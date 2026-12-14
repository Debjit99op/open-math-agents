import OMAReductions.R_oeis_a002450_R1

open OMA.S_oeis_a002450

theorem OMA.solution : OMA.R_oeis_a002450_R1.H1 := by
  intro n s h a b
  induction s generalizing n with
  | zero => exact (a b).elim
  | succ s ih =>
    by_cases c : ∃ e : ℕ, collatz n = 2 ^ e
    · obtain ⟨e,q⟩ := c
      unfold collatz at q
      split at q
      · exact (a ⟨e+1, by rw [Nat.pow_succ]; omega⟩).elim
      let k := e / 2
      have u : 2^(2*k) = 4^k := by rw [Nat.pow_mul]
      have v : 4^k % 3 = 1 := by
        rw [Nat.pow_mod, show 4%3 = 1 from rfl, Nat.one_pow]
      have w : 2^e = 4^k := by
        by_cases z : e = 2*k
        · rw [z,u]
        rw [show e = 2*k+1 by omega, Nat.pow_succ,u] at q
        omega
      rw [w] at q
      refine ⟨0,k,by omega,?_,?_⟩
      · by_cases l : k = 0
        · rw [l, Nat.pow_zero] at q
          omega
        by_cases j : k = 1
        · rw [j, Nat.pow_one] at q
          exact (a ⟨0,by rw [Nat.pow_zero]; omega⟩).elim
        omega
      · change n = _
        omega
    obtain ⟨m,k,t,r,w⟩ := ih (collatz n) (by unfold collatz; split <;> omega) c b
    exact ⟨m+1,k,by omega,r,w⟩

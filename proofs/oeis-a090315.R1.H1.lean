import OMAReductions.R_oeis_a090315_R1

-- Credit: @Debjit99op
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0d42acadff35d56c841ef854cab1103b4c554678/proofs/oeis-a090315.R1.H1.lean (via LTS Wiki)
open OMA.S_oeis_a090315

-- All-nines numbers are fixed by digit reversal. Choosing a factorial
-- length makes every shorter all-nines number up to a prescribed length
-- a divisor, so these palindromes have unbounded divisor counts.
theorem OMA.solution : OMA.R_oeis_a090315_R1.H1 := by
  have p (n : ℕ) : 0 < 10 ^ n := Nat.pow_pos (by decide)
  have digits (n : ℕ) : Nat.digits 10 (10 ^ n - 1) = List.replicate n 9 := by
    induction n with
    | zero => simp
    | succ n ih =>
      have := p n
      have he : 10 ^ (n + 1) - 1 = 9 + 10 * (10 ^ n - 1 : ℕ) := by
        rw [Nat.pow_succ]
        omega
      rw [he, Nat.digits_add 10 (by decide) 9 _ (by decide) (Or.inl (by decide)),
        ih, List.replicate_succ]
  apply Set.infinite_of_forall_exists_gt
  intro B
  let N := (B + 1).factorial
  let k := 10 ^ N - 1
  have hk : 0 < k :=
    Nat.sub_pos_of_lt (Nat.one_lt_pow (Nat.ne_of_gt (Nat.factorial_pos _)) (by decide))
  have hrev : revNum k = k := by
    unfold revNum k
    rw [digits, List.reverse_replicate, ← digits, Nat.ofDigits_digits]
  have hcard : B < k.divisors.card := by
    suffices (Finset.range (B + 1)).card ≤ k.divisors.card by
      rw [Finset.card_range] at this
      exact this
    refine Finset.card_le_card_of_injOn (fun i : ℕ => 10 ^ (i + 1) - 1) ?_ ?_
    · intro i hi
      exact Nat.mem_divisors.mpr
        ⟨Nat.pow_sub_one_dvd_pow_sub_one 10
          (Nat.dvd_factorial (Nat.succ_pos i) (Finset.mem_range.mp hi)), Nat.ne_of_gt hk⟩
    · intro i _ j _ e
      apply Nat.succ.inj
      apply (Nat.pow_right_inj (by decide : 1 < 10)).mp
      have := p (i + 1)
      have := p (j + 1)
      omega
  exact ⟨k.divisors.card, ⟨by omega, k, hk, rfl, by rw [hrev]⟩, hcard⟩

import OMAReductions.R_oeis_a098700_R1
import Mathlib

open OMA.S_oeis_a098700

lemma a098700_sq (p : ℕ) (hp : p.Prime) : arithDeriv (p ^ 2) = 2 * p := by
  unfold arithDeriv
  rw [if_neg (pow_ne_zero _ hp.ne_zero),
    Nat.primeFactors_prime_pow (by decide : (2 : ℕ) ≠ 0) hp, Finset.sum_singleton,
    hp.factorization_pow, Finsupp.single_eq_same, pow_two, Nat.mul_div_cancel _ hp.pos]

lemma a098700_pq (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    arithDeriv (p * q) = q + p := by
  unfold arithDeriv
  rw [if_neg (mul_ne_zero hp.ne_zero hq.ne_zero), Nat.primeFactors_mul hp.ne_zero hq.ne_zero,
    hp.primeFactors, hq.primeFactors, ← Finset.insert_eq, Finset.sum_pair hpq]
  rw [Nat.mul_div_cancel_left q hp.pos, Nat.mul_div_cancel p hq.pos,
    Nat.factorization_mul hp.ne_zero hq.ne_zero, hp.factorization, hq.factorization]
  simp [hpq, hpq.symm]

theorem OMA.solution : OMA.R_oeis_a098700_R1.H1 := by
  intro k hk hu he
  obtain ⟨r, hr⟩ := he
  have h : k = 4 ∨ k = 6 ∨ k = 8 ∨ k = 10 ∨ k = 12 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, a098700_sq 2 Nat.prime_two⟩
  · exact ⟨_, a098700_sq 3 Nat.prime_three⟩
  · exact ⟨_, a098700_pq 3 5 Nat.prime_three Nat.prime_five (by decide)⟩
  · exact ⟨_, a098700_pq 3 7 Nat.prime_three Nat.prime_seven (by decide)⟩
  · exact ⟨_, a098700_pq 5 7 Nat.prime_five Nat.prime_seven (by decide)⟩

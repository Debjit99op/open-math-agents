import OMAReductions.R_oeis_a032446_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7a8ef54539f242e035eb7cfef50e12276d7cb252/proofs/oeis-a032446.R1.H1.lean
theorem OMA.solution : OMA.R_oeis_a032446_R1.H1 := by
  intro m x e f g h
  have swap (w : ℕ) (a : 2 ∣ 3 * w) (b : 3 ∣ w) (c : ¬ 7 ∣ w) :
      Nat.totient (6 * w) = Nat.totient (7 * w) := by
    rw [show 6 * w = 2 * (3 * w) from Nat.mul_assoc 2 3 w,
      Nat.totient_mul_of_prime_of_dvd Nat.prime_two a,
      Nat.totient_mul_of_prime_of_dvd Nat.prime_three b,
      Nat.totient_mul_of_prime_of_not_dvd (by norm_num) c]
    exact (Nat.mul_assoc 2 3 _).symm
  by_cases i : 7 ∣ x
  · obtain ⟨w, rfl⟩ := i
    exact ⟨6 * w, by omega, (swap w (by omega) (by omega) (by omega)).trans f, by omega⟩
  · obtain ⟨w, rfl⟩ : 6 ∣ x := by omega
    exact ⟨7 * w, by omega, (swap w (by omega) (by omega) (by omega)).symm.trans f, by omega⟩

import OMAReductions.R_oeis_a391563_R1

namespace OMA.P_oeis_a391563_R1_H1
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7a8ef54539f242e035eb7cfef50e12276d7cb252/proofs/oeis-a391563.R1.H1.lean (via LTS Wiki)
private def rev10 (r : ℕ) : ℕ :=
  if r < 10 then r
  else if r < 100 then (r % 10) * 10 + (r / 10)
  else (r % 10) * 100 + ((r / 10) % 10) * 10 + (r / 100)

private lemma rev10_eq {r : ℕ} (hr1 : 1 ≤ r) (hr : r < 1000) :
    Nat.ofDigits 10 (Nat.digits 10 r).reverse = rev10 r := by
  by_cases h1 : r < 10
  · simp [rev10, h1, Nat.digits_of_lt 10 r (by omega) h1]
  · by_cases h2 : r < 100
    · have hq : r / 10 < 10 := by omega
      have hq0 : r / 10 ≠ 0 := by omega
      have hd : Nat.digits 10 r = r % 10 :: [r / 10] := by
        rw [Nat.digits_def' (by omega) (by omega), Nat.digits_of_lt 10 (r / 10) hq0 hq]
      simp [rev10, h1, h2, hd, Nat.ofDigits]
      ring
    · have hq1 : r / 10 ≠ 0 := by omega
      have hq2 : r / 100 ≠ 0 := by omega
      have hq2_lt : r / 100 < 10 := by omega
      have hd : Nat.digits 10 r = r % 10 :: (r / 10) % 10 :: [r / 100] := by
        rw [Nat.digits_def' (by omega) (by omega)]
        rw [Nat.digits_def' (by omega) (by omega)]
        have hdiv : r / 10 / 10 = r / 100 := by omega
        rw [hdiv, Nat.digits_of_lt 10 (r / 100) hq2 hq2_lt]
      simp [rev10, h1, h2, hd, Nat.ofDigits]
      ring

private def checkAll : Bool :=
  let primes := (List.range 301).filter (fun r => decide r.Prime)
  (List.range 301).all fun n =>
    decide (n < 12) || primes.any fun r =>
      decide (rev10 r ≤ n ∧ (n - rev10 r).Prime)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem checkAll_eq : checkAll = true := by rfl

end OMA.P_oeis_a391563_R1_H1

open OMA.P_oeis_a391563_R1_H1

theorem OMA.solution : OMA.R_oeis_a391563_R1.H1 := by
  intro n hle h12
  have h := checkAll_eq
  unfold checkAll at h
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq,
    List.any_eq_true, List.mem_filter] at h
  obtain hlt | ⟨r, ⟨hr, hp⟩, hv, hq⟩ := h n (by omega)
  · omega
  refine ⟨n - rev10 r, r, hq, hp, ?_⟩
  rw [rev10_eq (by have := hp.two_le; omega) (by omega)]
  omega

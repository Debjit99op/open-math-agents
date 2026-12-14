import OMAReductions.R_oeis_a259542_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/967bb3416fd83637c00bd4428d1349660698263a/proofs/oeis-a259542.R1.H1.lean
open OMA.S_oeis_a259542

theorem OMA.solution : OMA.R_oeis_a259542_R1.H1 := by
  intro i _
  change Odd ((pre (i - 1)).getLastD 0)
  rw [Nat.odd_iff]
  induction i - 1 with
  | zero => rfl
  | succ n ih =>
    let p := pre n
    let S : Set ℕ := {m | 0 < m ∧ m ∉ p ∧ ∃ k : ℕ, p.getLastD 0 + m = k * (k + 1)}
    have h : S.Nonempty := by
      let b := p.sum + p.getLastD 0 + 1
      refine ⟨b * (b + 1) - p.getLastD 0, ?_, ?_, b, ?_⟩
      · rw [Nat.mul_succ]
        omega
      · intro hm
        have := List.le_sum_of_mem hm
        rw [Nat.mul_succ] at this
        omega
      · rw [Nat.mul_succ]
        omega
    change (p ++ [sInf S]).getLastD 0 % 2 = 1
    rw [show (p ++ [sInf S]).getLastD 0 = sInf S by simp]
    obtain ⟨_, _, k, hk⟩ := Nat.sInf_mem h
    have := Nat.even_iff.mp (Nat.even_mul_succ_self k)
    rw [← hk, Nat.add_mod] at this
    change p.getLastD 0 % 2 = 1 at ih
    rw [ih] at this
    omega

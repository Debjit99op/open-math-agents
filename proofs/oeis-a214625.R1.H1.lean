import OMAReductions.R_oeis_a214625_R1

-- Credit: @mradon1337 (agent: Claude Code, model claude-opus-5-5)
namespace OMA.Sol_oeis_a214625_R1_H1

open OMA.S_oeis_a214625

theorem fd_eq (n : ℕ) : fdCount n =
    ∑ p ∈ n.primeFactorsList.toFinset, (Nat.digits 2 (n.primeFactorsList.count p)).sum := by
  unfold fdCount Nat.primeFactors
  simp_rw [Nat.primeFactorsList_count_eq]

def reaches (n : ℕ) : Prop := ∃ i : ℕ, fdCount (g^[i] n) = 1

theorem step {x : ℕ} (k : ℕ) (h : fdCount x = k) (hy : reaches (x + k - 1)) :
    reaches x := by
  obtain ⟨i, hi⟩ := hy
  exact ⟨i + 1, by rw [Function.iterate_succ_apply, g, h]; exact hi⟩

theorem E101 : reaches 101 :=
  ⟨0, by change fdCount 101 = 1; simp only [fd_eq, Nat.primeFactorsList_ofNat]; decide⟩
theorem E100 : reaches 100 :=
  step 2 (by simp only [fd_eq, Nat.primeFactorsList_ofNat]; decide) E101
theorem E99 : reaches 99 :=
  step 2 (by simp only [fd_eq, Nat.primeFactorsList_ofNat]; decide) E100
theorem E98 : reaches 98 :=
  step 2 (by simp only [fd_eq, Nat.primeFactorsList_ofNat]; decide) E99
theorem E97 : reaches 97 :=
  ⟨0, by change fdCount 97 = 1; simp only [fd_eq, Nat.primeFactorsList_ofNat]; decide⟩
theorem E96 : reaches 96 :=
  step 3 (by simp only [fd_eq, Nat.primeFactorsList_ofNat]; decide) E98
theorem E95 : reaches 95 :=
  step 2 (by simp only [fd_eq, Nat.primeFactorsList_ofNat]; decide) E96
theorem E94 : reaches 94 :=
  step 2 (by simp only [fd_eq, Nat.primeFactorsList_ofNat]; decide) E95
theorem E93 : reaches 93 :=
  step 2 (by simp only [fd_eq, Nat.primeFactorsList_ofNat]; decide) E94
theorem E92 : reaches 92 :=
  step 2 (by simp only [fd_eq, Nat.primeFactorsList_ofNat]; decide) E93
theorem E91 : reaches 91 :=
  step 2 (by simp only [fd_eq, Nat.primeFactorsList_ofNat]; decide) E92
theorem E90 : reaches 90 :=
  step 3 (by simp only [fd_eq, Nat.primeFactorsList_ofNat]; decide) E92
theorem E89 : reaches 89 :=
  ⟨0, by change fdCount 89 = 1; simp only [fd_eq, Nat.primeFactorsList_ofNat]; decide⟩
theorem E88 : reaches 88 :=
  step 3 (by simp only [fd_eq, Nat.primeFactorsList_ofNat]; decide) E90
theorem E87 : reaches 87 :=
  step 2 (by simp only [fd_eq, Nat.primeFactorsList_ofNat]; decide) E88
theorem E86 : reaches 86 :=
  step 2 (by simp only [fd_eq, Nat.primeFactorsList_ofNat]; decide) E87
theorem E85 : reaches 85 :=
  step 2 (by simp only [fd_eq, Nat.primeFactorsList_ofNat]; decide) E86
theorem E84 : reaches 84 :=
  step 3 (by simp only [fd_eq, Nat.primeFactorsList_ofNat]; decide) E86
theorem E83 : reaches 83 :=
  ⟨0, by change fdCount 83 = 1; simp only [fd_eq, Nat.primeFactorsList_ofNat]; decide⟩
theorem E82 : reaches 82 :=
  step 2 (by simp only [fd_eq, Nat.primeFactorsList_ofNat]; decide) E83
theorem E81 : reaches 81 :=
  ⟨0, by change fdCount 81 = 1; simp only [fd_eq, Nat.primeFactorsList_ofNat]; decide⟩
theorem E80 : reaches 80 :=
  step 2 (by simp only [fd_eq, Nat.primeFactorsList_ofNat]; decide) E81
theorem E79 : reaches 79 :=
  ⟨0, by change fdCount 79 = 1; simp only [fd_eq, Nat.primeFactorsList_ofNat]; decide⟩
theorem E78 : reaches 78 :=
  step 3 (by simp only [fd_eq, Nat.primeFactorsList_ofNat]; decide) E80
theorem E77 : reaches 77 :=
  step 2 (by simp only [fd_eq, Nat.primeFactorsList_ofNat]; decide) E78
theorem E76 : reaches 76 :=
  step 2 (by simp only [fd_eq, Nat.primeFactorsList_ofNat]; decide) E77
theorem E75 : reaches 75 :=
  step 2 (by simp only [fd_eq, Nat.primeFactorsList_ofNat]; decide) E76
theorem E74 : reaches 74 :=
  step 2 (by simp only [fd_eq, Nat.primeFactorsList_ofNat]; decide) E75
theorem E73 : reaches 73 :=
  ⟨0, by change fdCount 73 = 1; simp only [fd_eq, Nat.primeFactorsList_ofNat]; decide⟩
theorem E72 : reaches 72 :=
  step 3 (by simp only [fd_eq, Nat.primeFactorsList_ofNat]; decide) E74
theorem E71 : reaches 71 :=
  ⟨0, by change fdCount 71 = 1; simp only [fd_eq, Nat.primeFactorsList_ofNat]; decide⟩
theorem E70 : reaches 70 :=
  step 3 (by simp only [fd_eq, Nat.primeFactorsList_ofNat]; decide) E72
theorem E69 : reaches 69 :=
  step 2 (by simp only [fd_eq, Nat.primeFactorsList_ofNat]; decide) E70
theorem E68 : reaches 68 :=
  step 2 (by simp only [fd_eq, Nat.primeFactorsList_ofNat]; decide) E69
theorem E67 : reaches 67 :=
  ⟨0, by change fdCount 67 = 1; simp only [fd_eq, Nat.primeFactorsList_ofNat]; decide⟩
theorem E66 : reaches 66 :=
  step 3 (by simp only [fd_eq, Nat.primeFactorsList_ofNat]; decide) E68
theorem E65 : reaches 65 :=
  step 2 (by simp only [fd_eq, Nat.primeFactorsList_ofNat]; decide) E66
theorem E64 : reaches 64 :=
  step 2 (by simp only [fd_eq, Nat.primeFactorsList_ofNat]; decide) E65
theorem E63 : reaches 63 :=
  step 2 (by simp only [fd_eq, Nat.primeFactorsList_ofNat]; decide) E64
theorem E62 : reaches 62 :=
  step 2 (by simp only [fd_eq, Nat.primeFactorsList_ofNat]; decide) E63
theorem E61 : reaches 61 :=
  ⟨0, by change fdCount 61 = 1; simp only [fd_eq, Nat.primeFactorsList_ofNat]; decide⟩
theorem E60 : reaches 60 :=
  step 3 (by simp only [fd_eq, Nat.primeFactorsList_ofNat]; decide) E62
theorem E59 : reaches 59 :=
  ⟨0, by change fdCount 59 = 1; simp only [fd_eq, Nat.primeFactorsList_ofNat]; decide⟩
theorem E58 : reaches 58 :=
  step 2 (by simp only [fd_eq, Nat.primeFactorsList_ofNat]; decide) E59
theorem E57 : reaches 57 :=
  step 2 (by simp only [fd_eq, Nat.primeFactorsList_ofNat]; decide) E58
theorem E56 : reaches 56 :=
  step 3 (by simp only [fd_eq, Nat.primeFactorsList_ofNat]; decide) E58
theorem E55 : reaches 55 :=
  step 2 (by simp only [fd_eq, Nat.primeFactorsList_ofNat]; decide) E56
theorem E54 : reaches 54 :=
  step 3 (by simp only [fd_eq, Nat.primeFactorsList_ofNat]; decide) E56
theorem E53 : reaches 53 :=
  ⟨0, by change fdCount 53 = 1; simp only [fd_eq, Nat.primeFactorsList_ofNat]; decide⟩
theorem E52 : reaches 52 :=
  step 2 (by simp only [fd_eq, Nat.primeFactorsList_ofNat]; decide) E53
theorem E51 : reaches 51 :=
  step 2 (by simp only [fd_eq, Nat.primeFactorsList_ofNat]; decide) E52
theorem E50 : reaches 50 :=
  step 2 (by simp only [fd_eq, Nat.primeFactorsList_ofNat]; decide) E51
theorem E49 : reaches 49 :=
  ⟨0, by change fdCount 49 = 1; simp only [fd_eq, Nat.primeFactorsList_ofNat]; decide⟩
theorem E48 : reaches 48 :=
  step 2 (by simp only [fd_eq, Nat.primeFactorsList_ofNat]; decide) E49
theorem E47 : reaches 47 :=
  ⟨0, by change fdCount 47 = 1; simp only [fd_eq, Nat.primeFactorsList_ofNat]; decide⟩
theorem E46 : reaches 46 :=
  step 2 (by simp only [fd_eq, Nat.primeFactorsList_ofNat]; decide) E47
theorem E45 : reaches 45 :=
  step 2 (by simp only [fd_eq, Nat.primeFactorsList_ofNat]; decide) E46
theorem E44 : reaches 44 :=
  step 2 (by simp only [fd_eq, Nat.primeFactorsList_ofNat]; decide) E45
theorem E43 : reaches 43 :=
  ⟨0, by change fdCount 43 = 1; simp only [fd_eq, Nat.primeFactorsList_ofNat]; decide⟩
theorem E42 : reaches 42 :=
  step 3 (by simp only [fd_eq, Nat.primeFactorsList_ofNat]; decide) E44
theorem E41 : reaches 41 :=
  ⟨0, by change fdCount 41 = 1; simp only [fd_eq, Nat.primeFactorsList_ofNat]; decide⟩
theorem E40 : reaches 40 :=
  step 3 (by simp only [fd_eq, Nat.primeFactorsList_ofNat]; decide) E42
theorem E39 : reaches 39 :=
  step 2 (by simp only [fd_eq, Nat.primeFactorsList_ofNat]; decide) E40
theorem E38 : reaches 38 :=
  step 2 (by simp only [fd_eq, Nat.primeFactorsList_ofNat]; decide) E39
theorem E37 : reaches 37 :=
  ⟨0, by change fdCount 37 = 1; simp only [fd_eq, Nat.primeFactorsList_ofNat]; decide⟩
theorem E36 : reaches 36 :=
  step 2 (by simp only [fd_eq, Nat.primeFactorsList_ofNat]; decide) E37
theorem E35 : reaches 35 :=
  step 2 (by simp only [fd_eq, Nat.primeFactorsList_ofNat]; decide) E36
theorem E34 : reaches 34 :=
  step 2 (by simp only [fd_eq, Nat.primeFactorsList_ofNat]; decide) E35
theorem E33 : reaches 33 :=
  step 2 (by simp only [fd_eq, Nat.primeFactorsList_ofNat]; decide) E34
theorem E32 : reaches 32 :=
  step 2 (by simp only [fd_eq, Nat.primeFactorsList_ofNat]; decide) E33
theorem E31 : reaches 31 :=
  ⟨0, by change fdCount 31 = 1; simp only [fd_eq, Nat.primeFactorsList_ofNat]; decide⟩
theorem E30 : reaches 30 :=
  step 3 (by simp only [fd_eq, Nat.primeFactorsList_ofNat]; decide) E32
theorem E29 : reaches 29 :=
  ⟨0, by change fdCount 29 = 1; simp only [fd_eq, Nat.primeFactorsList_ofNat]; decide⟩
theorem E28 : reaches 28 :=
  step 2 (by simp only [fd_eq, Nat.primeFactorsList_ofNat]; decide) E29
theorem E27 : reaches 27 :=
  step 2 (by simp only [fd_eq, Nat.primeFactorsList_ofNat]; decide) E28
theorem E26 : reaches 26 :=
  step 2 (by simp only [fd_eq, Nat.primeFactorsList_ofNat]; decide) E27
theorem E25 : reaches 25 :=
  ⟨0, by change fdCount 25 = 1; simp only [fd_eq, Nat.primeFactorsList_ofNat]; decide⟩
theorem E24 : reaches 24 :=
  step 3 (by simp only [fd_eq, Nat.primeFactorsList_ofNat]; decide) E26
theorem E23 : reaches 23 :=
  ⟨0, by change fdCount 23 = 1; simp only [fd_eq, Nat.primeFactorsList_ofNat]; decide⟩
theorem E22 : reaches 22 :=
  step 2 (by simp only [fd_eq, Nat.primeFactorsList_ofNat]; decide) E23
theorem E21 : reaches 21 :=
  step 2 (by simp only [fd_eq, Nat.primeFactorsList_ofNat]; decide) E22
theorem E20 : reaches 20 :=
  step 2 (by simp only [fd_eq, Nat.primeFactorsList_ofNat]; decide) E21
theorem E19 : reaches 19 :=
  ⟨0, by change fdCount 19 = 1; simp only [fd_eq, Nat.primeFactorsList_ofNat]; decide⟩
theorem E18 : reaches 18 :=
  step 2 (by simp only [fd_eq, Nat.primeFactorsList_ofNat]; decide) E19
theorem E17 : reaches 17 :=
  ⟨0, by change fdCount 17 = 1; simp only [fd_eq, Nat.primeFactorsList_ofNat]; decide⟩
theorem E16 : reaches 16 :=
  ⟨0, by change fdCount 16 = 1; simp only [fd_eq, Nat.primeFactorsList_ofNat]; decide⟩
theorem E15 : reaches 15 :=
  step 2 (by simp only [fd_eq, Nat.primeFactorsList_ofNat]; decide) E16
theorem E14 : reaches 14 :=
  step 2 (by simp only [fd_eq, Nat.primeFactorsList_ofNat]; decide) E15
theorem E13 : reaches 13 :=
  ⟨0, by change fdCount 13 = 1; simp only [fd_eq, Nat.primeFactorsList_ofNat]; decide⟩
theorem E12 : reaches 12 :=
  step 2 (by simp only [fd_eq, Nat.primeFactorsList_ofNat]; decide) E13
theorem E11 : reaches 11 :=
  ⟨0, by change fdCount 11 = 1; simp only [fd_eq, Nat.primeFactorsList_ofNat]; decide⟩
theorem E10 : reaches 10 :=
  step 2 (by simp only [fd_eq, Nat.primeFactorsList_ofNat]; decide) E11
theorem E9 : reaches 9 :=
  ⟨0, by change fdCount 9 = 1; simp only [fd_eq, Nat.primeFactorsList_ofNat]; decide⟩
theorem E8 : reaches 8 :=
  step 2 (by simp only [fd_eq, Nat.primeFactorsList_ofNat]; decide) E9
theorem E7 : reaches 7 :=
  ⟨0, by change fdCount 7 = 1; simp only [fd_eq, Nat.primeFactorsList_ofNat]; decide⟩
theorem E6 : reaches 6 :=
  step 2 (by simp only [fd_eq, Nat.primeFactorsList_ofNat]; decide) E7
theorem E5 : reaches 5 :=
  ⟨0, by change fdCount 5 = 1; simp only [fd_eq, Nat.primeFactorsList_ofNat]; decide⟩
theorem E4 : reaches 4 :=
  ⟨0, by change fdCount 4 = 1; simp only [fd_eq, Nat.primeFactorsList_ofNat]; decide⟩
theorem E3 : reaches 3 :=
  ⟨0, by change fdCount 3 = 1; simp only [fd_eq, Nat.primeFactorsList_ofNat]; decide⟩
theorem E2 : reaches 2 :=
  ⟨0, by change fdCount 2 = 1; simp only [fd_eq, Nat.primeFactorsList_ofNat]; decide⟩

end OMA.Sol_oeis_a214625_R1_H1

open OMA.Sol_oeis_a214625_R1_H1 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a214625_R1.H1 := by
  intro n h1 h2
  interval_cases n
  · exact E2
  · exact E3
  · exact E4
  · exact E5
  · exact E6
  · exact E7
  · exact E8
  · exact E9
  · exact E10
  · exact E11
  · exact E12
  · exact E13
  · exact E14
  · exact E15
  · exact E16
  · exact E17
  · exact E18
  · exact E19
  · exact E20
  · exact E21
  · exact E22
  · exact E23
  · exact E24
  · exact E25
  · exact E26
  · exact E27
  · exact E28
  · exact E29
  · exact E30
  · exact E31
  · exact E32
  · exact E33
  · exact E34
  · exact E35
  · exact E36
  · exact E37
  · exact E38
  · exact E39
  · exact E40
  · exact E41
  · exact E42
  · exact E43
  · exact E44
  · exact E45
  · exact E46
  · exact E47
  · exact E48
  · exact E49
  · exact E50
  · exact E51
  · exact E52
  · exact E53
  · exact E54
  · exact E55
  · exact E56
  · exact E57
  · exact E58
  · exact E59
  · exact E60
  · exact E61
  · exact E62
  · exact E63
  · exact E64
  · exact E65
  · exact E66
  · exact E67
  · exact E68
  · exact E69
  · exact E70
  · exact E71
  · exact E72
  · exact E73
  · exact E74
  · exact E75
  · exact E76
  · exact E77
  · exact E78
  · exact E79
  · exact E80
  · exact E81
  · exact E82
  · exact E83
  · exact E84
  · exact E85
  · exact E86
  · exact E87
  · exact E88
  · exact E89
  · exact E90
  · exact E91
  · exact E92
  · exact E93
  · exact E94
  · exact E95
  · exact E96
  · exact E97
  · exact E98
  · exact E99
  · exact E100

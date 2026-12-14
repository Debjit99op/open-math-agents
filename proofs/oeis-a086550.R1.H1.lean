import OMAReductions.R_oeis_a086550_R1

-- Credit: @sashaMSU

namespace A086550Certificates

-- Encode each prime power as p + 100000 * (e - 1).
private abbrev Factors := List ℕ
private def p (a : ℕ) := a % 100000
private def e (a : ℕ) := a / 100000 + 1
private def value (fs : Factors) := (fs.map fun a => p a ^ e a).prod
private def divisorCount (fs : Factors) := (fs.map fun a => e a + 1).prod

private def factorsCheck : Factors → Bool
  | [] => true
  | a :: fs => decide (2 ≤ p a ∧ (p a).minFac = p a ∧
      Nat.gcd (p a) (value fs) = 1) && factorsCheck fs

private theorem factorsCheck_sound {fs : Factors} (h : factorsCheck fs = true) :
    (value fs).divisors.card = divisorCount fs := by
  induction fs with
  | nil => simp [value, divisorCount]
  | cons a fs ih =>
    simp only [factorsCheck, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hl, hm, hc⟩, ht⟩ := h
    have hp := Nat.prime_def_minFac.mpr (show 2 ≤ p a ∧ (p a).minFac = p a from ⟨hl, hm⟩)
    have cop : (p a).Coprime (value fs) := hc
    change (p a ^ e a * value fs).divisors.card = (e a + 1) * divisorCount fs
    rw [(cop.pow_left _).card_divisors_mul, ih ht, ← ArithmeticFunction.sigma_zero_apply,
      ArithmeticFunction.sigma_zero_apply_prime_pow hp]

private abbrev Certificate := Factors × Factors

/-- The product of the first factorization is one more than the product of the second. -/
private def checkPair (n : ℕ) (r : Certificate) : Bool :=
  (factorsCheck r.1 && factorsCheck r.2) &&
    decide (2 ≤ value r.1 ∧ value r.2 + 1 = value r.1 ∧
      divisorCount r.1 = divisorCount r.2 + n)

private theorem checkPair_sound {n : ℕ} {r : Certificate} (h : checkPair n r = true) :
    ∃ k : ℕ, 2 ≤ k ∧ k.divisors.card = (k - 1).divisors.card + n := by
  simp only [checkPair, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hFirst, hSecond⟩, hMin, hStep, hCount⟩ := h
  refine ⟨value r.1, hMin, ?_⟩
  have hm : value r.1 - 1 = value r.2 := by omega
  rw [hm, factorsCheck_sound hFirst, factorsCheck_sound hSecond, hCount]

private def checkRows (start : ℕ) : List Certificate → Bool
  | [] => true
  | r :: rs => checkPair start r && checkRows (start + 1) rs

private theorem checkRows_sound {rows : List Certificate} {start j : ℕ} (hj : j < rows.length)
    (h : checkRows start rows = true) :
    ∃ k : ℕ, 2 ≤ k ∧ k.divisors.card = (k - 1).divisors.card + (start + j) := by
  induction rows generalizing start j with
  | nil => simp at hj
  | cons r rs ih =>
    rw [checkRows, Bool.and_eq_true] at h
    obtain ⟨h0, hTail⟩ := h
    cases j with
    | zero => simpa using checkPair_sound h0
    | succ j =>
      have hj' : j < rs.length := by simpa using hj
      simpa [Nat.add_assoc, Nat.add_comm 1 j] using ih hj' hTail

/-- Factorizations of the consecutive witnesses in the OEIS A086550 b-file
(https://oeis.org/A086550/b086550.txt), compiled by Giovanni Resta with initial data from
Donovan Johnson. -/
private def witnesses : List Certificate :=
  [([3], [2]),
   ([2], []),
   ([2, 3], [5]),
   ([2, 100005], [100007]),
   ([100002, 3], [11]),
   ([100002, 100003], [5, 7]),
   ([200002, 3], [23]),
   ([300002, 100005], [3, 7, 19]),
   ([300002, 3], [47]),
   ([2, 100005, 37], [100043]),
   ([100002, 3, 5], [59]),
   ([300002, 100003], [11, 13]),
   ([200002, 3, 5], [7, 17]),
   ([500002, 100005], [3, 13, 41]),
   ([200002, 3, 7], [167]),
   ([500002, 100003], [100005, 23]),
   ([100002, 100003, 5], [179]),
   ([300002, 300003], [5, 7, 37]),
   ([300002, 3, 5], [239]),
   ([100002, 100003, 100011], [5, 13, 67]),
   ([2, 100003, 5, 7], [17, 37]),
   ([700002, 100003], [100007, 47]),
   ([200002, 100003, 5], [359]),
   ([100002, 100003, 100005], [29, 31]),
   ([500002, 3, 5], [7, 137]),
   ([900002, 100003], [5, 19, 97]),
   ([300002, 100003, 7], [19, 53]),
   ([500002, 300005], [3, 67, 199]),
   ([300002, 100003, 5], [719]),
   ([700002, 300003], [5, 11, 13, 29]),
   ([200002, 3, 5, 7], [839]),
   ([500002, 300003], [71, 73]),
   ([200002, 100003, 100005], [7, 257]),
   ([500002, 500003], [5, 7, 31, 43]),
   ([100002, 100003, 5, 7], [1259]),
   ([1100002, 100003], [191, 193]),
   ([300002, 3, 5, 7], [23, 73]),
   ([300002, 100003, 100007], [5, 17, 83]),
   ([300002, 200003, 7], [3023]),
   ([2, 100005, 13, 37, 41], [100003, 100331]),
   ([500002, 100003, 5], [2879]),
   ([300002, 100003, 100005], [59, 61]),
   ([300002, 300003, 5], [11, 19, 31]),
   ([900002, 300003], [7, 100017, 41]),
   ([200002, 100003, 5, 7], [11, 229]),
   ([500002, 100005, 100011], [100003, 100007, 439]),
   ([400002, 3, 5, 7], [3359]),
   ([500002, 100003, 100019], [5, 7, 13, 457]),
   ([500002, 200003, 7], [5, 41, 59]),
   ([700002, 100005, 100007], [3, 11, 13, 17, 43]),
   ([400002, 100003, 100005], [23, 313]),
   ([500002, 100003, 100005], [7, 100011, 17]),
   ([100002, 100003, 100005, 7], [6299]),
   ([1100002, 300003], [100005, 23, 577]),
   ([500002, 3, 5, 7], [6719]),
   ([500002, 100003, 100011], [5, 53, 263]),
   ([300002, 3, 100005, 7], [37, 227]),
   ([500002, 100003, 100007], [100013, 167]),
   ([300002, 100003, 5, 7], [5039]),
   ([100002, 500003, 100005], [269, 271]),
   ([200002, 3, 5, 7, 13], [61, 179]),
   ([700002, 100003, 100013], [300005, 7, 89]),
   ([200002, 200003, 5, 7], [7559]),
   ([300002, 300005, 100019], [100003, 211, 1901]),
   ([400002, 100003, 5, 17], [7, 13, 269]),
   ([700002, 100003, 100017], [5, 19, 43, 163]),
   ([400002, 100003, 7, 11], [100005, 887]),
   ([300002, 300003, 100007], [11, 23, 251]),
   ([200002, 100003, 100005, 7], [43, 293]),
   ([700002, 100003, 100011], [17, 100023, 31]),
   ([400002, 100003, 5, 7], [10079]),
   ([300002, 300003, 100005], [179, 181]),
   ([300002, 200003, 7, 11], [29, 31, 37]),
   ([100002, 100003, 100005, 100007], [11, 19, 211]),
   ([600002, 300003, 7], [100005, 2903]),
   ([900002, 100003, 100029], [5, 100011, 23, 557]),
   ([300002, 200003, 5, 7], [13, 1163]),
   ([700002, 100003, 100005], [239, 241]),
   ([300002, 3, 5, 7, 13], [21839]),
   ([300003, 100005, 100007, 100013], [1200002, 23, 89]),
   ([500002, 100003, 5, 7], [19, 1061]),
   ([500002, 100003, 300007], [100005, 11, 47, 107]),
   ([500002, 3, 100005, 7], [33599]),
   ([900002, 100003, 100011], [5, 7, 151, 211]),
   ([100002, 300003, 100005, 7], [100031, 59]),
   ([1100002, 100007, 100011], [3, 13, 31, 53, 379]),
   ([300002, 100003, 100005, 7], [113, 223]),
   ([500002, 300003, 100017], [100005, 100007, 1223]),
   ([200002, 100003, 5, 7, 13], [17, 41, 47]),
   ([500002, 300003, 100011], [7, 13, 61, 113]),
   ([200002, 100003, 5, 7, 23], [100011, 479]),
   ([900002, 100003, 100005], [13, 37, 479]),
   ([200002, 100003, 5, 7, 11], [53, 523]),
   ([300002, 500003, 100005], [100007, 11, 541]),
   ([200002, 200003, 100005, 7], [37799]),
   ([300002, 100005, 100007, 100011], [300003, 19, 23, 67]),
   ([300002, 300003, 5, 7], [67, 677]),
   ([500002, 300003, 100007], [5, 101, 503]),
   ([300002, 300003, 5, 13], [84239]),
   ([500002, 300003, 100005], [100019, 359]),
   ([400002, 100003, 100005, 13], [11, 67, 127]),
   ([500002, 100003, 300005], [599, 601]),
   ([100002, 100003, 100005, 7, 11], [100023, 131]),
   ([300002, 100003, 100011, 100013], [5, 200007, 17, 101]),
   ([400002, 100003, 100005, 7], [101, 499]),
   ([1100002, 100003, 100005], [7, 100031, 137]),
   ([100002, 100003, 100005, 7, 13], [81899])]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem witnesses_check : checkRows 0 witnesses = true := by decide +kernel

/-- The factorization certificates cover all indices from 0 to 106 inclusive. -/
theorem finiteBlock (n : ℕ) (hn : n ≤ 106) :
    ∃ k : ℕ, 2 ≤ k ∧ k.divisors.card = (k - 1).divisors.card + n := by
  have hLen : witnesses.length = 107 := by decide +kernel
  have hIndex : n < witnesses.length := by omega
  simpa using checkRows_sound hIndex witnesses_check

end A086550Certificates

theorem OMA.solution : OMA.R_oeis_a086550_R1.H1 :=
  A086550Certificates.finiteBlock

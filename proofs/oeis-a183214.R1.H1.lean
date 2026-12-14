import OMAReductions.R_oeis_a183214_R1

-- Step oeis-a183214.R1.H1: hypothesis H1 of reduction oeis-a183214.R1
-- Credit: @YevhenDiachenko0

namespace OMA.F1A183214

open OMA.S_oeis_a183214

/-- The 25 primes below 100; a prime square at most 10000 has one of them as its root. -/
def P : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
  73, 79, 83, 89, 97]

theorem P_prime : ∀ p ∈ P, p.Prime := by
  decide +kernel

/-- One step of the sum mask: bit `n` of `M m` is set when bit `n - p ^ 2` of `m` is, `p ∈ P`. -/
def M (m : ℕ) : ℕ := P.foldr (fun p acc => acc ||| (m <<< (p ^ 2))) 0

/-- `mk k` has bit `n` set only when `n` is a sum of `k` squares of primes. -/
def mk : ℕ → ℕ
  | 0 => 1
  | k + 1 => M (mk k)

theorem foldr_or_bit (g : ℕ → ℕ) (R : List ℕ) (i : ℕ)
    (h : (R.foldr (fun r acc => acc ||| g r) 0).testBit i = true) :
    ∃ r ∈ R, (g r).testBit i = true := by
  induction R with
  | nil => simp at h
  | cons s R ih =>
    rw [List.foldr_cons, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨r, hr, hb⟩ := ih h
      exact ⟨r, List.mem_cons_of_mem _ hr, hb⟩
    · exact ⟨s, List.mem_cons_self .., h⟩

theorem mask_rep : ∀ k n, (mk k).testBit n = true → Rep n k
  | 0, n, h => by
    rw [show mk 0 = 2 ^ 0 from rfl, Nat.testBit_two_pow] at h
    have h0 : n = 0 := by simpa [eq_comm] using h
    subst h0
    exact ⟨[], rfl, by simp, rfl⟩
  | k + 1, n, h => by
    obtain ⟨p, hpP, hbit⟩ := foldr_or_bit (fun p => mk k <<< (p ^ 2)) P n h
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hbit
    obtain ⟨hge, hb⟩ := hbit
    obtain ⟨l, hlen, hl, hs⟩ := mask_rep k (n - p ^ 2) hb
    refine ⟨p :: l, by simp [hlen], fun q hq => ?_, ?_⟩
    · rcases List.mem_cons.mp hq with rfl | hq
      · exact P_prime _ hpP
      · exact hl q hq
    · simp only [List.map_cons, List.sum_cons, hs]
      omega

/-- Union of the masks for `0, …, 8` prime squares. -/
def U : ℕ := ([0, 1, 2, 3, 4, 5, 6, 7, 8] : List ℕ).foldr (fun k acc => acc ||| mk k) 0

-- Each summand costs at least four, so short sums need no search.
theorem cost : ∀ l : List ℕ, (∀ p ∈ l, p.Prime) →
    4 * l.length ≤ (l.map (fun p => p ^ 2)).sum
  | [], _ => by simp
  | p :: t, h => by
    have hp := (h p (List.mem_cons_self ..)).two_le
    have hs : 4 ≤ p ^ 2 := Nat.pow_le_pow_left hp 2
    have ht := cost t (fun q hq => h q (List.mem_cons_of_mem _ hq))
    rw [List.length_cons, List.map_cons, List.sum_cons]
    omega

theorem H1_holds : OMA.R_oeis_a183214_R1.H1 := by
  intro n hn ⟨k, hk⟩
  by_cases h : n < 24
  · refine ⟨k, ?_, hk⟩
    obtain ⟨l, rfl, hl, rfl⟩ := hk
    have := cost l hl
    omega
  have check : (U ||| (2 ^ 24 - 1)) % 2 ^ 10001 = 2 ^ 10001 - 1 := by decide +kernel
  have hb := congrArg (fun x => x.testBit n) check
  have hn' : n < 10001 := by omega
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_or, Nat.testBit_two_pow_sub_one,
    hn', h, decide_true, decide_false, Bool.true_and, Bool.or_false] at hb
  obtain ⟨j, hj, bit⟩ := foldr_or_bit mk _ n hb
  refine ⟨j, ?_, mask_rep j n bit⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  omega

end OMA.F1A183214

theorem OMA.solution : OMA.R_oeis_a183214_R1.H1 := OMA.F1A183214.H1_holds

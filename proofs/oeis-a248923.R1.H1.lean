import OMAReductions.R_oeis_a248923_R1

/-!
# A248923, the first 400 indices

The witness indices k are from Michel Lagneau's table
https://oeis.org/A248923/b248923.txt (OEIS A248923).
The primality, indices and square identities are all checked here. We do not
need minimality of k. Each row gives k, p(n), p(k) and a square root.

The sieve encodes membership in a set of naturals by bits of a natural number.
A geometric series marks all multiples of a divisor except 0 and the divisor
itself. The seed 3 marks just 0 and 1. To read prime ranks, count the bits in
each complete 32768-bit block once and count the final partial block separately.
The parallel addition step groups adjacent fields in pairs. A zero high half
in each addend keeps carries inside the appropriate field.
-/

namespace A248923Rank

def bit (w : ℕ) := (1 : ℕ) <<< w
def marks (N p : ℕ) := (bit (p * (N / p + 1)) / (bit p - 1)) - (1 + bit p)
def sieve (N : ℕ) : List ℕ → ℕ
  | [] => 3
  | p :: ps => marks N p ||| sieve N ps
def bm (N : ℕ) (ps : List ℕ) := (bit N - 1) ^^^ sieve N ps
def mask (w : ℕ) := (bit 32768 - 1) / (bit w + 1)
def addPairs (w x : ℕ) := (x &&& mask w) + ((x >>> w) &&& mask w)
def pop (x : ℕ) : ℕ → ℕ
  | 0 => x
  | i+1 => addPairs (2^i) (pop x i)
def total (x : ℕ) := pop x 15 % bit 32768
def subtotal (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => subtotal m j + total ((m % bit ((j+1)*32768)) >>> (j*32768))
def score (m p : ℕ) :=
  let j := p / 32768
  subtotal m j + total ((m % bit p) >>> (j*32768))
def isRank (m k p : ℕ) := (p < 13300000) && decide (bit p ≤ m % bit (p+1)) && (score m p + 1 == k)
abbrev Row := ℕ × ℕ × ℕ × ℕ
def check (m : ℕ) : ℕ → List Row → Bool
  | _, [] => true
  | n, (k,a,b,d) :: rs =>
    let c := a*b - d*d
    n ≤ k && isRank m n a && isRank m k b && isRank m (n+k) c && a*b == c+d*d && check m (n+1) rs

/-- A word of k copies of the w-bit digit a (low bits first). -/
def copies (w a : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => 2^w * copies w a k + a

theorem bit_eq (w : ℕ) : bit w = 2^w := by simp [bit, Nat.shiftLeft_eq]

theorem copies_mul (w a k : ℕ) :
    (2^w-1) * copies w a k + a = 2^(w*k)*a := by
  induction k with
  | zero => simp [copies]
  | succ k ih =>
    rw [copies, Nat.mul_succ, pow_add, mul_right_comm, ← ih]
    have h := Nat.two_pow_pos w
    generalize 2^w = x at *
    cases x with
    | zero => omega
    | succ x => simp only [Nat.succ_sub_one]; ring

theorem copies_bit (w a : ℕ) (ha : a < 2^w) (k i : ℕ) :
    (copies w a k).testBit i = true ↔ i < w*k ∧ a.testBit (i % w) = true := by
  induction k generalizing i with
  | zero => simp [copies]
  | succ k ih =>
    rw [copies, Nat.testBit_two_pow_mul_add _ ha, Nat.mul_succ]
    split
    · rename_i h
      rw [Nat.mod_eq_of_lt h, and_iff_right (by omega : i < w*k+w)]
    · rename_i h
      rw [ih, Nat.mod_eq_sub_mod (by omega : i ≥ w)]
      exact and_congr_left' (by omega)

theorem marks_bit (N p i : ℕ) (hp : 2 ≤ p) (hi : i < N) :
    (marks N p).testBit i = true ↔ p < i ∧ p ∣ i := by
  have hp0 : 0 < p := by omega
  have ht := Nat.lt_mul_div_succ N hp0
  have hm := Nat.lt_two_pow_self (n := p)
  have hc : bit (p * (N / p + 1)) / (bit p - 1) = copies p 1 (N/p+1) := by
    rw [bit_eq, bit_eq]
    have h := copies_mul p 1 (N/p+1)
    rw [mul_one] at h
    exact (Nat.div_mod_unique (c := 1) (by omega : 0 < 2^p - 1)).mpr
      ⟨by rw [add_comm]; exact h, by omega⟩ |>.1
  unfold marks
  rw [hc, bit_eq]
  by_cases hn : N / p = 0
  · rw [hn] at ht ⊢
    simp [copies, show ¬ p < i by simp at ht; omega]
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [hk] at ht ⊢
  have he : copies p 1 (k.succ + 1) - (1 + 2^p) = 2^(p+p) * copies p 1 k := by
    rw [copies, copies, pow_add]
    exact Nat.sub_eq_of_eq_add (by ring)
  rw [he, Nat.testBit_two_pow_mul, Bool.and_eq_true, decide_eq_true_eq, copies_bit _ _ (by omega)]
  have mod : (i - (p + p)) % p = 0 ↔ p ∣ i - (p + p) :=
    Nat.dvd_iff_mod_eq_zero.symm
  have hbit (j : ℕ) : (1:ℕ).testBit j = true ↔ j = 0 := by
    rw [← pow_zero (2:ℕ), Nat.testBit_two_pow, decide_eq_true_eq, eq_comm]
  rw [hbit, mod]
  rw [Nat.mul_succ, Nat.mul_succ] at ht
  constructor
  · rintro ⟨h, -, hd⟩
    exact ⟨by omega, by simpa [Nat.sub_add_cancel h] using dvd_add hd (dvd_add (dvd_refl p) (dvd_refl p))⟩
  · rintro ⟨h,hd⟩
    have hu : p+p ≤ i := by
      have hh := Nat.le_of_dvd (by omega : 0 < i-p) (Nat.dvd_sub hd (dvd_refl p))
      omega
    exact ⟨hu, by omega, Nat.dvd_sub hd (dvd_add (dvd_refl p) (dvd_refl p))⟩

theorem sieve_bit (N i : ℕ) (ps : List ℕ) (hps : ∀ p ∈ ps, 2 ≤ p) (hi : i < N) :
    (sieve N ps).testBit i = true ↔ i < 2 ∨ ∃ p ∈ ps, p < i ∧ p ∣ i := by
  induction ps with
  | nil =>
    change ((2:ℕ)^2-1).testBit i = true ↔ _
    rw [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
    simp
  | cons p ps ih =>
    rw [sieve, Nat.testBit_or, Bool.or_eq_true, marks_bit _ _ _ (hps _ (by simp)) hi,
      ih (fun q hq => hps q (by simp [hq]))]
    simp only [List.mem_cons, or_and_right, exists_or, exists_eq_left]
    exact or_left_comm

/-- Put a single bit at each trial divisor. -/
def singles : List ℕ → ℕ
  | [] => 0
  | p :: ps => bit p ||| singles ps

theorem singles_bit (ps : List ℕ) (i : ℕ) : (singles ps).testBit i = true ↔ i ∈ ps := by
  induction ps with
  | nil => simp [singles]
  | cons p ps ih =>
    rw [singles, Nat.testBit_or, Bool.or_eq_true, bit_eq, Nat.testBit_two_pow,
      decide_eq_true_eq, ih, List.mem_cons, eq_comm (a := p)]

/-- Check small divisor coverage by running the same sieve up to B. -/
def valid (N B : ℕ) (ps : List ℕ) : Bool :=
  decide (N ≤ B*B) && ps.all (fun p => 2 ≤ p) &&
    ((sieve B ps ||| singles ps) % bit B == bit B - 1)

theorem bm_correct (N B : ℕ) (ps : List ℕ) (hv : valid N B ps = true)
    (i : ℕ) (hi : i < N) : (bm N ps).testBit i = true ↔ i.Prime := by
  simp only [valid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
  obtain ⟨⟨hN,hp⟩,hc⟩ := hv
  rw [bm, bit_eq, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, decide_eq_true hi]
  have h := sieve_bit N i ps hp hi
  simp only [Bool.true_xor, Bool.not_eq_true', ← Bool.not_eq_true]
  rw [h]
  constructor
  · intro hn
    by_contra hnprime
    have hi2 : 2 ≤ i := by omega
    have hsq := Nat.minFac_sq_le_self (by omega : 0 < i) hnprime
    have hb : i.minFac < B := by
      by_contra! hge
      have := Nat.mul_self_le_mul_self hge
      rw [pow_two] at hsq
      omega
    have hpr := Nat.minFac_prime (by omega : i ≠ 1)
    have h2 := hpr.two_le
    have hh := congrArg (fun x : ℕ => x.testBit i.minFac) hc
    simp only [bit_eq, Nat.testBit_mod_two_pow, decide_eq_true hb, Bool.true_and,
      Nat.testBit_or, Nat.testBit_two_pow_sub_one, Bool.or_eq_true, singles_bit,
      sieve_bit B _ ps hp hb] at hh
    rcases hh with ((hl | ⟨p,hp',hl,hd⟩) | hm)
    · omega
    · exact (Nat.prime_def_lt'.mp hpr).2 p (hp p hp') hl hd
    · exact hn (Or.inr ⟨i.minFac,hm,by nlinarith, Nat.minFac_dvd i⟩)
  · intro hpri hno
    rcases hno with hlt | ⟨p,hmem,hlt,hd⟩
    · exact (not_lt.mpr hpri.two_le) hlt
    · exact (Nat.prime_def_lt'.mp hpri).2 p (hp p hmem) hlt hd

theorem mask_copies {w k : ℕ} (h : (w+w)*k = 32768) (hw : 0 < w) :
    mask w = copies (w+w) (2^w-1) k := by
  rw [mask, bit_eq, bit_eq, ← h]
  apply Nat.div_eq_of_eq_mul_right (by positivity)
  have he := copies_mul (w+w) (2^w-1) k
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 2^w-1 by have := Nat.lt_two_pow_self (n := w); omega)
  rw [← mul_assoc, show (2^w - 1) * (2^w + 1) = 2^(w+w) - 1 by
    rw [pow_add]
    have := Nat.two_pow_pos w
    generalize 2^w = x at *
    cases x with
    | zero => omega
    | succ x => simp only [Nat.succ_sub_one]; exact Nat.eq_sub_of_add_eq (by ring)]
  rw [mul_comm (2^w-1), Nat.sub_one_mul]
  omega

/-- Get the w bits starting at position u. -/
def win (x u w : ℕ) := (x >>> u) % 2^w

theorem win_bit (x u w i : ℕ) :
    (win x u w).testBit i = (decide (i < w) && x.testBit (u+i)) := by
  rw [win, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]

theorem win_mask (x u w : ℕ) (hw : 0 < w) (hd : w+w ∣ 32768)
    (hu : w+w ∣ u) (hub : u+(w+w) ≤ 32768) :
    win (x &&& mask w) u (w+w) = win x u w := by
  obtain ⟨k,hk⟩ := hd
  rw [mask_copies hk.symm hw]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [win_bit, win_bit, Nat.testBit_and]
  by_cases hi : i < w+w
  · have hm : (copies (w+w) (2^w-1) k).testBit (u+i) = true ↔ i < w := by
      have hlt : 2^w - 1 < 2^(w+w) := by
        have := Nat.pow_le_pow_right (by decide : 0 < 2) (show w ≤ w+w by omega)
        have := Nat.two_pow_pos w
        omega
      rw [copies_bit _ _ hlt, Nat.testBit_two_pow_sub_one, decide_eq_true_eq,
        Nat.add_mod, Nat.mod_eq_zero_of_dvd hu, zero_add, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hi]
      omega
    simp only [decide_eq_true hi, Bool.true_and]
    by_cases hw' : i < w
    · simp [hm.mpr hw', hw']
    · simp [Bool.eq_false_iff.mpr (mt hm.mp hw'), hw']
  · simp [hi, show ¬ i < w by omega]

theorem mask_carry (x y u w : ℕ) (hw : 0 < w) (hd : w+w ∣ 32768)
    (hu : w+w ∣ u) (hub : u ≤ 32768) :
    (x &&& mask w) % 2^u + (y &&& mask w) % 2^u < 2^u := by
  obtain ⟨k, rfl⟩ := hu
  cases k with
  | zero => simp [Nat.mod_one]
  | succ k =>
    rw [Nat.mul_succ] at *
    let a := (w+w)*k
    have hl (z : ℕ) : (z &&& mask w) % 2^(a+(w+w)) < 2^w * 2^a := by
      have hh := win_mask z a w hw hd (dvd_mul_right _ k) hub
      have hh' : win (z &&& mask w) a (w+w) < 2^w := by
        rw [hh]
        exact Nat.mod_lt _ (Nat.two_pow_pos w)
      rw [win, Nat.shiftRight_eq_div_pow, ← Nat.mod_mul_right_div_self, ← pow_add] at hh'
      exact (Nat.div_lt_iff_lt_mul (by positivity)).mp hh'
    have hbound : 2^w * 2^a + 2^w * 2^a ≤ 2^(a+(w+w)) := by
      rw [← two_mul, ← mul_assoc, ← pow_succ', ← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    exact lt_of_lt_of_le (Nat.add_lt_add (hl x) (hl y)) hbound

theorem win_add (x y u w : ℕ) (hc : x % 2^u + y % 2^u < 2^u)
    (hb : win x u w + win y u w < 2^w) :
    win (x+y) u w = win x u w + win y u w := by
  have he : (x+y) / 2^u = x / 2^u + y / 2^u := by
    refine ((Nat.div_mod_unique (c := x % 2^u + y % 2^u) (Nat.two_pow_pos u)).mpr ⟨?_,hc⟩).1
    rw [mul_add]
    have := Nat.mod_add_div x (2^u)
    have := Nat.mod_add_div y (2^u)
    omega
  simp only [win, Nat.shiftRight_eq_div_pow] at *
  rw [he, Nat.add_mod, Nat.mod_eq_of_lt hb]

theorem win_pairs (x u w : ℕ) (hw : 0 < w) (hd : w+w ∣ 32768)
    (hu : w+w ∣ u) (hub : u+(w+w) ≤ 32768) :
    win (addPairs w x) u (w+w) = win x u w + win x (u+w) w := by
  have hs : win (x >>> w) u w = win x (u+w) w := by
    simp only [win, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, pow_add, mul_comm]
  rw [addPairs, win_add _ _ _ _ (mask_carry x (x >>> w) u w hw hd hu (by omega))]
  · rw [win_mask _ _ _ hw hd hu hub, win_mask _ _ _ hw hd hu hub, hs]
  · rw [win_mask _ _ _ hw hd hu hub, win_mask _ _ _ hw hd hu hub]
    have h (z : ℕ) : win z u w < 2^w := Nat.mod_lt _ (Nat.two_pow_pos w)
    have hl : 2^w + 2^w ≤ 2^(w+w) := by
      rw [← two_mul, ← pow_succ']
      exact Nat.pow_le_pow_right (by decide) (by omega)
    exact lt_of_lt_of_le (Nat.add_lt_add (h _) (h _)) hl

theorem pop_correct (x j u : ℕ) (hj : j ≤ 15) (hu : 2^j ∣ u)
    (hub : u+2^j ≤ 32768) :
    win (pop x j) u (2^j) = Nat.count (fun i => x.testBit (u+i) = true) (2^j) := by
  induction j generalizing u with
  | zero =>
    have he := Nat.count_succ (fun i => x.testBit (u+i) = true) 0
    rw [zero_add] at he
    rw [pop, pow_zero, he, Nat.count_zero, zero_add, add_zero, win,
      Nat.shiftRight_eq_div_pow, pow_one, Nat.testBit_eq_decide_div_mod_eq]
    simp only [decide_eq_true_eq]
    split <;> omega
  | succ j ih =>
    have hd := Nat.pow_dvd_pow 2 hj
    change 2^(j+1) ∣ 32768 at hd
    rw [pow_succ, mul_two] at hu hub hd
    have hu' : 2^j ∣ u := dvd_trans (dvd_add (dvd_refl _) (dvd_refl _)) hu
    rw [pop, pow_succ, mul_two, win_pairs _ _ _ (by positivity) hd hu hub, Nat.count_add,
      ih u (by omega) hu' (by omega), ih (u+2^j) (by omega) (dvd_add hu' (dvd_refl _)) (by omega)]
    simp only [Nat.add_assoc]

/-- Number of set bits in a word of at most 32768 bits. -/

theorem total_correct (x : ℕ) :
    total x = Nat.count (fun i => x.testBit i = true) 32768 := by
  have he := pop_correct x 15 0 le_rfl (dvd_zero _) le_rfl
  change win (pop x 15) 0 32768 = Nat.count _ 32768 at he
  simpa only [total, bit_eq, win, Nat.shiftRight_zero, zero_add] using he

/-- Count a slice by discarding whole lower blocks after truncating at the upper end. -/
theorem count_slice (m u p : ℕ) (hu : u ≤ p) (hp : p ≤ u + 32768) :
    Nat.count (fun i => m.testBit i = true) u + total ((m % bit p) >>> u)
      = Nat.count (fun i => m.testBit i = true) p := by
  rw [total_correct, bit_eq]
  conv => rhs; rw [← Nat.add_sub_of_le hu, Nat.count_add]
  apply congrArg (Nat.count (fun i => m.testBit i = true) u + ·)
  rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
  apply congrArg Finset.card
  ext i
  simp only [Finset.mem_filter, Finset.mem_range, Nat.testBit_shiftRight, Nat.testBit_mod_two_pow,
    Bool.and_eq_true, decide_eq_true_eq]
  rw [← and_assoc]
  exact and_congr_left' (by omega)

theorem subtotal_correct (m j : ℕ) : subtotal m j =
    Nat.count (fun i => m.testBit i = true) (j*32768) := by
  induction j with
  | zero => simp [subtotal]
  | succ j ih =>
    rw [subtotal, ih]
    exact count_slice _ _ _ (by omega) (by omega)

theorem score_correct (m p : ℕ) : score m p = Nat.count (fun i => m.testBit i = true) p := by
  unfold score
  dsimp only
  rw [subtotal_correct]
  exact count_slice _ _ _ (by omega) (by omega)

theorem rank_correct (m : ℕ)
    (hm : ∀ i < 13300000, m.testBit i = true ↔ Nat.Prime i)
    (k p : ℕ) (h : isRank m k p = true) : Nat.nth Nat.Prime (k-1) = p := by
  simp only [isRank, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bit_eq, score_correct] at h
  obtain ⟨⟨hp, ht⟩, rfl⟩ := h
  have hw : (m % 2^(p+1)).testBit p = true :=
    Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt ht (Nat.mod_lt _ (Nat.two_pow_pos _))
  rw [Nat.testBit_mod_two_pow, decide_eq_true (by omega : p < p+1), Bool.true_and] at hw
  have he : Nat.count (fun i => m.testBit i = true) p = Nat.count Nat.Prime p := by
    rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
    apply congrArg Finset.card
    exact Finset.filter_congr (fun i hi => hm i (lt_trans (Finset.mem_range.mp hi) hp))
  rw [he, Nat.add_sub_cancel]
  exact Nat.nth_count ((hm p hp).mp hw)

theorem sound (m : ℕ) (hm : ∀ i < 13300000, m.testBit i = true ↔ Nat.Prime i)
    (rs : List Row) (n : ℕ) (h : check m n rs = true) :
    ∀ j, n ≤ j → j < n + rs.length →
      ∃ k : ℕ, j ≤ k ∧ IsSquare ((Nat.nth Nat.Prime (j-1) : ℤ) *
        (Nat.nth Nat.Prime (k-1) : ℤ) - (Nat.nth Nat.Prime (j+k-1) : ℤ)) := by
  induction rs generalizing n with
  | nil => simp only [List.length_nil]; intros; omega
  | cons r rs ih =>
    obtain ⟨k,a,b,d⟩ := r
    simp only [check, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨hk,ha⟩,hb⟩,hc⟩,hd⟩,hr⟩ := h
    intro j hj hj'
    rw [List.length_cons] at hj'
    by_cases hnj : n = j
    · subst j
      generalize a*b - d*d = c at hc hd
      refine ⟨k,hk,(d : ℤ),?_⟩
      rw [rank_correct _ hm _ _ ha, rank_correct _ hm _ _ hb, rank_correct _ hm _ _ hc,
        ← Nat.cast_mul, hd, Nat.cast_add, Nat.cast_mul]
      ring
    · exact ih (n+1) hr j (by omega) (by omega)

/-- Trial divisors. Only their coverage up to the square-root bound is needed. -/
def divisors : List ℕ :=
  let small := sieve 3650 [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59]
  (List.range 3650).filter fun p => (small >>> p) % 2 == 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem coverage : valid 13300000 3650 divisors = true := by decide +kernel

def witnesses : List Row :=
  [(1,2,2,1),
   (3,3,5,2),
   (5,5,11,6),
   (57,7,269,40),
   (99,11,523,72),
   (10,13,29,18),
   (30,17,113,42),
   (17,19,59,32),
   (28,23,107,48),
   (91,29,467,114),
   (398,31,2729,286),
   (2638,37,23719,924),
   (292,41,1907,276),
   (1383,43,11471,694),
   (69,47,347,126),
   (1055,53,8431,662),
   (860,59,6673,622),
   (679,61,5081,552),
   (10782,67,113921,2742),
   (5440,71,53327,1932),
   (1630,73,13781,996),
   (997,79,7883,784),
   (640,83,4751,624),
   (34,89,139,110),
   (186,97,1109,326),
   (1248,101,10163,1008),
   (102,103,557,238),
   (2039,107,17761,1372),
   (1457,109,12163,1146),
   (95,113,499,236),
   (7621,127,77557,3126),
   (3980,131,37573,2210),
   (273,137,1753,488),
   (4005,139,37871,2286),
   (1071,149,8599,1128),
   (889,151,6911,1018),
   (56,157,263,202),
   (6309,163,62897,3192),
   (4295,167,41039,2610),
   (211,173,1297,472),
   (6423,179,64109,3378),
   (1004,181,7949,1196),
   (2689,191,24151,2142),
   (427,193,2963,754),
   (542,197,3917,876),
   (463,199,3299,808),
   (2430,211,21647,2132),
   (4815,223,46591,3216),
   (223,227,1409,564),
   (277,229,1787,638),
   (70,233,349,284),
   (29151,239,339583,8990),
   (2999,241,27437,2566),
   (6596,251,66067,4064),
   (5037,257,49009,3542),
   (6727,263,67523,4206),
   (383,269,2647,842),
   (1652,271,13999,1944),
   (12778,277,137219,6154),
   (87,281,449,354),
   (89,283,461,360),
   (10021,293,104959,5536),
   (3057,307,28019,2928),
   (11111,311,117763,6042),
   (4975,313,48353,3884),
   (38924,317,466087,12136),
   (3767,331,35363,3416),
   (393,337,2699,952),
   (8728,347,90121,5584),
   (65071,349,815291,16844),
   (112,353,613,464),
   (4496,359,43013,3924),
   (9855,367,103007,6140),
   (152,373,881,572),
   (26944,379,311897,10858),
   (375,383,2557,988),
   (552,389,4003,1246),
   (369284,397,5321621,45906),
   (13651,401,147689,7686),
   (11536,409,122653,7074),
   (43335,419,523597,14794),
   (293,421,1913,896),
   (1188,431,9623,2034),
   (2506,433,22391,3110),
   (592,439,4337,1378),
   (44098,443,533641,15358),
   (1581,449,13313,2442),
   (12600,457,135277,7854),
   (2971,461,27091,3530),
   (98,463,521,490),
   (38462,467,460063,14642),
   (5527,479,54331,5096),
   (12795,487,137413,8172),
   (1967,491,17047,2890),
   (8356,499,85889,6540),
   (352,503,2377,1092),
   (2834,509,25741,3616),
   (5277,521,51563,5178),
   (1912,523,16493,2934),
   (1318,541,10847,2420),
   (285856,547,4040627,46970),
   (2385,557,21211,3434),
   (493,563,3529,1408),
   (251,569,1597,952),
   (11777,571,125507,8458),
   (6287,577,62627,6006),
   (604,587,4447,1614),
   (3970,593,37507,4712),
   (8933,599,92467,7436),
   (1103,601,8849,2304),
   (1336,607,11003,2582),
   (1467,613,12269,2740),
   (22092,617,250741,12428),
   (793,619,6079,1938),
   (35076,631,415957,16188),
   (1380,641,11443,2706),
   (323,643,2141,1172),
   (1030,647,8219,2304),
   (1129,653,9103,2436),
   (115660,659,1521031,31636),
   (6838,661,68791,6738),
   (6983,673,70481,6882),
   (88242,677,1134883,27698),
   (211,683,1297,940),
   (662,691,4951,1848),
   (3215,701,29629,4554),
   (10104,709,105977,8662),
   (1509,719,12637,3012),
   (428292,727,6241661,67316),
   (6607,733,66179,6960),
   (12056,739,128813,9750),
   (14833,743,161773,10956),
   (606,751,4457,1828),
   (5387,757,52769,6316),
   (459,761,3253,1572),
   (2334,769,20731,3990),
   (1506,773,12611,3120),
   (8282,787,85049,8176),
   (2610,797,23447,4320),
   (188,809,1123,952),
   (162,811,953,878),
   (2482,821,22133,4260),
   (2876,823,26171,4638),
   (1170,827,9439,2792),
   (33401,829,394007,18062),
   (10790,839,114001,9774),
   (936,853,7349,2502),
   (1159,857,9371,2832),
   (29141,859,339373,17064),
   (1827,863,15661,3674),
   (17006,877,188029,12834),
   (15891,881,174673,12398),
   (2232,883,19717,4170),
   (6020,887,59557,7264),
   (185376,907,2533733,47912),
   (11621,911,123661,10608),
   (8818,919,91163,9148),
   (210,929,1291,1094),
   (6649,937,66713,7902),
   (4056,941,38453,6012),
   (45653,947,554347,22900),
   (380,953,2617,1578),
   (584,967,4259,2028),
   (666,971,4973,2196),
   (41529,977,499879,22088),
   (618,983,4561,2116),
   (6780,991,68087,8210),
   (881,997,6841,2610),
   (528,1009,3797,1956),
   (4934,1013,47869,6960),
   (148225,1019,1990081,45010),
   (66615,1021,836153,29204),
   (258,1031,1627,1294),
   (144817,1033,1940123,44746),
   (295,1039,1933,1416),
   (623,1049,4603,2196),
   (4059,1051,38501,6358),
   (12655,1061,135851,12000),
   (4102,1063,38933,6430),
   (1650,1069,13967,3862),
   (2396,1087,21341,4814),
   (43109,1091,520633,23822),
   (928,1093,7253,2814),
   (769,1097,5851,2532),
   (75502,1103,958369,32498),
   (21083,1109,238267,16248),
   (544,1117,3923,2092),
   (34442,1123,407861,21392),
   (16315,1129,179719,14238),
   (948,1151,7487,2934),
   (14613,1153,159191,13542),
   (3863,1163,36451,6508),
   (3216,1171,29633,5888),
   (92972,1181,1200527,37638),
   (62168,1187,775949,30336),
   (1082,1193,8689,3218),
   (13120,1201,141269,13020),
   (921,1213,7211,2956),
   (16085,1217,176983,14670),
   (119452,1223,1575517,43878),
   (107503,1229,1405597,41546),
   (772,1231,5867,2686),
   (1008,1237,8009,3146),
   (2405,1249,21419,5170),
   (527,1259,3793,2184),
   (2067,1277,18043,4798),
   (3886,1279,36653,6844),
   (1013,1283,8059,3214),
   (43746,1289,528973,26102),
   (6587,1291,65957,9224),
   (93564,1297,1209269,39588),
   (34758,1301,411823,23138),
   (5960,1303,58967,8762),
   (319105,1307,4549021,77078),
   (978,1319,7703,3186),
   (14979,1321,163573,14694),
   (27252,1327,315697,20460),
   (34477,1361,408283,23564),
   (5923,1367,58511,8940),
   (806,1373,6199,2916),
   (7358,1381,74597,10146),
   (419,1399,2897,2012),
   (822,1409,6317,2982),
   (11820,1423,126011,13386),
   (634,1427,4691,2586),
   (6263,1429,62327,9434),
   (16766,1433,185221,16286),
   (2922,1439,26647,6190),
   (7823,1447,79861,10746),
   (13357,1451,144203,14460),
   (93863,1453,1213259,41972),
   (427,1459,2963,2078),
   (15139,1471,165553,15600),
   (620,1481,4583,2604),
   (7542,1483,76679,10660),
   (17151,1487,189799,16794),
   (5793,1489,57131,9220),
   (459522,1493,6731401,100216),
   (453,1499,3203,2190),
   (2485,1511,22157,5784),
   (960,1523,7561,3392),
   (41015,1531,493277,27472),
   (361,1543,2437,1938),
   (404357,1549,5868217,95310),
   (327895,1553,4683589,85258),
   (24534,1559,281227,20932),
   (11615,1567,123593,13912),
   (59284,1571,736741,34010),
   (52885,1579,650873,32048),
   (799,1583,6131,3114),
   (121442,1597,1604111,50598),
   (4088,1601,38791,7878),
   (97388,1607,1262917,45036),
   (5944,1609,58757,9720),
   (4991,1613,48523,8844),
   (13058,1619,140587,15082),
   (29362,1621,342233,23546),
   (2734,1627,24691,6336),
   (29823,1637,348043,23862),
   (400,1657,2741,2130),
   (2201,1663,19427,5682),
   (9388,1667,97609,12752),
   (420,1669,2903,2200),
   (4297,1693,41051,8334),
   (62419,1697,779341,36356),
   (59685,1699,742199,35500),
   (287,1709,1873,1788),
   (50326,1721,616219,32556),
   (1310,1723,10739,4300),
   (30217,1733,353047,24728),
   (555,1741,4019,2644),
   (25401,1747,292223,22588),
   (37273,1753,444109,27894),
   (88297,1759,1135657,44682),
   (25141,1777,289019,22656),
   (8223,1783,84377,12262),
   (1646,1787,13921,4986),
   (567,1789,4127,2716),
   (4036,1801,38237,8296),
   (124675,1811,1650553,54658),
   (38126,1823,455491,28808),
   (8316,1831,85439,12504),
   (6810,1847,68489,11244),
   (13183,1861,141971,16250),
   (11806,1867,125813,15322),
   (14693,1871,160087,17302),
   (7490,1873,76081,11934),
   (33016,1877,389401,27028),
   (46238,1879,562297,32496),
   (1446,1889,12073,4774),
   (116962,1901,1539973,54092),
   (3592,1907,33563,7998),
   (84544,1913,1083721,45520),
   (10439,1931,109843,14560),
   (3806,1933,35831,8320),
   (247008,1949,3451411,81996),
   (9824,1951,102593,14144),
   (927,1973,7247,3780),
   (30507,1979,356803,26566),
   (70149,1987,884417,41910),
   (222230,1993,3081061,78342),
   (73500,1997,930323,43092),
   (2294,1999,20323,6372),
   (1501,2003,12569,5016),
   (249132,2011,3484421,83688),
   (3785,2017,35537,8464),
   (36655,2027,436091,29724),
   (301704,2029,4282423,93192),
   (1475,2039,12347,5016),
   (551672,2053,8189561,129634),
   (3580,2063,33427,8302),
   (445,2069,3121,2540),
   (49863,2081,610063,35622),
   (83041,2083,1063079,47046),
   (5122,2087,49877,10200),
   (454,2089,3209,2588),
   (59568,2099,740527,39416),
   (46749,2111,569083,34652),
   (56094,2113,693827,38280),
   (2829,2129,25679,7392),
   (381365,2131,5508761,108322),
   (946,2137,7477,3996),
   (16830,2141,185947,19948),
   (1524,2143,12781,5232),
   (80885,2153,1032701,47142),
   (1678,2161,14303,5558),
   (509,2179,3637,2814),
   (480789,2203,7064977,124728),
   (62995,2207,787123,41670),
   (805,2213,6197,3702),
   (25745,2221,296687,25664),
   (1380,2237,11443,5058),
   (104297,2239,1360517,55180),
   (104568,2243,1364299,55306),
   (237538,2251,3309473,86292),
   (2830,2267,25693,7630),
   (9344,2269,97103,14840),
   (603,2273,4441,3176),
   (2543,2281,22751,7202),
   (994,2287,7873,4242),
   (9347,2293,97151,14922),
   (11941,2297,127507,17110),
   (3060,2309,28051,8046),
   (867028,2311,13292753,175232),
   (15667,2333,172009,20028),
   (5582,2339,54907,11330),
   (9999,2341,104723,15654),
   (4094,2347,38861,9548),
   (51989,2351,638767,38744),
   (11405,2357,121171,16896),
   (39726,2371,476243,33596),
   (137363,2377,1832669,65988),
   (8778,2381,90697,14692),
   (26578,2383,307091,27046),
   (10440,2389,109847,16196),
   (12334,2393,132103,17776),
   (62782,2399,784243,43366),
   (87929,2411,1130641,52200),
   (1592,2417,13421,5694),
   (585,2423,4261,3212),
   (363263,2437,5228441,112856),
   (378482,2441,5463721,115462),
   (8075,2447,82601,14214),
   (619,2459,4567,3350),
   (139826,2467,1868051,67872),
   (18667,2473,208379,22696),
   (26571,2477,306991,27570),
   (11640,2503,123863,17604),
   (3936,2521,37139,9674),
   (1633,2531,13807,5910),
   (2810,2539,25471,8040),
   (71328,2543,900719,47850),
   (13319,2549,143687,19134),
   (548,2551,3947,3172),
   (45635,2557,554117,37634),
   (1998,2579,17383,6694),
   (479,2591,3407,2970),
   (33644,2593,397289,32090),
   (62681,2609,782891,45186),
   (647533,2617,9723893,159492),
   (53566,2621,660013,41584),
   (30855,2633,361411,30842),
   (28220,2647,327647,29444),
   (1468,2657,12277,5710),
   (30423,2659,355559,30742),
   (1732,2663,14779,6272),
   (1072,2671,8609,4794),
   (151694,2677,2039819,73882),
   (38136,2683,455603,34956),
   (12464,2687,133583,18942),
   (312456,2689,4446821,109330),
   (445,2693,3121,2898),
   (60480,2699,753229,45080),
   (4153,2707,39451,10332),
   (97762,2711,1268011,58620),
   (524253,2713,7753439,145008),
   (2021,2719,17579,6912),
   (1299,2729,10651,5390),
   (2777,2731,25163,8288),
   (44907,2741,544403,38622)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem verified : check (bm 13300000 divisors) 1 witnesses = true := by decide +kernel

end A248923Rank

open A248923Rank

theorem OMA.solution : OMA.R_oeis_a248923_R1.H1 := by
  intro n hn h400
  have hw : witnesses.length = 400 := by decide +kernel
  exact sound _ (bm_correct _ _ _ coverage) _ _ verified n hn (by omega)

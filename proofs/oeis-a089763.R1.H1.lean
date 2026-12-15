import OMAReductions.R_oeis_a089763_R1

/-! Every witness is chosen so that a large power of two divides `p - 1`; then one power of `3` proves it prime. -/

open Nat

theorem proth {p k M : ℕ} (a : 2 ^ (k + 1) * M + 1 = p) (b : M % 2 = 1) (h : 2 * p < 8 ^ (k + 1))
    (j : M < 2 ^ (k + 1) ∨ M / 2 ^ (k + 1) % 2 = 1) (e : (3 : ZMod p) ^ (2 ^ k * M) = -1) : p.Prime := by
  by_contra y
  have F2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
  rw [show 8 ^ (k + 1) = (2 ^ (k + 1)) ^ 3 by rw [← pow_mul, mul_comm, pow_mul]; rfl] at h
  have K : 0 < 2 ^ k := by positivity
  have P : 1 < p := by nlinarith [show 0 < M by omega]
  have Q := minFac_prime P.ne'
  obtain ⟨r, R⟩ := minFac_dvd p
  generalize z : p.minFac = q at *
  have := Fact.mk Q
  have q2 : 2 < q := by
    refine Q.two_le.lt_of_ne fun x => ?_
    have : 2 ^ (k + 1) * M = 2 * (2 ^ k * M) := by ring
    subst x; omega
  have := Fact.mk q2
  have E : ((3 : ZMod q) ^ M) ^ 2 ^ k = -1 := by
    have := congrArg (ZMod.castHom (z ▸ minFac_dvd p) (ZMod q)) e
    rwa [map_pow, map_neg, map_one, map_ofNat, mul_comm, pow_mul] at this
  have O : orderOf ((3 : ZMod q) ^ M) = 2 ^ (k + 1) :=
    orderOf_eq_prime_pow (by rw [E]; exact ZMod.neg_one_ne_one) (by rw [pow_succ, pow_mul, E]; norm_num)
  obtain ⟨c, C⟩ : 2 ^ (k + 1) ∣ q - 1 := O ▸ orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one fun x => by
    rw [x, zero_pow K.ne'] at E; exact zero_ne_one (by linear_combination -E))
  generalize 2 ^ (k + 1) = F at *
  have q1 : q = F * c + 1 := by omega
  have r1 : 1 < r := by
    rcases r with _ | _ | r
    · omega
    · exact absurd (by rw [R, zero_add, mul_one]; exact Q) y
    · omega
  have F0 : 0 < F := by omega
  have w : F * (c * r) + r = F * M + 1 := by rw [a, R, q1]; ring
  have m : c * r ≤ M := by nlinarith
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le m
  have r2 : r = F * d + 1 := by nlinarith
  have c0 : 0 < c := Nat.pos_of_ne_zero fun x => by subst x; omega
  have d0 : 0 < d := Nat.pos_of_ne_zero fun x => by subst x; omega
  have g : c * r + d = F * (c * d) + (c + d) := by rw [r2]; ring
  have l : 2 * (c * d) < F := by
    by_contra x
    have : F ^ 2 * (c * d) ≤ p := by rw [R, q1, r2]; nlinarith
    nlinarith [sq_nonneg F, Nat.mul_le_mul_left (F ^ 2) (not_lt.1 x)]
  have n : c + d < F := by nlinarith
  rw [g] at b j
  rcases j with j | j
  · nlinarith [Nat.mul_pos c0 d0]
  · rw [Nat.mul_add_div F0, Nat.div_eq_of_lt n, add_zero, Nat.mul_mod] at j
    rw [F2, show 2 * 2 ^ k * (c * d) = 2 * (2 ^ k * (c * d)) by ring] at b
    rcases Nat.mod_two_eq_zero_or_one c with x | x <;> rcases Nat.mod_two_eq_zero_or_one d with y | y <;>
      simp [x, y] at j
    omega

def w (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | f + 1, e => w p f (e / 64) ^ 64 * 3 ^ (e % 64) % p

theorem t (p f e : ℕ) (h : e < 64 ^ f) : (w p f e : ZMod p) = 3 ^ e := by
  induction f generalizing e with
  | zero => simp_all [w]
  | succ f i =>
    simp only [w, ZMod.natCast_mod, cast_mul, cast_pow, i (e / 64) (by omega), cast_ofNat]
    rw [← pow_mul, ← pow_add, div_add_mod']

def W (k m : ℕ) := m * 2 ^ k + 1

def L : List ℕ := [
  17, 127, 1229, 13313, 133121, 1376513, 17297921, 173621249, 1256765441, 17503830017, 157436796929,
  1756512649217, 0xc17a2cb0001, 0x7d3351bc0001, 0x577118efc0001, 0x2b665e10e80001, 0x2765bd832d00001,
  0x1314350d7ae00001, 0xaac44144d8000001, 0x736d56b9b77000001, 0x5f1959f2138f000001, 0x2de471c16cacc000001,
  0x19ed4fccd41e30000001, 0x14e83dfe3f7e9d0000001, 0xd0a8dfbe6af0e40000001, 0x654533f983cc2940000001,
  W 32 0x59e452de38b8649, W 34 0xabdc3268b86af21, W 33 0xde1881ea732a09af,
  W 35 0x2cd8f643e8540ec95, W 36 0x9b1830df1ddcbcb87, W 37 0x326c7f362d4eff487d,
  W 38 0x10e4ad8d667d49d4e03, W 39 0x6008c96abaa73b66a4b, W 40 0x217024e0f337414d74cf,
  W 45 0x7ac02b0b42c8435d3f9, W 42 0x24fd82ce53fbd4615f83d, W 46 0x19e3eef2f577b7cfc09d5,
  W 44 0x536c52a0627d16329f417b, W 46 0xb33a8307b662198279d455,
  W 49 0xc9863626e783cb6213177f, W 48 0xe6d61b6f9b39f68c3938dff,
  W 50 0x32440a88e98c01e9fb2a99af, W 50 0x1c3ee2be590a7111258ee7b27,
  W 52 0x3c1323b97ecb20176405d2ccb, W 53 0x115dc37314e17e4816833281f1,
  W 54 0x798ac8cdde4450485d319c772f, W 56 0x12f4befc665d557fdf50f0420ff,
  W 56 0x9171c5e57436b6a9bfa108e84cf, W 57 0x3bedbecad41f2e8b03f95f0f80c7,
  W 58 0xd979cfb659839d0fd7591d79df29, W 61 0x10f98b3301f3fbe994f55f37d49a1,
  W 62 0x68ee3326e13d7c395c96115fbb2ab, W 64 0xdfbce00aa13e33e9627cdec48b8c9,
  W 63 0x1482744106ba58997dc91bf0bc7f7cf, W 63 0xa06fe72d2cf3547e80ce60ad2435753,
  W 64 0x340c48032ecc189b42efde7054c3e481, W 66 0x8bbdf5872ec8feffab645b56df706935,
  W 66 0x716193534755f8ec69e73c9e41a4979ed, W 68 0xd544ea82600067b7341a1df8b38c49d3b,
  W 70 0x260c2e9b0fa261e3f5dcaf317c75e62727,
  W 70 0x17ac976f88e387722d6103ad599775cc723,
  W 71 0x86769b9bfa250074de7d1a509ebb92d08cd,
  W 74 0x76a7a987d87eb2115f6263b122c1f1ad489,
  W 73 0xbc9c385d1c8701b97f2727e13fd8acb9efd5,
  W 74 0x324bf5112f70836cd052c408a2fc0637b1011,
  W 75 0xf2fdf34827f66dbf8ef59905ab32612a4f29f,
  W 76 0x487f21f26dc15dfe7dd566ba22d922ec865001,
  W 80 0x2d7c3eda6e1c6347bfdf9951761f709f18c045,
  W 79 0x482af778da667ea2f91aeaabb27e287b2ce6531,
  W 80 0x164b9b8b96dfea1736d7b582e63955b4ec313149,
  W 86 0x2d9d28e242836334071005e7ece158fbf8f4133,
  W 83 0xf0edb82704aaf18a797a3040f34f10398d787635,
  W 85 0x30dabde62490f8d90aae3bd6f9df4e308ff42024f,
  W 84 0x2efd73df7f5f5ad32ca837b4ab402f83d9bda4593d,
  W 85 0x116c9f98a5aa0430ccfe97a9b9b5d0ef4abbef157cf,
  W 86 0x547ef079ef6bfee319bc2e854abec3f95774489fa53,
  W 89 0x5d905770c1be2681f3e86112d0baa938de19de81569,
  W 90 0x1d3d60abc59857a50e3bad7f8ffe0f10a5e22832b0e7,
  W 91 0x93f8a89770f35b00e1b5c9577e86d3101f8322dc2453,
  W 93 0x16e8e31588b070bd89c3efacaefe3e969996b46b82123,
  W 92 0x20262be9d7b2cbb95cb71e37e876b9d40f89300194ef77,
  W 94 0x52c57981d760884a7347dbfb3a74a5f5c9cb0bf6b13419,
  W 95 0x1465652d7b12b803dcb941792e5bebf6a5259e670855c03,
  W 95 0xcab96e5bb5497d52452feffefdab49b370fa9daa31f2435,
  W 96 0x3fc179fa37d4a99c4898fc6b7f041fa06f3d44c33d7f3e15,
  W 98 0xa4a3c955782e8b87c3e0f7b76e7aa1d8433f8643322c52d9,
  W 108 0x18b444c3df25c236bb29cbd88dda70ecd02720eb214f21d,
  W 100 0xf6956a6365e0a2fda48863237e306444c84b0ebfc52f4d0ab,
  W 102 0x29d4628bbddccd4f08f6a9b9d2b6e86a12037cd90a3728ee27,
  W 102 0x225ff2e3a55f702df6745e4c3484234fdff588ecceb0a0f154d,
  W 105 0x1e1a0dca979650a87f6b540df373458a616073ef40e93f618d3,
  W 109 0x12bd3782d89dbcd91d7bf12bfbbbc67a849960dcb4448d016c1,
  W 109 0xcbcf84e42678faa5012165afa77adcd2bcde1a5e13f703fff77,
  W 106 0x41fc2260cd4ccb718c3eb7ea3fe388b8868fa65d2d3fe34933405,
  W 108 0xd08411dde2fe15ff5d131a8b2d626ef814d19174ea7933a1f7cad,
  W 112 0x8370b60f01b6507fd4ca8134f6e92cc7507665ee2d3a7d4d1d5d7,
  W 110 0x123e4d354088ae8e596d361804760f96c31ad3eed1472825b473d53,
  W 111 0x666d078f971158da0cf0a9f8478dd780386d5542da638b1e768e5ef]

def P := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]

theorem u : ∀ x < 101, x.Prime ↔ P.contains x = true := by decide +kernel

theorem all : ∀ i < 99, ∀ p ∈ L[i]?, p = 127 ∨ p = 1229 ∨ ∃ k < 200, 2 ^ (k + 1) * (p / 2 ^ (k + 1)) + 1 = p ∧
    p / 2 ^ (k + 1) % 2 = 1 ∧ 2 * p < 8 ^ (k + 1) ∧
    (p / 2 ^ (k + 1) < 2 ^ (k + 1) ∨ p / 2 ^ (k + 1) / 2 ^ (k + 1) % 2 = 1) ∧
    w p 60 (p / 2) = p - 1 ∧ p / 2 < 64 ^ 60 := by
  decide +kernel

abbrev V (i : ℕ) := ∀ p ∈ L[i]?, 10 ^ (i + 1) ≤ p ∧ p < 10 ^ (i + 2) ∧ p / 10 ^ (i + 1) % 10 = 1 ∧
    ∀ m < i + 3, 2 ≤ m → P.contains (p / 10 ^ (i + 2 - m) % 10) = P.contains m

theorem v : ∀ i < 70, V i := by decide +kernel

theorem x : ∀ i < 29, V (i + 70) := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a089763_R1.H1 := by
  intro n a b
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' a
  have : i < L.length := by change i < 99; omega
  have p := all i (by omega) _ (List.getElem?_eq_getElem this)
  have y : V i := by
    rcases lt_or_ge i 70 with h | h
    · exact v i h
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h
      exact x j (by omega)
  obtain ⟨g, h, l, m⟩ := y _ (List.getElem?_eq_getElem this)
  have D x : (digits 10 L[i]).getD x 0 = L[i] / 10 ^ x % 10 := getD_digits _ _ (by decide)
  refine ⟨L[i], ?_, ?_, (D _).trans l, fun x y z => ?_⟩
  rotate_left
  · exact le_antisymm ((digits_length_le_iff (by decide) _).2 h) ((lt_digits_length_iff (by decide) _).2 g)
  · rw [D, u _ (by omega), u _ (by omega), m x (by omega) y]
  clear D g h l m
  generalize L[i] = p at p ⊢
  rcases p with rfl | rfl | ⟨k, -, c, d, e, f, g, h⟩
  · norm_num
  · norm_num
  refine proth c d e f ?_
  have T := t p 60 _ h
  rw [g, Nat.cast_sub (by omega), ZMod.natCast_self] at T
  rw [show 2 ^ k * (p / 2 ^ (k + 1)) = p / 2 by
    have : 2 ^ (k + 1) * (p / 2 ^ (k + 1)) = 2 * (2 ^ k * (p / 2 ^ (k + 1))) := by ring
    omega, ← T]
  simp

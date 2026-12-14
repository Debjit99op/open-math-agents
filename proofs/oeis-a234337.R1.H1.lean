import OMAReductions.R_oeis_a234337_R1

/-- Read the witness for n = i + 4 from hex digit i, starting at the right. -/
private def k (b i : ℕ) : ℕ :=
  (match b with
   | 2 => 0x4323654321254321432123212321212121111
   | 3 => 0x45f7612321496321232381231121212121111
   | 4 => 0x8321256523252123252321232121212121111
   | _ => 0) / 16 ^ i % 16

private def ps : List ℕ :=
  [3, 5, 7, 11, 17, 19, 23, 29, 31, 47, 53, 67, 71, 79, 83, 89, 107, 127, 251, 263,
   271, 809, 971, 1039, 1087, 1279, 2267, 4099, 4111, 4159, 5119, 6563, 6569, 6803,
   8191, 19763, 65551, 131071, 14526053]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem cert {p : ℕ} (hp : p ∈ ps) : p.Prime := by
  simp only [ps, List.mem_cons, List.not_mem_nil, or_false] at hp
  repeat' (apply Or.elim hp <;> clear hp <;> intro hp)
  all_goals subst p; norm_num

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
theorem OMA.solution : OMA.R_oeis_a234337_R1.H1 := by
  intro b hb n hn hbound
  have H : ∀ i : Fin 37,
      let x := k b i.val
      0 < x ∧ x < i.val + 4 - 2 ∧ b ^ x + b ^ (Nat.totient (i.val + 4 - x) / 2) - 1 ∈ ps := by
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  let i : Fin 37 := ⟨n - 4, by omega⟩
  have hi : i.val + 4 = n := by dsimp [i]; omega
  have h := H i
  rw [hi] at h
  exact ⟨k b i.val, h.1, h.2.1, cert h.2.2⟩

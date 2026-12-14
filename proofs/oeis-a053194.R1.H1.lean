import OMAReductions.R_oeis_a053194_R1
import Mathlib

-- Step oeis-a053194.R1.H1: hypothesis H1 of reduction oeis-a053194.R1
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/967bb3416fd83637c00bd4428d1349660698263a/proofs/oeis-a053194.R1.H1.lean

namespace OMA.Step_oeis_a053194_R1_H1

/-- The multiples of a prime p below p*m are not coprime to p*m, so phi(p*m) + m <= p*m. -/
lemma totient_add_le {p m : ℕ} (hp : p.Prime) :
    Nat.totient (p * m) + m ≤ p * m := by
  rw [Nat.totient_eq_card_coprime]
  have hsub : (Finset.range (p*m)).filter (fun a => (p*m).Coprime a) ⊆
      Finset.range (p*m) \ (Finset.range m).image (fun i => p*i) := by
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_range] at ha
    simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_image, not_exists, not_and]
    refine ⟨ha.1, fun i _ hi => ?_⟩
    subst hi
    have h1 := Nat.Coprime.coprime_dvd_left (dvd_mul_right p m) ha.2
    have h2 := Nat.Coprime.coprime_dvd_right (dvd_mul_right p i) h1
    have h3 : p = 1 := by simpa [Nat.Coprime, Nat.gcd_self] using h2
    exact hp.one_lt.ne' h3
  have himg : ((Finset.range m).image (fun i => p*i)).card = m := by
    rw [Finset.card_image_of_injective _ (fun a b h => Nat.eq_of_mul_eq_mul_left hp.pos h)]
    simp
  have hsubset : (Finset.range m).image (fun i => p*i) ⊆ Finset.range (p*m) := by
    intro a ha
    simp only [Finset.mem_image, Finset.mem_range] at ha ⊢
    obtain ⟨i, hi, rfl⟩ := ha
    exact Nat.mul_lt_mul_of_pos_left hi hp.pos
  have hc := Finset.card_le_card hsub
  rw [Finset.card_sdiff_of_subset hsubset, himg, Finset.card_range] at hc
  have : m ≤ p*m := Nat.le_mul_of_pos_left m hp.pos
  omega

end OMA.Step_oeis_a053194_R1_H1

open OMA.S_oeis_a053194 OMA.Step_oeis_a053194_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a053194_R1.H1 := by
  intro k hk
  have hk1 : k ≠ 1 := by rintro rfl; simp [cototient] at hk
  have hk0 : k ≠ 0 := by rintro rfl; simp [cototient] at hk
  have hnp : ¬ k.Prime := by
    intro hp
    unfold cototient at hk
    rw [Nat.totient_prime hp] at hk
    have := hp.two_le
    omega
  have hp : k.minFac.Prime := Nat.minFac_prime hk1
  have hsq : k.minFac^2 ≤ k := Nat.minFac_sq_le_self (by omega) hnp
  obtain ⟨p, hpdef⟩ : ∃ p, p = k.minFac := ⟨_, rfl⟩
  rw [← hpdef] at hp hsq
  obtain ⟨m, hm⟩ : p ∣ k := hpdef ▸ Nat.minFac_dvd k
  have hb := totient_add_le (m := m) hp
  rw [← hm] at hb
  have hcot : m ≤ cototient k := by unfold cototient; omega
  have hpm : p ≤ m := by
    rw [Nat.pow_two, hm] at hsq
    exact Nat.le_of_mul_le_mul_left hsq hp.pos
  rw [Nat.pow_two]
  have h := Nat.mul_le_mul_left p hcot
  rw [← hm] at h
  refine ⟨Nat.le_trans h (Nat.mul_le_mul_right _ (Nat.le_trans hpm hcot)), fun e => ?_⟩
  have h := Nat.le_trans (Nat.le_of_eq e.symm) h
  have he : cototient k = p := by
    have := Nat.le_of_mul_le_mul_right h (by omega)
    omega
  rw [he]
  exact hp

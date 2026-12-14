import OMAReductions.R_oeis_a281369_R1
import Mathlib

-- Step oeis-a281369.R1.H1: hypothesis H1 of reduction oeis-a281369.R1 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open OMA.S_oeis_a281369


namespace OMA.AuxStep

open OMA.S_oeis_a281369

def P (l : List ℕ) (k : ℕ) : Bool :=
  decide (0 < k) && decide ((rad (l.getD 0 1) / Nat.gcd (rad (l.getD 0 1)) (rad (l.getD 1 1))) ∣ k)
    && !(l.contains k) && decide (Nat.Coprime (Nat.gcd (rad (l.getD 0 1)) (rad (l.getD 1 1))) k)

def nxtC (l : List ℕ) : ℕ := ((List.range 78).find? (P l)).getD 0

def chk (l : List ℕ) (v : ℕ) : Bool := P l v && (List.range v).all (fun j => !P l j)

def trmsC : ℕ → List ℕ
  | 0 => [2, 1]
  | k + 1 => nxtC (trmsC k) :: trmsC k

lemma next_eq (l : List ℕ) (v : ℕ) (h : chk l v = true) : next l = v := by
  simp only [chk, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.not_eq_true'] at h
  unfold next
  simp only
  suffices ∀ s : Set ℕ, (∀ k, P l k = true ↔ k ∈ s) → sInf s = v by
    apply this
    intro k
    simp [P, and_assoc] <;> rfl
  intro s e
  have a := (e v).mp h.1
  apply le_antisymm (Nat.sInf_le a)
  apply Nat.le_of_not_lt
  intro b
  have c := (e _).mpr (Nat.sInf_mem (show s.Nonempty from ⟨v,a⟩))
  rw [h.2 _ b] at c
  exact Bool.false_ne_true c

lemma chk_all : ∀ k < 49, chk (trmsC k) (nxtC (trmsC k)) = true := by decide +kernel

lemma terms_eq : ∀ k ≤ 49, terms k = trmsC k := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    simp only [terms, trmsC]
    rw [ih (by omega), next_eq _ _ (chk_all k (by omega))]

def tC (n : ℕ) : ℕ := (trmsC n).reverse.getD (n - 1) 0

lemma t_eq : ∀ n ≤ 49, t n = tC n := by
  intro n hn
  simp only [t, tC, terms_eq n hn]

lemma iter_eq : ∀ k x, (∀ j < k, tC^[j] x ≤ 49) → t^[k] x = tC^[k] x := by
  intro k
  induction k with
  | zero => intros; rfl
  | succ k ih =>
    intro x hb
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih x (fun j hj => hb j (by omega)),
      t_eq _ (hb k (by omega))]

lemma cyc : ∀ m < 25, 1 ≤ m → ∃ k, k < 24 ∧ 1 ≤ k ∧ tC^[k] m = m ∧ ∀ j < k, tC^[j] m ≤ 49 := by
  decide +kernel

end OMA.AuxStep

theorem OMA.solution : OMA.R_oeis_a281369_R1.H1 := by
  unfold OMA.R_oeis_a281369_R1.H1
  intro m h1 h2
  obtain ⟨k, _, hk1, hk, hb⟩ := OMA.AuxStep.cyc m h2 h1
  exact ⟨k, hk1, by rw [OMA.AuxStep.iter_eq k m hb]; exact hk⟩

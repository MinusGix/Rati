/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.SampleRule

/-!
# What finite samples can distinguish uniformly

The same law may be approached by several labels. Every finite
sample rule has a continuous response for each of those labels.
At the common limit the probabilities still have to sum to at most
one. The limit law need not occur in the experiment.
-/

noncomputable section
namespace Rati.Learning.Classification
open Function Set Filter Topology

variable {Θ E A : Type*} [Fintype E] {N m : ℕ}

variable (K : Channel Θ E ℝ) (f : Θ → A)

/-- The set of one-draw laws with the indicated correct answer. -/
def laws (a : A) : Set (E → ℝ) := {p | ∃ θ, f θ = a ∧ (K θ).prob = p}

theorem mem_laws (θ : Θ) : (K θ).prob ∈ laws K f (f θ) := ⟨θ,rfl,rfl⟩

/-- Every label in the finite list can approach the same law. -/
def MeetAt (s : Finset A) (p : E → ℝ) : Prop :=
  ∀ a ∈ s, p ∈ closure (laws K f a)

/-- There are finitely many labels, and at each limit law at most
`m` of them meet. -/
def FiniteOverlap (m : ℕ) : Prop :=
  (range f).Finite ∧ ∀ s p, MeetAt K f s p → s.card ≤ m

/-- A common lower bound on correctness over the entire model. -/
def UniformSuccess (C : Rule (Fin N → E) A) (b : ℝ) : Prop :=
  ∀ θ, b ≤ C.response (K θ).prob (f θ)

variable {K f} {b : ℝ} {C : Rule (Fin N → E) A}

theorem UniformSuccess.finite (h : UniformSuccess K f C b) (hb : 0 < b) :
    (range f).Finite := by
  apply (C.finite_responses hb).subset
  rintro _ ⟨θ,rfl⟩
  exact ⟨K θ,h θ⟩

theorem UniformSuccess.at_limit (h : UniformSuccess K f C b)
    {a : A} {p : E → ℝ} (hp : p ∈ closure (laws K f a)) :
    b ≤ C.response p a := by
  refine closure_minimal (t := {q | b ≤ C.response q a}) ?_
    (isClosed_le continuous_const (C.response_continuous a)) hp
  rintro _ ⟨θ,rfl,rfl⟩
  exact h θ

theorem Rule.total_at_limit (C : Rule (Fin N → E) A) (s : Finset A)
    {a : A} {p : E → ℝ} (hp : p ∈ closure (laws K f a)) :
    (∑ j ∈ s, C.response p j) ≤ 1 := by
  refine closure_minimal (t := {q | (∑ j ∈ s, C.response q j) ≤ 1}) ?_
    (isClosed_le (continuous_finsetSum _ fun j _ => C.response_continuous j) continuous_const) hp
  rintro _ ⟨θ,_,rfl⟩
  exact C.response_total (K θ) s

/-- A common limit forces the random guessing bound. -/
theorem UniformSuccess.card_mul_le (h : UniformSuccess K f C b)
    {s : Finset A} {p : E → ℝ} (hs : MeetAt K f s p) :
    s.card * b ≤ 1 := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨a,ha⟩
  · simp
  have hl := (Finset.sum_le_sum (s := s)
    (fun j hj => h.at_limit (hs j hj))).trans (C.total_at_limit s (hs a ha))
  rwa [Finset.sum_const,nsmul_eq_mul] at hl

theorem UniformSuccess.overlap (h : UniformSuccess K f C b)
    (hb : 1 / ((m : ℝ) + 1) < b) : FiniteOverlap K f m := by
  have hpos : 0 < b := lt_trans (by positivity) hb
  refine ⟨h.finite hpos, fun s p hs => ?_⟩
  by_contra! hm
  have le : (m : ℝ) + 1 ≤ s.card := by exact_mod_cast Nat.succ_le_of_lt hm
  exact not_lt.mpr ((mul_le_mul_of_nonneg_right le hpos.le).trans
    (h.card_mul_le hs)) ((div_lt_iff₀' (by positivity)).mp hb)

/-- Guess among a known list, independently of the data. -/
theorem uniform_guess (K : Channel Θ E ℝ) {s : Finset A} (h : ∀ θ, f θ ∈ s) (N : ℕ) :
    UniformSuccess K f (Rule.guess (fun _ : Fin N → E => s)) ((s.card : ℝ)⁻¹) := by
  intro θ
  rw [Rule.response_eq]
  simp [Rule.guess,h θ,ProbDist.expect_const]

end Rati.Learning.Classification

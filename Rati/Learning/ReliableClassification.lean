/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.LabelOverlap
import Rati.Learning.PointwiseLists

/-!
# Uniform error control at common limits

An abstaining rule pays only for wrong definite answers. If `m`
answers meet, its probability of giving any answer at that law
is at most `m δ / (m-1)`. Infinitely many answers reduce this to
`δ`. The bounds also hold for the supremum over finite deadlines.
-/

noncomputable section
namespace Rati.Learning.Classification
open Function Set Filter Topology

variable {Θ E A : Type*} [Fintype E] {N : ℕ} {δ : ℝ}

/-- All finite collections of wrong answers have total probability
at most `δ`. This includes infinite answer spaces. -/
def Reliable (K : Channel Θ E ℝ) (f : Θ → A) (C : Rule (Fin N → E) A) (δ : ℝ) : Prop :=
  ∀ θ (s : Finset A), f θ ∉ s → (∑ a ∈ s, C.response (K θ).prob a) ≤ δ

/-- Supremum of definite-answer probabilities over deadlines
and finite answer lists. For a stopping rule, `C n` counts answers
already given by time `n`. -/
def definite (C : Procedure E A) (p : ProbDist E ℝ) :=
  sSup {u : ℝ | ∃ (n : ℕ) (s : Finset A), u = ∑ a ∈ s, (C n).response p.prob a}

theorem definite_le {C : Procedure E A} {p : ProbDist E ℝ} {b : ℝ}
    (h : ∀ n (s : Finset A), (∑ a ∈ s, (C n).response p.prob a) ≤ b) :
    definite C p ≤ b := by
  refine csSup_le ⟨0,0,∅,by simp⟩ ?_
  rintro _ ⟨n,s,rfl⟩
  exact h n s

theorem le_definite (C : Procedure E A) (p : ProbDist E ℝ) (n : ℕ) (s : Finset A) :
    (∑ a ∈ s, (C n).response p.prob a) ≤ definite C p := by
  refine le_csSup ⟨1,?_⟩ ⟨n,s,rfl⟩
  rintro _ ⟨k,t,rfl⟩
  exact (C k).response_total p t

variable {K : Channel Θ E ℝ} {f : Θ → A} {C : Rule (Fin N → E) A}
  {p : ProbDist E ℝ} {D : Procedure E A}

theorem Rule.response_nonneg (C : Rule (Fin N → E) A) (p : ProbDist E ℝ) (a : A) :
    0 ≤ C.response p.prob a := by
  rw [Rule.response_eq,← (p.iid N).expect_const (0 : ℝ)]
  exact ProbDist.expect_mono _ fun w => C.nonneg w a

theorem Reliable.at_limit (h : Reliable K f C δ) {a : A} {v : E → ℝ}
    (ha : v ∈ closure (laws K f a)) {s : Finset A} (hn : a ∉ s) :
    (∑ j ∈ s, C.response v j) ≤ δ := by
  refine closure_minimal (t := {q | (∑ j ∈ s, C.response q j) ≤ δ}) ?_
    (isClosed_le (continuous_finsetSum _ fun j _ => C.response_continuous j) continuous_const) ha
  rintro _ ⟨θ,rfl,rfl⟩
  exact h θ s hn

theorem Reliable.mass (h : Reliable K f C δ) {u : Finset A}
    (hu : MeetAt K f u p.prob) (hm : 1 < u.card) (s : Finset A) :
    (∑ j ∈ s, C.response p.prob j) ≤ u.card * δ / ((u.card : ℝ) - 1) := by
  classical
  let t := s ∪ u
  have inc {v : Finset A} (hv : v ⊆ t) :
      (∑ j ∈ v, C.response p.prob j) ≤ ∑ j ∈ t, C.response p.prob j :=
    Finset.sum_le_sum_of_subset_of_nonneg hv fun i _ _ => C.response_nonneg p i
  apply (inc Finset.subset_union_left).trans
  have ht : u ⊆ t := Finset.subset_union_right
  have he (a : A) (ha : a ∈ u) :
      (∑ j ∈ t, C.response p.prob j) - C.response p.prob a ≤ δ := by
    rw [← Finset.sum_erase_eq_sub (ht ha)]
    exact h.at_limit (hu a ha) (Finset.notMem_erase _ _)
  have hl := Finset.sum_le_sum he
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.sum_const,nsmul_eq_mul,nsmul_eq_mul] at hl
  rw [le_div_iff₀ (sub_pos.mpr (by exact_mod_cast hm) : 0 < (u.card : ℝ) - 1)]
  linarith only [hl,inc ht]

theorem definite_limit (h : ∀ n, Reliable K f (D n) δ) {u : Finset A}
    (hu : MeetAt K f u p.prob) (hm : 1 < u.card) :
    definite D p ≤ u.card * δ / ((u.card : ℝ) - 1) :=
  definite_le fun n => (h n).mass hu hm

theorem definite_infinite (h : ∀ n, Reliable K f (D n) δ)
    (hu : {a | p.prob ∈ closure (laws K f a)}.Infinite) : definite D p ≤ δ := by
  apply definite_le
  intro n s
  obtain ⟨_,ha,hn⟩ := hu.exists_notMem_finset s
  exact (h n).at_limit ha hn

end Rati.Learning.Classification

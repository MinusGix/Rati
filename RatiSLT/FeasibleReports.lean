/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.OptimalActions

/-! # Arbitrary reports on a finite set of hypotheses

A report may be a real number, a set or any other mathematical
object. Only the set of hypotheses accepting it matters. There
are finitely many such sets, so a single decision problem suffices.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning MeasureTheory Set Filter BinaryEvidence
open scoped ENNReal Topology

variable {Θ : Type*} [Fintype Θ] {F : Θ → ProbePlan} {x : Θ → ℝ}
  {π : ProbDist Θ ℝ} {i j : Θ} {n : ℕ} {s : Stream}
open Channel
variable {A : Type*} {ok : Θ → A → Prop} {d : ∀ n, Row n → A}

theorem self_overlap (H : ProbePlan) (u : ℝ) (s : Stream) :
    s ∈ H.overlapSet u H u := by
  have he (p : ProbDist Bool ℝ) : Hellinger.gap p p = 0 := by
    have h := sum_sq_sqrt_sub_eq p p
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero] at h
    unfold Hellinger.gap
    linarith only [h]
  change Summable (H.hellinger u H u coord s)
  have h0 : H.hellinger u H u coord s = fun _ => 0 := funext fun _ => he _
  rw [h0]
  exact summable_zero

def survives (π : ProbDist Θ ℝ) (F : Θ → ProbePlan) (x : Θ → ℝ)
    (i : Θ) (s : Stream) : Set Θ :=
  {j | 0 < π j ∧ s ∈ (F i).overlapSet (x i) (F j) (x j)}

def feasible (π : ProbDist Θ ℝ) (F : Θ → ProbePlan) (x : Θ → ℝ)
    (ok : Θ → A → Prop) :=
  ∀ i, 0 < π i → ∀ᵐ s ∂(F i).actionLaw (x i), ∃ a, ∀ j ∈ survives π F x i s, ok j a

def achieves (π : ProbDist Θ ℝ) (F : Θ → ProbePlan) (x : Θ → ℝ)
    (ok : Θ → A → Prop) (d : ∀ n, Row n → A) :=
  ∀ i, 0 < π i → ∀ᵐ s ∂(F i).actionLaw (x i),
    ∀ᶠ n in atTop, ok i (d n (history coord n s))

theorem achieves.feasible (hd : achieves π F x ok d) : feasible π F x ok := by
  intro i hi
  have ht (j : Θ) : ∀ᵐ s ∂(F i).actionLaw (x i), 0 < π j →
      s ∈ (F i).overlapSet (x i) (F j) (x j) →
        ∀ᶠ n in atTop, ok j (d n (history coord n s)) := by
    by_cases hj : 0 < π j
    · filter_upwards [transfer_overlap (hd j hj) (F i) (x i)] with s hs _
      exact hs
    exact ae_of_all _ fun _ h => (hj h).elim
  filter_upwards [ae_all_iff.mpr ht] with s hs
  have he : ∀ᶠ n in atTop, ∀ j, 0 < π j →
      s ∈ (F i).overlapSet (x i) (F j) (x j) →
        ok j (d n (history coord n s)) := by
    refine eventually_all.mpr fun j => ?_
    by_cases hj : 0 < π j ∧ s ∈ (F i).overlapSet (x i) (F j) (x j)
    · exact (hs j hj.1 hj.2).mono fun _ hn _ _ => hn
    exact Eventually.of_forall fun _ h₁ h₂ => (hj ⟨h₁, h₂⟩).elim
  obtain ⟨n, hn⟩ := he.exists
  exact ⟨_, fun j hj => hn j hj.1 hj.2⟩

theorem feasible.achieves (h : feasible π F x ok) : ∃ d, achieves π F x ok d := by
  classical
  have he (i : Θ) (hi : 0 < π i) : ∃ a, ok i a := by
    obtain ⟨s, a, ha⟩ := (h i hi).exists
    exact ⟨a, ha i ⟨hi, self_overlap _ _ _⟩⟩
  obtain ⟨i, hi⟩ := π.exists_pos
  obtain ⟨a₀, _⟩ := he i hi
  have hs (S : Set Θ) : ∃ a, (∃ b, ∀ j ∈ S, ok j b) → ∀ j ∈ S, ok j a := by
    by_cases hS : ∃ b, ∀ j ∈ S, ok j b
    · exact ⟨hS.choose, fun _ => hS.choose_spec⟩
    exact ⟨a₀, fun hb => (hS hb).elim⟩
  choose r hr using hs
  let u : Θ → Set Θ → ℝ := fun j S => if ok j (r S) then 1 else 0
  have hu {j : Θ} {S : Set Θ} (hj : ok j (r S)) : stateOptimal u j S := by
    intro T
    simp only [u, ite_eq_left hj]
    split <;> norm_num
  have hc : compatible π F x u := by
    intro j hj
    filter_upwards [h j hj] with t ht
    exact ⟨survives π F x j t, fun l hl ho => hu (hr _ ht l ⟨hl, ho⟩)⟩
  refine ⟨fun n a => r (bayesAction ((recordChannel F x n).reversal π a).prob u),
    fun j hj => ?_⟩
  have hj' : ok j (r {j}) := hr _ (by simpa using he j hj) j (mem_singleton j)
  filter_upwards [hc.ae_eventual hj] with t ht
  filter_upwards [ht] with n hn
  have hh := hn _ (bayesAction_optimal _ _) j hj (self_overlap _ _ _) {j}
  simp only [u, ite_eq_left hj'] at hh
  split at hh
  · assumption
  norm_num at hh

theorem feasible_iff : feasible π F x ok ↔ ∃ d, achieves π F x ok d :=
  ⟨feasible.achieves, fun ⟨_, hd⟩ => hd.feasible⟩

end Rati.SLT.DiscountProbe.ProbePlan

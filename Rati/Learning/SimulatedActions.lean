/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.ActionReadout
import Rati.Learning.AffineActions

/-!
# Recovering essential payoff differences from a good decision rule

The input can be mixed with a known background by postprocessing.
Apply a good decision rule to these simulated experiments. At every
pair of truths that give different payoff differences there is some
background and proportion with no optimal action in common. The
decoder uses the distributions of the simulated actions. It needs
just one observation from the original experiment.
-/

noncomputable section
namespace Rati.Learning.Experiments
open Filter Set
open scoped Topology

variable {Θ B I D : Type*} [TopologicalSpace Θ] [Fintype B] [Nonempty B]
    {A : ℕ → Type*} [∀ i, Fintype (A i)] {P : Sequence Θ A} {M : Mixtures Θ}
    {Y : ℕ → Type*} [∀ i, Fintype (Y i)] {Q : Sequence Θ Y}
    {u : I → Θ → B → ℝ} {F : Θ → D}

/-- The channel knows the mixture, the horizon and the observation,
but has no access to the unknown parameter. -/
def SimulatesMix (P : Sequence Θ A) (Q : Sequence Θ Y) (M : Mixtures Θ) :=
  ∀ (z : Θ) (t : Set.Icc (0 : ℝ) 1) (i : ℕ), ∃ K : A i → ProbDist (Y i) ℝ,
    ∀ x, (P i x).bind K = Q i (M.mix z x t.val)

theorem SimulatesMix.bind (h : SimulatesMix P Q M)
    {Z : ℕ → Type*} [∀ i, Fintype (Z i)] (G : ∀ i, Y i → ProbDist (Z i) ℝ) :
    SimulatesMix P (fun i x => (Q i x).bind (G i)) M := by
  intro z t i
  obtain ⟨K, hk⟩ := h z t i
  refine ⟨fun w => (K w).bind (G i), fun x => ?_⟩
  rw [← ProbDist.bind_assoc, hk]

/-- The choice of task may be made after the data have been collected. -/
def FromGaps (u : I → Θ → B → ℝ) (F : Θ → D) :=
  ∀ x y, (∀ i a, Essential (u i) a → ∀ b, Essential (u i) b →
    u i x a - u i x b = u i y a - u i y b) → F x = F y

abbrev MixTest (I Θ : Type*) := I × Θ × Set.Icc (0 : ℝ) 1

def mixedRegret (M : Mixtures Θ) (u : I → Θ → B → ℝ) (j : MixTest I Θ) (x : Θ) :=
  actionRegret (u j.1) (M.mix j.2.1 x j.2.2.val)

theorem FromGaps.separates (h : FromGaps u F)
    (hu : ∀ i a, Continuous (fun x => u i x a))
    (ha : ∀ i a, M.Affine (fun x => u i x a)) :
    ActionSeparates (mixedRegret M u) F := by
  intro x y hn
  by_contra! he
  apply hn
  apply h
  intro i
  apply (compatibleUnderMix_iff (hu i) (ha i)).mp
  intro z t ht
  obtain ⟨a, hh⟩ := he (i, z, ⟨t, ht⟩)
  change actionRegret (u i) (M.mix z x t) a + actionRegret (u i) (M.mix z y t) a ≤ 0 at hh
  have hx := actionRegret_nonneg (u i) (M.mix z x t) a
  have hy := actionRegret_nonneg (u i) (M.mix z y t) a
  exact ⟨a, actionRegret_zero.mp (by linarith), actionRegret_zero.mp (by linarith)⟩

theorem continuous_mixedRegret (M : Mixtures Θ) (hu : ∀ i a, Continuous (fun x => u i x a))
    (j : MixTest I Θ) (a : B) : Continuous (fun x => mixedRegret M u j x a) :=
  (continuous_actionRegret (hu j.1) a).comp
    (M.continuous.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const)))

theorem SimulatesMix.actions (h : SimulatesMix P Q M) (u : I → Θ → B → ℝ)
    (R : I → Rule Y B) :
    ∃ d : MixTest I Θ → ∀ i, A i → ProbDist B ℝ, ∀ j i x,
      taskLoss P (mixedRegret M u) d j i x =
        actionLoss Q (actionRegret (u j.1)) (R j.1) i (M.mix j.2.1 x j.2.2.val) := by
  classical
  choose K hk using h
  refine ⟨fun j i w => (K j.2.1 j.2.2 i w).map (R j.1 i), fun j i x => ?_⟩
  rw [actionLoss, ← hk, ProbDist.expect_bind, taskLoss]
  exact ProbDist.expect_congr _ fun w => ProbDist.expect_map _ _ _

variable [CompactSpace Θ] [Nonempty Θ] [MetricSpace D]

theorem SimulatesMix.read (h : SimulatesMix P Q M)
    (hu : ∀ i a, Continuous (fun x => u i x a)) (ha : ∀ i a, M.Affine (fun x => u i x a))
    (hr : ∀ i, ∃ R, Acts Q (actionRegret (u i)) R)
    (hf : Continuous F) (hg : FromGaps u F) :
    ∃ R, Consistent P F R := by
  choose R hR using hr
  obtain ⟨d, hd⟩ := h.actions u R
  apply (hg.separates hu ha).consistent (d := d) (continuous_mixedRegret M hu)
    (fun _ _ _ => actionRegret_nonneg _ _ _) hf
  intro j x
  simp_rw [hd]
  exact hR _ _

theorem SimulatesMix.estimate (h : SimulatesMix P Q M)
    (hu : ∀ i a, Continuous (fun x => u i x a)) (ha : ∀ i a, M.Affine (fun x => u i x a))
    (hr : ∀ i, ∃ R, ActsUniformly Q (actionRegret (u i)) R)
    (hf : Continuous F) (hg : FromGaps u F) :
    Estimable P F := by
  choose R hR using hr
  obtain ⟨d, hd⟩ := h.actions u R
  apply (hg.separates hu ha).estimable (d := d) (continuous_mixedRegret M hu)
    (fun _ _ _ => actionRegret_nonneg _ _ _) hf
  intro j ε hε
  filter_upwards [hR j.1 ε hε] with i hi
  intro x
  rw [hd]
  exact hi _

end Rati.Learning.Experiments

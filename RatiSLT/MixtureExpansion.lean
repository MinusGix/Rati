/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.MixtureCoupling
import RatiSLT.RepeatedScore
import RatiSLT.PanelLogRatio

/-! # A quadratic score for every positive mixture panel

The error budget involves the excess fifth moment of
each individual likelihood ratio. It can remain small
even when the full likelihood ratio has large moments.
-/

noncomputable section
namespace Rati.SLT.Switch
open Real Set Rati.Learning

variable {A : Type*} [Fintype A] {p q : ProbDist A ℝ} {s v : unitInterval}

theorem mixture_expansion (hp : ∀ a, 0 < p a) (hq : ∀ a, 0 < q a) :
    QuadraticScore (mixtureLaw p q) (mixtureScore p q) (p.referenceDistance p q)
      (256 * scoreBudget p q) := by
  have hm := scoreBudget_nonneg hp q
  refine ⟨mixtureLaw_positive hp hq, by positivity, ?_, ?_, ?_, ?_, ?_,
    fun v _ hs => mixture_log_fourth hp q v hs, ?_⟩
  · rw [mixtureLaw_zero, mixtureScore_mean hp]
  · rw [mixtureLaw_zero, mixtureScore_second hp]
  · have h := mixture_fourth hp q 0
    exact ((mixtureLaw p q 0).fourthCumulant_le _).trans
      (by linarith only [h, hm])
  · intro v s hs
    have hs' := s.property.1
    have hv := v.property.1
    refine (mixture_log_bias hp q v hs).trans ?_
    gcongr
    norm_num
  · intro v s hs
    refine ((mixtureLaw p q v).centralSecond_le _).trans
      ((mixture_log_square hp q v hs).trans ?_)
    gcongr
    norm_num
  intro v
  rw [mixtureLaw_zero]
  exact ⟨ProbDist.Coupling.refresh p q _ v.property.1 v.property.2,
    fun _ hs => coupled_error hp q v hs⟩

open Experiments Panels
variable {I W : Type*} [Fintype I] {Y : I → Type*} [∀ i, Fintype (Y i)]
    {Q : ∀ i, W → ProbDist (Y i) ℝ} {x y : W}

def panelScoreBudget (N : I → ℕ) (Q : ∀ i, W → ProbDist (Y i) ℝ) (x y : W) :=
  ∑ i, (N i : ℝ) * (256 * scoreBudget (Q i x) (Q i y))

def nullScore (N : I → ℕ) (Q : ∀ i, W → ProbDist (Y i) ℝ) (x y : W) :=
  total N (fun a => mixtureScore (Q a.1 x) (Q a.1 y) a.2)

variable [DecidableEq I] [TopologicalSpace W] {M : Mixtures W}

theorem panel_expansion (N : I → ℕ) (h : AffineLaws M Q) (hx : ∀ i a, 0 < Q i x a)
    (hy : ∀ i a, 0 < Q i y a) {P : unitInterval → ProbDist (Data N Y) ℝ}
    (he : ∀ v : unitInterval, P v = joint N Q (M.mix x y v.val)) :
    QuadraticScore P (nullScore N Q x y) (panelInfo N Q x y) (panelScoreBudget N Q x y) := by
  refine (QuadraticScore.panel (P := fun i => mixtureLaw (Q i x) (Q i y))
    (Z := fun i => mixtureScore (Q i x) (Q i y))
    (J := fun i => (Q i x).referenceDistance (Q i x) (Q i y))
    (H := fun i => 256 * scoreBudget (Q i x) (Q i y))
    (fun i => mixture_expansion (hx i) (hy i)) N).congr ?_
  intro v
  rw [he, joint, joint]
  refine congrArg ProbDist.pi (funext fun i => congrArg (fun q => ProbDist.iid q (N i)) ?_)
  ext a
  exact h i a x y v.val v.property

end Rati.SLT.Switch

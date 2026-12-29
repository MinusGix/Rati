/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.FollowupProbe
import Rati.Learning.AdaptiveQuestion

/-! # What the follow-up reveals about the state

When the common continuation grows under fair actions, all the
remaining uncertainty is the posterior on the prefix conditioned
on the true answer. Within one answer class the prefix likelihood
ratios stay unchanged for every additional observation.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning MeasureTheory Set Filter BinaryEvidence
open scoped ENNReal Topology

variable {Θ : Type*} [Fintype Θ] {F : Θ → ProbePlan} {x : Θ → ℝ}
  {π : ProbDist Θ ℝ} {i j : Θ} {n : ℕ} {s : Stream}
open Channel
variable {J : ProbePlan} {A : Type*} [Fintype A] [DecidableEq A]
    {k : ℕ} {d : Row k → Θ → ℝ} {f : Row k → Θ → A}

def followupFamily (F : Θ → ProbePlan) (J : ProbePlan) (d : Row k → Θ → ℝ)
    (i : Θ) := (F i).followup J (fun a => d a i)

def followupRecords (F : Θ → ProbePlan) (J : ProbePlan) (d : Row k → Θ → ℝ) :=
  recordChannel (followupFamily F J d) (fun _ => 1)

def answered (F : Θ → ProbePlan) (f : Row k → Θ → A) :=
  (recordChannel F (fun _ => 1) k).question f

/-- The real signal may encode the answer in a way that depends
on the entire observed prefix. Only equality of codes matters. -/
def Encodes (d : Row k → Θ → ℝ) (f : Row k → Θ → A) :=
  ∀ a i j, f a i = f a j ↔ d a i = d a j

omit [Fintype Θ] [Fintype A] [DecidableEq A] in
theorem followup_survivors (F : Θ → ProbePlan) (hb : J.Bounded) (hg : J.FairGrowth)
    (hd : Encodes d f) (i : Θ) :
    let G := followupFamily F J d
    ∀ᵐ s ∂(G i).actionLaw 1, ∀ j,
      s ∈ (G i).overlapSet 1 (G j) 1 ↔
        f (history coord k s) i = f (history coord k s) j := by
  intro G
  filter_upwards [followup_grows (F i) hg (fun a => d a i)] with s hs j
  dsimp only [G, followupFamily]
  rw [hd, followup_overlap, stationary_overlap_iff hb,
    or_iff_left (not_not.mpr hs)]

omit [Fintype Θ] [Fintype A] in
theorem followup_density (F : Θ → ProbePlan) (hb : J.Bounded) (hg : J.FairGrowth)
    (hd : Encodes d f) (i j : Θ) :
    let G := followupFamily F J d
    ∀ᵐ s ∂(G i).actionLaw 1, ((G i).densityLimit 1 (G j) 1 s).toReal =
      if f (history coord k s) i = f (history coord k s) j then
        (F i).likelihoodRatio 1 (F j) 1 coord s k else 0 := by
  intro G
  filter_upwards [followup_survivors F hb hg hd i,
    ((G i).follows_actionLaw 1).ae_hellinger_limit (G j) 1] with s hs hc
  split
  · next h =>
    have ht : Tendsto ((G i).likelihoodRatio 1 (G j) 1 coord s) atTop
        (𝓝 ((F i).likelihoodRatio 1 (F j) 1 coord s k)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop k] with n hn
      exact (followup_ratio (F i) (F j) J (s := s) (d := fun a => d a i)
        (e := fun a => d a j) ((hd _ _ _).mp h) hn).symm
    rw [densityLimit_eq ht, ENNReal.toReal_ofReal (likelihoodRatio_pos _ _ _ _ _ _ _).le]
  next h =>
    obtain ⟨c, hc, ht, he⟩ := hc
    have hz : c = 0 := (not_lt.mp (fun h' => h ((hs j).mp (he.mp h')))).antisymm hc
    rw [densityLimit_eq ht, ENNReal.toReal_ofReal hc, hz]

theorem followup_posterior (F : Θ → ProbePlan) (hb : J.Bounded) (hg : J.FairGrowth)
    (hd : Encodes d f) (hi : 0 < π i) :
    let G := followupFamily F J d
    ∀ᵐ s ∂(G i).actionLaw 1,
      limitPosterior π G (fun _ => 1) i hi s =
        (answered F f).reversal π (history coord k s, f (history coord k s) i) := by
  intro G
  filter_upwards [ae_all_iff.mpr (followup_density F hb hg hd i)] with s hs
  let a := history coord k s
  let K := recordChannel F (fun _ => 1) k
  have hx : 0 < K i a := (F i).law_pos 1 a
  have hw (j : Θ) : limitWeight π G (fun _ => 1) i s j =
      (π j * if f a i = f a j then K j a else 0) / K i a := by
    rw [limitWeight, hs]
    by_cases h : f a i = f a j
    · rw [ite_eq_left h, ite_eq_left h, mul_div_assoc]
      rfl
    rw [ite_eq_right h, ite_eq_right h, mul_zero, zero_div]
  ext j
  change _ = (K.question f).reversal π (a, f a i) j
  rw [question_reversal f hi hx]
  simp only [limitPosterior, ProbDist.ofNonnegWeights_apply, hw, ← Finset.sum_div]
  rw [div_div_div_cancel_right₀ hx.ne']

end Rati.SLT.DiscountProbe.ProbePlan

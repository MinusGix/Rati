/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.FollowupDecision

/-! # Learning decisions from one random question

An exact label must factor through every question the prefix can
select. For an optimal action it suffices instead that each answer
class contain states with a common optimum. All finite prefixes
have positive probability under all the candidate hypotheses.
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
variable {B : Type*} {w : Θ → B → ℝ}

theorem ae_prefix_iff (H : ProbePlan) (u : ℝ) (p : Row k → Prop) :
    (∀ᵐ s ∂H.actionLaw u, p (history coord k s)) ↔ ∀ a, p a := by
  refine ⟨fun h a => ?_, fun h => ae_of_all _ fun _ => h _⟩
  by_contra ha
  have hn : H.actionLaw u {s | history coord k s = a} = 0 := by
    apply measure_mono_null _ (ae_iff.mp h)
    intro s hs
    change ¬p (history coord k s)
    rwa [show history coord k s = a from hs]
  have he := (H.follows_actionLaw u).chance (fun b : Row k => b = a)
  simp only [measureReal_def, hn, ENNReal.toReal_zero] at he
  have hz : 0 = H.law u k a := by
    simpa [ProbDist.chance, ProbDist.expect, mul_ite] using he
  exact (H.law_pos u a).ne hz

omit [Fintype Θ] [Fintype A] [DecidableEq A] in
theorem followup_singular_iff (F : Θ → ProbePlan) (hb : J.Bounded) (hg : J.FairGrowth)
    (hd : Encodes d f) (i j : Θ) :
    let G := followupFamily F J d
    (G i).actionLaw 1 ⟂ₘ (G j).actionLaw 1 ↔ ∀ a, f a i ≠ f a j := by
  intro G
  rw [actionLaw_singular_iff, ← ae_prefix_iff (G i) 1 (fun a => f a i ≠ f a j)]
  apply eventually_congr
  filter_upwards [followup_survivors F hb hg hd i] with s hs
  exact not_congr (hs j)

omit [Fintype A] [DecidableEq A] in
theorem followup_recovery_iff [Nonempty Θ] [Fintype B] [Nonempty B] [DecidableEq B]
    (F : Θ → ProbePlan) (hb : J.Bounded) (hg : J.FairGrowth)
    (hd : Encodes d f) (g : Θ → B) :
    Tendsto (fun n => (followupRecords F J d n).deficiency (Channel.ofDet g))
      atTop (𝓝 0) ↔ ∀ a i j, f a i = f a j → g i = g j := by
  rw [followupRecords, record_recovery_iff]
  constructor
  · intro h a i j he
    by_contra hn
    exact (followup_singular_iff F hb hg hd i j).mp (h i j hn) a he
  intro h i j hn
  exact (followup_singular_iff F hb hg hd i j).mpr fun a he => hn (h a i j he)

omit [Fintype A] [DecidableEq A] in
theorem followup_compatible_iff (F : Θ → ProbePlan) (hb : J.Bounded) (hg : J.FairGrowth)
    (hd : Encodes d f) :
    compatible π (followupFamily F J d) (fun _ => 1) w ↔
      ∀ i, 0 < π i → ∀ a, ∃ b, ∀ j, 0 < π j → f a i = f a j → stateOptimal w j b := by
  refine forall_congr' fun i => forall_congr' fun hi => ?_
  rw [← ae_prefix_iff (followupFamily F J d i) 1 (fun a =>
    ∃ b, ∀ j, 0 < π j → f a i = f a j → stateOptimal w j b)]
  apply eventually_congr
  filter_upwards [followup_survivors F hb hg hd i] with s hs
  simp only [sharedOptimum, hs]

theorem followup_noGrowth (F : Θ → ProbePlan) (hb : J.Bounded)
    (hg : ∀ s, ¬J.Growing coord s) (d : Row k → Θ → ℝ) :
    compatible π (followupFamily F J d) (fun _ => 1) w ↔ commonAction π w := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := π.exists_pos
    obtain ⟨s, b, hs⟩ := (h i hi).exists
    refine ⟨b, fun j hj => hs j hj ?_⟩
    simp only [followupFamily, followup_overlap, stationary_overlap_iff hb, hg,
      not_false_eq_true, or_true]
  rintro ⟨b, ha⟩ i _
  exact ae_of_all _ fun _ => ⟨b, fun j hj _ => ha j hj⟩

end Rati.SLT.DiscountProbe.ProbePlan

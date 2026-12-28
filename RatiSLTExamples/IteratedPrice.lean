/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.IteratedCost
import RatiSLTExamples.BoundaryPrice

/-! # Price corrections at all iterated logarithm scales

At the first correction the critical coefficients are three for
direct costs and three halves for latent costs. The two learners
keep switching at equality. All these statements refer to the
same random record.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning SingularLearningTheory MeasureTheory Set Filter BinaryEvidence
open scoped ENNReal Topology

variable {Ω : Type*} {X : ℕ → Ω → Bool} {H : ProbePlan} {l r s u v : ℝ}
  {n i j : ℕ} {ω : Ω}
variable {c z t b : ℝ}
open LogEpoch
variable {d x : ℝ} {Z : ℕ → ℝ}
open NormalBand Local Real
variable {B : ℝ → ℝ}
variable {k : ℕ} {p : ℝ}

def affinePrice (t y : ℝ) :=
  latentPrice t (log (leading t) + (y - leading t) / leading t)

def deployPair (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω) (B : ℝ → ℝ) (n : ℕ) :=
  let t := H.timePath X n ω
  H.directPath X n ω < B t / t ∧ H.latentPath X n ω < affinePrice t (B t)

def safePair (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω) (B : ℝ → ℝ) (n : ℕ) :=
  let t := H.timePath X n ω
  B t / t < H.directPath X n ω ∧ affinePrice t (B t) < H.latentPath X n ω

private theorem deploy_pair (ht : 0 < leading (H.timePath X n ω))
    (hd : H.directLevel X ω n < B (H.timePath X n ω))
    (hl : tangent (leading (H.timePath X n ω)) (H.latentLevel X ω n) < B (H.timePath X n ω)) :
    H.deployPair X ω B n := by
  constructor
  · rwa [lt_div_iff₀ (zero_lt_two.trans_le (H.time_ge X n ω)), mul_comm]
  refine (latent_lt (Local.log_pos (H.designs X ω n))).mpr ?_
  change H.latentLevel X ω n < _
  rw [← sub_lt_iff_lt_add', lt_div_iff₀ ht, mul_comm]
  exact lt_sub_iff_add_lt'.mpr hl

private theorem safe_pair (ht : 0 < leading (H.timePath X n ω))
    (hd : B (H.timePath X n ω) < H.directLevel X ω n)
    (hl : B (H.timePath X n ω) < tangent (leading (H.timePath X n ω)) (H.latentLevel X ω n)) :
    H.safePair X ω B n := by
  constructor
  · rwa [div_lt_iff₀ (zero_lt_two.trans_le (H.time_ge X n ω)), mul_comm]
  refine (lt_latent (Local.log_pos (H.designs X ω n))).mpr ?_
  change _ < H.latentLevel X ω n
  rw [← lt_sub_iff_add_lt', div_lt_iff₀ ht, mul_comm]
  exact sub_lt_iff_lt_add'.mpr hl

namespace Refined

variable (h : H.Refined X ω)
include h

theorem deploy_recurrent (k : ℕ) (hp : 0 ≤ p) (c : ℝ) :
    ∃ᶠ n in atTop, H.deployPair X ω (fun t => iterated k p t + c) n := by
  have ht := (leading_boundary.grow.comp h.lil.grow).eventually (eventually_gt_atTop 0)
  refine (((h.law k hp).low c).and_eventually ht).mono fun n hn => ?_
  exact deploy_pair hn.2 hn.1.1 ((tangent_le hn.2 _).trans_lt hn.1.2)

theorem eventual_deploy (k : ℕ) (hp : 1 < p) (c : ℝ) :
    ∀ᶠ n in atTop, H.deployPair X ω (fun t => iterated k p t + c) n := by
  filter_upwards [h.direct.upper k p hp c, h.linear.upper k p hp c,
    (leading_boundary.grow.comp h.lil.grow).eventually
      (eventually_gt_atTop 0)] with n hd hl ht
  exact deploy_pair ht hd hl

theorem safety_recurrent (k : ℕ) (hp : p ≤ 1) (c : ℝ) :
    ∃ᶠ n in atTop, H.safePair X ω (fun t => iterated k p t + c) n := by
  have hi := (h.law k zero_le_one).high
    ((iterated_iff k zero_le_one).not.mpr (lt_irrefl _)) (|c| + 1)
  have ht := h.lil.grow.eventually ((leading_le k).and
    ((layer_top k).eventually (eventually_ge_atTop 0)))
  have he := h.latent.tangent_close zero_lt_one
  have hh := (leading_boundary.grow.comp h.lil.grow).eventually (eventually_gt_atTop 0)
  refine (hi.and_eventually (ht.and (he.and hh))).mono fun n hn => ?_
  obtain ⟨⟨hd, hl⟩, ⟨hb, hk⟩, hs, ht'⟩ := hn
  have h₁ := iterated_le k hp hk
  have h₂ := hs (hb.trans (le_trans (le_add_of_nonneg_right (by positivity)) hl.le))
  refine safe_pair ht' ?_ ?_
  · linarith only [hd, h₁, le_abs_self c]
  unfold linearReport at h₂
  linarith only [hl, h₂, h₁, le_abs_self c]

end Refined

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Every finite depth and every real coefficient in one event. -/
theorem iterated_prices (hiid : IsIIDSample (choice 0).toPMF.toMeasure X P) (hd : H.Bounded) :
    ∀ᵐ ω ∂P, H.Growing X ω → ∀ k : ℕ, ∀ p ≥ (0 : ℝ), ∀ c : ℝ,
      let B := fun t => iterated k p t + c
      (∃ᶠ n in atTop, H.deployPair X ω B n) ∧
      ((∀ᶠ n in atTop, H.deployPair X ω B n) ↔ 1 < p) ∧
      ((∃ᶠ n in atTop, H.safePair X ω B n) ↔ p ≤ 1) := by
  filter_upwards [(follows_fair hiid H).ae_refined hd] with ω hh ht k p hp c
  have h := hh ht
  refine ⟨h.deploy_recurrent k hp c, ⟨fun he => ?_, fun h₁ => h.eventual_deploy k h₁ c⟩,
    ⟨fun he => ?_, fun h₁ => h.safety_recurrent k h₁ c⟩⟩
  · by_contra! hu
    obtain ⟨_, h₁, h₂⟩ := ((h.safety_recurrent k hu c).and_eventually he).exists
    exact h₁.1.not_ge h₂.1.le
  by_contra! hu
  obtain ⟨_, h₁, h₂⟩ := (he.and_eventually (h.eventual_deploy k hu c)).exists
  exact h₁.1.not_ge h₂.1.le

/-- An explicit pair of prices with no free parameters. -/
theorem second_endpoints (hiid : IsIIDSample (choice 0).toPMF.toMeasure X P) (hd : H.Bounded) :
    ∀ᵐ ω ∂P, H.Growing X ω →
      ∃ᶠ n in atTop,
        let t := H.timePath X n ω
        let w := log (log t)
        (2 * w + 3 * log w) / t < H.directPath X n ω ∧
        latentPrice t (log (2 * w) + (3 / 2) * log w / w) < H.latentPath X n ω := by
  filter_upwards [(follows_fair hiid H).ae_refined hd] with ω hh ht
  refine ((hh ht).safety_recurrent 0 (le_refl 1) 0).mono fun n hn => ?_
  have he (t : ℝ) : affinePrice t (iterated 0 1 t + 0) =
      latentPrice t (log (2 * LogEpoch.scale t) +
        (3 / 2) * log (LogEpoch.scale t) / LogEpoch.scale t) := by
    rw [affinePrice, iterated_zero, leading, LogEpoch.scale]
    congr 1
    rw [div_eq_mul_inv, mul_inv_rev]
    ring
  change _ ∧ affinePrice _ _ < _ at hn
  obtain ⟨h₁, h₂⟩ := hn
  rw [he] at h₂
  simp only [iterated_zero, show (1 : ℝ) + 2 * 1 = 3 by norm_num, add_zero] at h₁
  exact ⟨h₁, h₂⟩

end Rati.SLT.DiscountProbe.ProbePlan

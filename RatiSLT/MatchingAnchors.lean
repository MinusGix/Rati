/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Math.MomentCorrection
import RatiSLT.PopulationAnchors
import RatiSLT.ResponseMoments

/-! # Exact agreement for observations of bounded length

A correction of the anchor weights makes the first k rescaled
response moments agree. Each correction goes to zero if the
unperturbed signal moments agree below order k.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily
open scoped ENNReal Topology
open Real

variable {m k j : ℕ} {d : ℝ} {μ ν : Population}
variable {S : Schedule} {a : Fin k → Signal}

private theorem correction (hs : Vanishing S) (ha : Function.Injective a)
    (h : MatchBelow k μ ν) :
    ∃ c : ℕ → Fin k → ℝ, (∀ j, Tendsto (fun i => c i j) atTop (𝓝 0)) ∧
      ∀ᶠ i in atTop, ∀ l : Fin k, ∑ j, response (S.d i) (a j) ^ l.val * c i j =
        scaledMoment (S.d i) l.val μ - scaledMoment (S.d i) l.val ν := by
  refine Math.moment_correction (Subtype.val_injective.comp ha)
    (fun j => hs.response_limit (a j)) ?_
  intro l
  have ht := (hs.scaled_limit l.val μ).sub (hs.scaled_limit l.val ν)
  rwa [h l.val l.isLt, sub_self] at ht

private theorem anchor_eq (hk : 0 < k) {s t c : Fin k → ℝ}
    (ht : ∀ j, exp (t j) = exp (s j) + c j)
    (hc : ∀ l : Fin k, ∑ j, response d (a j) ^ l.val * c j =
      scaledMoment d l.val μ - scaledMoment d l.val ν) :
    ∀ l < k, scaledMoment d l (anchored a μ s) = scaledMoment d l (anchored a ν t) := by
  have hz : ∑ j, c j = 0 := by
    simpa only [pow_zero, one_mul, scaled_zero, sub_self] using hc ⟨0, hk⟩
  have hm : anchorMass t = anchorMass s := by
    simp only [anchorMass, ht, Finset.sum_add_distrib, hz, add_zero]
  intro l hl
  rw [scaledMoment, scaledMoment, populationMean_anchored a μ s (scaled_integrable _ _ _),
    populationMean_anchored a ν t (scaled_integrable _ _ _), hm]
  simp only [ht, mul_add, Finset.sum_add_distrib]
  rw [show ∑ j, response d (a j) ^ l * c j =
    scaledMoment d l μ - scaledMoment d l ν from hc ⟨l, hl⟩]
  unfold scaledMoment
  ring

/-- One translation in the positive weights works simultaneously
at all starting weights. This uniformity allows a continuous prior
over the weights to stay fixed as the data laws change. -/
theorem MatchBelow.weight_shift (h : MatchBelow k μ ν) (hk : 0 < k) (hs : Vanishing S)
    (ha : Function.Injective a) :
    ∃ c : ℕ → Fin k → ℝ, Tendsto c atTop (𝓝 0) ∧
      ∀ᶠ i in atTop, ∀ s t, (∀ j, exp (t j) = exp (s j) + c i j) →
        ∀ m < k, (records m (S.d i)).population (anchored a μ s) =
          (records m (S.d i)).population (anchored a ν t) := by
  obtain ⟨c, hc, he⟩ := correction hs ha h
  refine ⟨c, tendsto_pi_nhds.mpr hc, ?_⟩
  filter_upwards [he, hs.positive] with i hi hd s t ht m hm
  exact records_eq hd.ne' (fun l hl => anchor_eq hk ht hi l (lt_of_le_of_lt hl hm))

/-- Two populations with the same moments below order k can be
perturbed to match *exactly* on all lengths below k, with the
perturbations approaching the same vector of log weights. -/
theorem MatchBelow.moving_weights (h : MatchBelow k μ ν) (hk : 0 < k) (hs : Vanishing S)
    (ha : Function.Injective a) (s : Fin k → ℝ) :
    ∃ t : ℕ → Fin k → ℝ, Tendsto t atTop (𝓝 s) ∧
      ∀ᶠ i in atTop, ∀ m < k, (records m (S.d i)).population (anchored a μ s) =
        (records m (S.d i)).population (anchored a ν (t i)) := by
  obtain ⟨c, hc, he⟩ := h.weight_shift hk hs ha
  have hw (j) : Tendsto (fun i => exp (s j) + c i j) atTop (𝓝 (exp (s j))) := by
    simpa only [Pi.zero_apply, add_zero] using (tendsto_pi_nhds.mp hc j).const_add (exp (s j))
  refine ⟨fun i j => log (exp (s j) + c i j), tendsto_pi_nhds.mpr fun j => ?_, ?_⟩
  · simpa only [log_exp] using (hw j).log (exp_pos _).ne'
  have hp : ∀ᶠ i in atTop, ∀ j, 0 < exp (s j) + c i j :=
    eventually_all.mpr fun j => (hw j).eventually (lt_mem_nhds (exp_pos _))
  filter_upwards [hp, he] with i hi hei
  exact hei _ _ (fun j => exp_log (hi j))

end Rati.SLT.DiscountProbe.FreshPanel

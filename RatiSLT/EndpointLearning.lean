/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.EndpointPrecision
import RatiSLT.EndpointAlternatives
import RatiSLT.EndpointCriterion

/-! # All fixed priors under bounded information per person

At the upper endpoint, a loss no larger than a constant times
the mean displacement learns exactly up to the first-order
price scale. The per-person number of signs may be unbounded.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter LawFamily Experiments Panels
open scoped ENNReal Topology

variable {S : Schedule} {n : ℕ} {μ ν : Population} {g : Population → ℝ} {r : ℝ}
open Real BinaryEvidence TwoReports
variable {m k j q : ℕ} {d : ℝ}
variable {s : unitInterval} {x : Signal}
variable {w K : ℝ}
variable {L : ℝ}
variable {D : PricedChoice Population} {C : ℕ → ℝ}

theorem path_affine (h : (mixtures Signal).Affine g) (μ ν : Population)
    (s : unitInterval) :
    g (path μ ν s) = (1 - s.val) * g μ + s.val * g ν := by
  have he := h μ ν s.val s.property
  change g (segment μ ν s.val) = _ at he
  simpa only [path, LawFamily.segment, projIcc_of_mem _ s.property] using he

theorem BoundedInfo.local_loss_floor (hi : BoundedInfo S)
    (hx : D.endpoint = point high) (ha : (mixtures Signal).Affine D.costly) :
    ∃ b > (0 : ℝ), ∀ n, ∃ μ, S.contrast n D.endpoint μ ≤ 1 ∧
      b * S.orderScale 1 n ≤ D.costly μ := by
  have hn : point low ≠ D.endpoint := by
    intro e
    rw [hx] at e
    have h := congrArg (moment 1) e
    norm_num [point_moment, high, low] at h
  have hp := (D.costly_nonneg _).lt_of_ne (Ne.symm (mt (D.zero_iff _).mp hn))
  obtain ⟨a, hh, hl⟩ := hi.contamination (point low) high
  refine ⟨a * D.costly (point low), by positivity, fun n => ?_⟩
  obtain ⟨s, hs, hu⟩ := hl n
  rw [← hx] at hu
  refine ⟨_, hu, ?_⟩
  rw [path_affine ha, D.zero, hs]
  exact le_of_eq (by ring)

theorem BoundedInfo.endpoint_bound_iff (hi : BoundedInfo S)
    (hx : D.endpoint = point high) (ha : (mixtures Signal).Affine D.costly)
    (hl : ∃ L > (0 : ℝ), ∀ μ, D.costly μ ≤ L * (1 - moment 1 μ))
    (hp : ∀ᶠ n in atTop, 0 < C n) :
    D.BoundedAtEndpoint (fun n => S.contrast n D.endpoint) C ↔
      IsBoundedUnder (· ≤ ·) atTop (fun n => C n * S.orderScale 1 n) := by
  constructor
  · rintro ⟨K, _, hk⟩
    obtain ⟨b, hb, hu⟩ := hi.local_loss_floor hx ha
    refine ⟨K / b, ?_⟩
    change ∀ᶠ n in atTop, C n * S.orderScale 1 n ≤ K / b
    filter_upwards [hp, hk] with n hn ht
    obtain ⟨μ, he, hv⟩ := hu n
    rw [le_div_iff₀ hb, mul_assoc, mul_comm _ b]
    exact (mul_le_mul_of_nonneg_left hv hn.le).trans (ht μ he)
  rintro ⟨K, hk⟩
  change ∀ᶠ n in atTop, C n * S.orderScale 1 n ≤ K at hk
  obtain ⟨a, h₁, hu⟩ := hi.endpoint_precision
  obtain ⟨L, h₂, hl⟩ := hl
  refine ⟨L * a * max K 1, by positivity, ?_⟩
  filter_upwards [hp, hk] with n hn ht μ he
  rw [hx] at he
  calc
    _ ≤ C n * (L * (a * S.orderScale 1 n)) := mul_le_mul_of_nonneg_left
      ((hl μ).trans (mul_le_mul_of_nonneg_left (hu n μ he) h₂.le)) hn.le
    _ = L * a * (C n * S.orderScale 1 n) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (ht.trans (le_max_left _ _)) (by positivity)

theorem BoundedInfo.all_priors_iff (hi : BoundedInfo S)
    (hx : D.endpoint = point high) (ha : (mixtures Signal).Affine D.costly)
    (hl : ∃ L > (0 : ℝ), ∀ μ, D.costly μ ≤ L * (1 - moment 1 μ))
    (hc : Tendsto C atTop atTop) :
    (∀ ρ : ProbabilityMeasure Population, Tendsto
      (fun n => (S.pooledFamily n).optimalRisk (ρ : Measure Population) (D.regret (C n)))
      atTop (𝓝 0)) ↔
      IsBoundedUnder (· ≤ ·) atTop (fun n => C n * S.orderScale 1 n) :=
  (D.all_priors_iff (P := S.pooledFamily) (N := S.people) (p := S.person)
    S.pooled_joint S.person_continuous S.person_affine ha hc).trans
    (hi.endpoint_bound_iff hx ha hl (hc.eventually (eventually_gt_atTop _)))

end Rati.SLT.DiscountProbe.FreshPanel

/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.MirrorPrior
import RatiSLTExamples.CriticalPrice

/-! # Polynomial and logarithmic price limits under fixed priors

At the first-moment boundary every fixed prior still learns.
At the earlier second-moment boundary a worst prior can already
leave a positive fraction of the risk.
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
open Asymptotics SignPrediction
variable {α β : ℝ} {C : ℕ → ℝ}
variable {δ γ p : ℝ} {F : ℕ → ℝ}
open ModelEffect Rati.Math
variable {a b : ℝ}

private theorem bounded_iff_one (hp : ∀ᶠ n in atTop, 0 ≤ F n) :
    IsBoundedUnder (· ≤ ·) atTop F ↔ F =O[atTop] fun _ => (1 : ℝ) := by
  rw [bigO_nonneg_iff hp (.of_forall fun _ => zero_le_one)]
  simp only [IsBoundedUnder, IsBounded, eventually_map, mul_one]

theorem PowerPanels.every_prior_rate (h : PowerPanels S α β) (hm : ∀ i, 1 ≤ S.m i)
    (hc : Tendsto C atTop atTop) :
    EveryPrior S C ↔ IsBoundedUnder (· ≤ ·) atTop
      (fun n => C n * precisionRate (1 + β - 2 * α) n) := by
  rw [every_prior_expensive h.bounded_info hc]
  have ha : S.orderScale 1 =Θ[atTop] precisionRate (1 + β - 2 * α) := by
    simpa only [Nat.cast_one, mul_one] using h.scale_rate (k := 1)
      (fun i => (width_le (by decide : 0 < (1 : ℕ))).trans (hm i))
  have ht := (isTheta_refl C atTop).mul ha
  have hp := hc.eventually (eventually_ge_atTop 0)
  rw [bounded_iff_one (hp.mono fun n hn => mul_nonneg hn (S.orderScale_pos 1 n).le),
    bounded_iff_one (hp.mono fun n hn => mul_nonneg hn (precisionRate_nonneg _ _))]
  exact ⟨fun hu => ht.2.trans hu, fun hu => ht.1.trans hu⟩

theorem PowerPanels.every_prior_polynomial (h : PowerPanels S α β) (hm : ∀ i, 1 ≤ S.m i)
    (hd : 0 < δ) :
    EveryPrior S (fun n => (n : ℝ) ^ δ) ↔ 2 * α + 2 * δ ≤ 1 + β := by
  have hx : Tendsto (fun n : ℕ => (n : ℝ) ^ δ) atTop atTop :=
    (tendsto_rpow_atTop hd).comp tendsto_natCast_atTop_atTop
  rw [h.every_prior_rate hm hx]
  constructor
  · intro hh
    by_contra! he
    exact not_isBoundedUnder_of_tendsto_atTop (polynomial_price_diverges hd
      (by linarith : 1 + β - 2 * α < 2 * δ)) hh
  intro he
  refine isBoundedUnder_of_eventually_le (a := (1 : ℝ)) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hp : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  rw [precisionRate_growing (by linarith : 0 < 1 + β - 2 * α),
    ← Real.rpow_add (zero_lt_one.trans_le hp)]
  exact Real.rpow_le_one_of_one_le_of_nonpos hp (by linarith)

theorem PowerPanels.every_prior_log (h : PowerPanels S α β) (hm : ∀ i, 1 ≤ S.m i)
    (he : 2 * α = 1 + β) (hd : 0 < δ) :
    EveryPrior S (fun n => (Real.log n) ^ δ) ↔ δ ≤ 1 / 2 := by
  have ht : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hx : Tendsto (fun n : ℕ => (Real.log n) ^ δ) atTop atTop :=
    (tendsto_rpow_atTop hd).comp ht
  rw [h.every_prior_rate hm hx, he, sub_self]
  constructor
  · intro hh
    by_contra! hn
    exact not_isBoundedUnder_of_tendsto_atTop (log_price_diverges hn) hh
  intro hn
  refine isBoundedUnder_of_eventually_le (a := (1 : ℝ)) ?_
  filter_upwards [ht.eventually (eventually_ge_atTop 1)] with n hp
  rw [precisionRate_critical, Real.sqrt_eq_rpow, ← rpow_neg (zero_le_one.trans hp),
    ← Real.rpow_add (zero_lt_one.trans_le hp)]
  exact Real.rpow_le_one_of_one_le_of_nonpos hp (by linarith)

end Rati.SLT.DiscountProbe.FreshPanel

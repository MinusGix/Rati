/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.InductionSeries
import RatiSLT.InductionGibbs

/-!
# The SLT exponents that determine settlement

Three tests have exactly the same boundary. Can any funded strategy
achieve unbounded settled profit? Can an efficient one do so? Can any
funded strategy with bounded short positions achieve unbounded live
profit? A single share per day witnesses the entire positive region.
Without a short limit the live test is positive on both sides.
-/

noncomputable section
namespace Rati.SLT.Disclosure

open Filter MeasureTheory SingularLearningTheory Asymptotics
open scoped ENNReal

variable {W : Type*} [MeasurableSpace W] {μ : Measure W} {S : Set W} {K g : W → ℝ}
  {l m l' m' r : ℝ}

def Pays (r l m l' m' : ℝ) : Prop := r * (l'-l) < 1 ∨ r * (l'-l) = 1 ∧ -1 ≤ m'-m

/-- A power-log series test shared by soft costs and exact sublevel tests. -/
theorem profile_pays_iff (r l m l' m' : ℝ) :
    ¬ Summable (profile (r * (l-l')) (m'-m)) ↔ Pays r l m l' m' := by
  rw [profile_iff, Pays,
    show r * (l-l') = -(r * (l'-l)) by ring]
  constructor
  · intro hn
    rcases lt_trichotomy (r * (l'-l)) 1 with h1|h1|h1
    · exact .inl h1
    · exact .inr ⟨h1, le_of_not_gt fun hm => hn (.inr ⟨by linarith, hm⟩)⟩
    · exact (hn (.inl (by linarith))).elim
  · rintro (e|⟨e,f⟩) (a|⟨a,b⟩) <;> linarith

namespace Volume

variable (h : Volume μ S K l m)
include h

theorem rate (c : Cost μ S g) (w : HasLLCExponentsOn (weightedPrior μ g) S K l' m')
    (hr : 0 < r) :
    curve μ S g K r =Θ[atTop] profile (r * (l-l')) (m'-m) := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^r) atTop atTop :=
    (tendsto_rpow_atTop hr).comp tendsto_natCast_atTop_atTop
  have a := (gibbsCost_rate h.law w h.region c.measurable c.nonneg h.measurable
    h.nonneg h.finite c.finite).comp_tendsto ht
  refine (isTheta_const_mul_right (Real.rpow_pos_of_pos hr (m'-m)).ne').mp
    (a.trans_eventuallyEq ?_)
  filter_upwards [eventually_gt_atTop 1] with n hn
  have hn' : (1:ℝ) < n := by exact_mod_cast hn
  have hp := zero_lt_one.trans hn'
  simp only [Function.comp_apply, profile, Real.log_rpow hp, Real.rpow_mul hp.le,
    Real.mul_rpow hr.le (Real.log_pos hn').le]
  ring

theorem boundary (c : Cost μ S g) (w : HasLLCExponentsOn (weightedPrior μ g) S K l' m')
    (hr : 0 < r) : ¬ Summable (curve μ S g K r) ↔ Pays r l m l' m' := by
  rw [(h.rate c w hr).summable_iff_nat, profile_pays_iff]

/-- All three equivalences hold for the full region, including the
critical exponent and arbitrary real multiplicities. -/
theorem threshold (c : Cost μ S g) (w : HasLLCExponentsOn (weightedPrior μ g) S K l' m')
    (hr : 0 < r) :
    let d := curve μ S g K r
    ((∃ q, Settled d q) ↔ Pays r l m l' m') ∧
    ((∃ q, Efficient q ∧ Settled d q) ↔ Pays r l m l' m') ∧
    ((∃ q, (∃ A : ℝ, ∀ n, -A ≤ q n) ∧ Exploit d q) ↔ Pays r l m l' m') ∧
    Exploit d blind := by
  have e := h.boundary c w hr
  have hd := h.curve_ge c r
  exact ⟨(settled_iff hd).trans e, (efficient_settled_iff hd).trans e,
    (limited_iff hd).trans e, h.exploits c hr⟩

/-- At cost Kᵃ the test simplifies to r a ≤ 1. No second volume
hypothesis is required. The unit bound ensures a legitimate price. -/
theorem loss_power (hl : 0 < l) (unit : ∀ w ∈ S, K w ≤ 1) {a : ℝ} (ha : 0 ≤ a)
    (hr : 0 < r) :
    (∃ q, Efficient q ∧ Settled (curve μ S (fun w => K w ^ a) K r) q) ↔ r * a ≤ 1 := by
  have c : Cost μ S (fun w => K w ^ a) := by
    refine ⟨h.measurable.pow_const a, fun w hw => Real.rpow_nonneg (h.nonneg w hw) _,
      weightedPrior_finite h.region h.finite (c := 1) ?_⟩
    exact fun w hw => Real.rpow_le_one (h.nonneg w hw) (unit w hw) ha
  have wt := weightedPrior_loss_power h.law hl h.region h.finite h.measurable h.nonneg ha
  rw [(h.threshold c wt hr).2.1, Pays, add_sub_cancel_left, sub_self]
  exact ⟨by rintro (a|⟨a,_⟩) <;> linarith, fun le =>
    le.lt_or_eq.elim Or.inl (fun eq => Or.inr ⟨eq, by norm_num⟩)⟩

end Volume

end Rati.SLT.Disclosure

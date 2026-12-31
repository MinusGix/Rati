/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.PolePricing
import RatiSLT.Analytic.AnnealedSwitch

/-!
# Phase transitions of the posterior at mixed log orders

Pass from signed evidence to the actual empirical posterior and to
the displacement of its unique decision threshold under a prior tilt.
At a tie all terms of the leading order use the same chart draw.
The lower-order cancellation tests are necessary for tightness even
when the center or the proposed order is incorrect.
-/

noncomputable section
namespace Rati.SLT.Phase.Basin.Mixed

open MeasureTheory ProbabilityTheory Filter Topology Real Set SingularLearningTheory Function
open Coexistence (offset empirical weight total read boundary slope)
open ReadoutThreshold

variable {X I Ω : Type*} [MeasurableSpace X] [Fintype I] {q : Measure X}
  [IsProbabilityMeasure q] {D : I → Basin q} {A : ∀ i, (D i).Atlas}
  {Xs : ℕ → Ω → X} {b H : ℕ × Ω → ℝ} {d : ℕ × Ω → I → ℝ}
  {p δ u v : I → ℝ} {g : I → ℕ} {a w ρ y : ℝ}

local notation "L" => logTime b
local notation "G" => anchor D p g
local notation "c" => Coexistence.contrast p u y

/-- Drift of the signed weight contributed by the prior prices. -/
def drift (D : I → Basin q) (δ u : I → ℝ) (y : ℝ) :=
  ∑ i, (u i - y) * (δ i * (D i).amplitude)

/-- The full limit, with arbitrary delayed basins and price drift. -/
def response (A : ∀ i, (D i).Atlas) (p : I → ℝ) (g : I → ℕ) (δ u : I → ℝ)
    (y a w ρ : ℝ) (z : ChartSpace A) :=
  (band A (Coexistence.contrast p u y) g a w ρ z + drift D δ u y) / ∑ i, anchor D p g i

theorem regular_response (A : ∀ i, (D i).Atlas) (p : I → ℝ) (g : I → ℕ)
    (δ u : I → ℝ) (y a w ρ : ℝ) :
    (chartCover A).Regular (response A p g δ u y a w ρ) :=
  fun n => ((regular_band _ _ _ _ _ _ n).add continuousOn_const).div_const _

theorem analytic_response (A : ∀ i, (D i).Atlas) (p : I → ℝ) (g : I → ℕ)
    (δ u : I → ℝ) (y a w ρ : ℝ) (x : ChartSpace A) (hx : x ∈ (chartCover A).carrier)
    (z : ChartSpace A) (hz : z ∈ (chartCover A).carrier) :
    AnalyticOnNhd ℝ (fun t => response A p g δ u y a w ρ (Rotation.arc x z t)) univ :=
  fun t ht => ((analytic_band _ _ _ _ _ _ x hx z hz t ht).add analyticAt_const).div_const

/-- The order-zero test checks the chosen center against the
dominant posterior weights. -/
theorem centered (ha : 0 < ρ) (hc : Below A c g a ρ) :
    ∑ i, Coexistence.contrast G u y i = 0 := by
  obtain ⟨_, _, he⟩ := hc 0 0 (by simpa using ha)
  have h := he 0 Fin.elim0 (fun i => i.elim0) 0
  rw [← h, entry]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Atlas.shifted_constant, Nat.factorial_zero, Nat.cast_one, div_one, Nat.zero_sub,
    momentPole_zero, Nat.le_zero, Coexistence.contrast, anchor]
  split <;> ring

variable [Nonempty I]

def change (D : I → Basin q) (Xs : ℕ → Ω → X) (b : ℕ × Ω → ℝ)
    (d : ℕ × Ω → I → ℝ) (u : I → ℝ) (y ρ : ℝ) (x : ℕ × Ω) :=
  (logTime b x)^ρ * (read u (empirical D Xs b d x.1 x.2) - y)

def adjustment (D : I → Basin q) (Xs : ℕ → Ω → X) (b H : ℕ × Ω → ℝ)
    (d : ℕ × Ω → I → ℝ) (p : I → ℝ) (g : I → ℕ) (u : I → ℝ) (y ρ : ℝ) (x : ℕ × Ω) :=
  ∑ i, (u i - y) * ((logTime b x)^ρ * (weight D Xs b H d x i -
    p i * (1/logTime b x)^(g i) * (D i).normalized Xs b x))

theorem accounting {x : ℕ × Ω} (hv : ∀ i, (D i).Valid Xs x)
    (b H : ℕ × Ω → ℝ) (d : ℕ × Ω → I → ℝ) (p : I → ℝ) (g : I → ℕ)
    (u : I → ℝ) (y ρ : ℝ) :
    change D Xs b d u y ρ x * total D Xs b H d x =
      (logTime b x)^ρ * signed D Xs b (Coexistence.contrast p u y) g x +
        adjustment D Xs b H d p g u y ρ x := by
  rw [change, mul_assoc, sub_mul, Coexistence.read, Finset.sum_mul]
  simp only [Coexistence.empirical_eq hv b H d, mul_assoc,
    div_mul_cancel₀ _ (Coexistence.total_pos hv b H d).ne']
  rw [total, Finset.mul_sum _ _ y, ← Finset.sum_sub_distrib, signed, Finset.mul_sum,
    Finset.mul_sum, adjustment, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by unfold Coexistence.contrast; ring

namespace Pricing

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : Measure (ChartSpace A)} [IsProbabilityMeasure μ] (hp : Pricing D Xs P b H d p g ρ δ)
  (hiid : IsIIDSample q Xs P) (hb : LogWindow (inProbability P) b a w)
  (hr : 0 < ρ) (h : ChartLaw A Xs P μ)

include hp hiid

omit [Nonempty I] in
theorem correction (hc : MomentWindow (inProbability P) b 1) (u : I → ℝ) (y : ℝ) :
    Tendsto (adjustment D Xs b H d p g u y ρ) (inProbability P) (𝓝 (drift D δ u y)) :=
  tendsto_finsetSum _ fun i _ => (hp.weight_error hiid hc i).const_mul _

include hr

theorem change_tight (hc : MomentWindow (inProbability P) b 1) :
    Tight P (change D Xs b d u y ρ) ↔
      Tight P (fun x => (L x)^ρ * signed D Xs b c g x) := by
  have ht := hp.total_limit hiid hc hr
  have he := bounded (hp.correction hiid hc u y)
  constructor
  · intro hv
    refine ((hv.mul (bounded ht)).sub he).congr ?_
    filter_upwards [Coexistence.Balance.valid hiid D] with x hx
    rw [accounting hx b H d p g u y ρ, add_sub_cancel_right]
  intro hv
  refine ((hv.add he).mul (bounded (ht.inv₀ hp.mass.ne'))).congr ?_
  filter_upwards [Coexistence.Balance.valid hiid D] with x hx
  rw [← accounting hx, mul_inv_cancel_right₀ (Coexistence.total_pos hx b H d).ne']

include h

/-- The leading response polynomial follows arbitrary tight multipliers
on the same data. This also gives uniformity over compact ranges. -/
theorem readout_adaptive {U : ℕ × Ω → ℝ} (hU : LogControl P b a U) (hc : Below A c g a ρ) :
    Tendsto (fun x => change D Xs b d u y ρ x -
      response A p g δ u y a (U x) ρ (fields A Xs x.1 x.2)) (inProbability P) (𝓝 0) := by
  have ha := track_adaptive h hiid hU hc
  have ht : Tight P (change D Xs b d u y ρ) := (hp.change_tight hiid hr hU.basic).mpr
    (((Tight.of_tendsto_zero ha).add (tight_curve h hiid hU c g ρ)).congr
      (.of_forall fun _ => sub_add_cancel _ _))
  have hz := (hp.total_limit hiid hU.basic hr).sub_const (∑ i, G i)
  have he := (hp.correction hiid hU.basic u y).sub_const (drift D δ u y)
  rw [sub_self] at he hz
  have hs := ((ha.add he).sub (ht.mul_vanishing hz)).div_const (∑ i, G i)
  rw [add_zero, sub_zero, zero_div] at hs
  refine hs.congr' ?_
  filter_upwards [Coexistence.Balance.valid hiid D] with x hx
  rw [sub_add_sub_comm, ← accounting hx, response]
  have := hp.mass
  field_simp
  ring

include hb

theorem readout_tight_iff :
    Tight P (change D Xs b d u y ρ) ↔ Below A c g a ρ :=
  (hp.change_tight hiid hr hb.basic).trans (tight_iff h hiid hb)

theorem readout_track (hc : Below A c g a ρ) :
    Tendsto (fun x => change D Xs b d u y ρ x -
      response A p g δ u y a w ρ (fields A Xs x.1 x.2)) (inProbability P) (𝓝 0) :=
  hp.readout_adaptive hiid hr h hb.control hc

omit hr [Nonempty I] in
theorem response_density :
    μ.map (response A p g δ u y a w ρ) ≪ volume ↔ Random A c g a ρ := by
  rw [h.density_regular_iff hiid (regular_response _ _ _ _ _ _ _ _ _)
    (analytic_response _ _ _ _ _ _ _ _ _), ← density_iff h hiid hb.order hb.weight,
    h.density_regular_iff hiid (regular_band _ _ _ _ _ _) (analytic_band _ _ _ _ _ _)]
  simp only [response, div_left_inj₀ hp.mass.ne', add_left_inj]

theorem readout_constant (r : ℝ) :
    Tendsto (change D Xs b d u y ρ) (inProbability P) (𝓝 r) ↔
      Below A c g a ρ ∧ response A p g δ u y a w ρ 0 = r ∧ ¬ Random A c g a ρ := by
  have ht := Blocks.deterministic (h.map_regular hiid (regular_response A p g δ u y a w ρ)) r
  have he : (∀ᵐ z ∂μ, response A p g δ u y a w ρ z = r) ↔
      response A p g δ u y a w ρ 0 = r ∧ ¬ Random A c g a ρ := by
    simp only [response, div_eq_iff hp.mass.ne', ← eq_sub_iff_add_eq]
    exact band_constant h hiid hb.order hb.weight
  constructor
  · intro hv
    have hc := (hp.readout_tight_iff hiid hb hr h).mp (bounded hv)
    refine ⟨hc, he.mp (ht.mp ?_)⟩
    simpa only [sub_sub_cancel, sub_zero, comp_apply] using
      hv.sub (hp.readout_track hiid hb hr h hc)
  rintro ⟨hc, hy⟩
  simpa only [sub_add_cancel, zero_add, comp_apply] using
    (hp.readout_track hiid hb hr h hc).add (ht.mpr (he.mpr hy))

omit hr [Nonempty I] in
theorem response_nonzero (hf : First A c g a ρ) (hd : drift D δ u y = 0) :
    ∀ᵐ z ∂μ, response A p g δ u y a w ρ z ≠ 0 := by
  filter_upwards [nonzero h hiid hb.order hb.weight hf] with z hz
  rw [response, hd, add_zero]
  exact div_ne_zero hz hp.mass.ne'

section Measurable

variable (hm : ∀ n, AEMeasurable (fun ω => b (n, ω)) P)
  (hd : ∀ i n, AEMeasurable (fun ω => d (n, ω) i) P)

include hm hd

omit hp hb hr h [IsProbabilityMeasure q] [IsProbabilityMeasure P] in
theorem measurable_change (u : I → ℝ) (y ρ : ℝ) (n : ℕ) :
    AEMeasurable (fun ω => change D Xs b d u y ρ (n, ω)) P :=
  (((hm n).const_mul (n:ℝ)).log.pow_const ρ).mul
    (((Coexistence.continuous_read u).measurable.comp_aemeasurable
      (Coexistence.Window.measurable hiid hm hd n)).sub_const y)

theorem readout_law (hc : Below A c g a ρ) :
    TendstoInDistribution (fun n ω => change D Xs b d u y ρ (n, ω)) atTop
      (response A p g δ u y a w ρ) (fun _ => P) μ :=
  tendstoInDistribution_of_tendstoInMeasure_sub _ _
    (h.map_regular hiid (regular_response _ _ _ _ _ _ _ _ _))
    (tendsto_inProbability_iff.mp (hp.readout_track hiid hb hr h hc))
    (measurable_change hiid hm hd u y ρ)

theorem readout_order (hf : First A c g a ρ) (hz : drift D δ u y = 0) :
    Tendsto (fun x : ℕ × Ω => -log |read u (empirical D Xs b d x.1 x.2) - y| / log (L x))
      (inProbability P) (𝓝 ρ) :=
  order_of_law hb (F := fun x => read u (empirical D Xs b d x.1 x.2) - y)
    (hp.readout_law hiid hb hr h hm hd hf.below) (hp.response_nonzero hiid hb h hf hz)

theorem readout_uniform (hc : Below A c g a ρ) (he : Random A c g a ρ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ r, |P.real {ω | change D Xs b d u y ρ (n, ω) ≤ r} -
      cdf (μ.map (response A p g δ u y a w ρ)) r| < ε :=
  Coexistence.uniform_cdf (hp.readout_law hiid hb hr h hm hd hc)
    (fun r => (hp.response_density hiid hb h).mpr he (measure_singleton r)) hε

end Measurable

def move (D : I → Basin q) (Xs : ℕ → Ω → X) (b : ℕ × Ω → ℝ)
    (d : ℕ × Ω → I → ℝ) (u v : I → ℝ) (y ρ : ℝ) (x : ℕ × Ω) :=
  (logTime b x)^ρ * boundary D Xs b d u v y x

def shift (A : ∀ i, (D i).Atlas) (p : I → ℝ) (g : I → ℕ) (δ u v : I → ℝ)
    (y a w ρ : ℝ) (z : ChartSpace A) :=
  -response A p g δ u y a w ρ z / slope (anchor D p g) u v y

variable (hv : Crosses (anchor D p g) (offset u y) v)

include hv

omit hp hiid hb hr h [MeasurableSpace Ω] in
theorem boundary_identity (Xs : ℕ → Ω → X) (b : ℕ × Ω → ℝ)
    (d : ℕ × Ω → I → ℝ) (ρ : ℝ) (x : ℕ × Ω) :
    move D Xs b d u v y ρ x * secant (empirical D Xs b d x.1 x.2)
      (offset u y) v (boundary D Xs b d u v y x) = -change D Xs b d u y ρ x := by
  have he := Coexistence.Balance.secant_identity hv D Xs b d 0 x
  simp only [Coexistence.displacement, Coexistence.scaled, Coexistence.scale, pow_zero, div_one]
    at he
  rw [move, mul_assoc, he, mul_neg, change]

omit hr h hiid hb [Nonempty I] in
theorem sensitivity_pos : 0 < slope G u v y :=
  (hv.rescale (inv_pos.mpr hp.mass)).sensitivity_pos

omit h in
theorem boundary_zero (hc : Below A c g a ρ) :
    Tendsto (boundary D Xs b d u v y) (inProbability P) (𝓝 0) := by
  have hv' := hv.rescale (inv_pos.mpr hp.mass)
  have ht := hv'.cut_tendsto (hp.probabilities hiid hb.basic hr)
    (.of_forall fun _ => hv.positive (posterior_pos _))
  rw [← hv'.eq.mp (by rw [score_smul, Coexistence.score_at_zero, centered hr hc,
    mul_zero] : ReadoutThreshold.score _ _ _ 0 = 0)] at ht
  exact ht

omit h hv in
theorem sensitivity_limit (ht : Tendsto (boundary D Xs b d u v y) (inProbability P) (𝓝 0)) :
    Tendsto (fun x => secant (empirical D Xs b d x.1 x.2) (offset u y) v
      (boundary D Xs b d u v y x)) (inProbability P) (𝓝 (slope G u v y)) :=
  secant_tendsto (hp.probabilities hiid hb.basic hr) ht _ _

/-- The threshold and the readout require exactly the same tests.
In particular, no centering assumption is needed in this equivalence. -/
theorem boundary_tight_iff :
    Tight P (move D Xs b d u v y ρ) ↔ Below A c g a ρ := by
  constructor
  · intro ht
    have hz : Tendsto (boundary D Xs b d u v y) (inProbability P) (𝓝 0) := by
      refine (ht.mul_vanishing (((tendsto_rpow_atTop hr).comp hb.top).inv_tendsto_atTop)).congr'
        ?_
      filter_upwards [hb.top.eventually_gt_atTop 0] with x hx
      rw [move, Pi.inv_apply, comp_apply, mul_comm _ (boundary _ _ _ _ _ _ _ _),
        mul_inv_cancel_right₀ (rpow_pos_of_pos hx ρ).ne']
    apply (hp.readout_tight_iff hiid hb hr h).mp
    refine (ht.mul (bounded (hp.sensitivity_limit hiid hb hr hz))).neg.congr ?_
    exact .of_forall fun x => by dsimp only; rw [boundary_identity hv, neg_neg]
  intro hc
  have ht := (hp.readout_tight_iff hiid hb hr h).mpr hc
  have hs := hp.sensitivity_limit hiid hb hr (hp.boundary_zero hiid hb hr hv hc)
  have hh := hp.sensitivity_pos hv
  refine (ht.neg.mul (bounded (hs.inv₀ hh.ne'))).congr ?_
  filter_upwards [hs.eventually_const_lt hh] with x hx
  rw [← boundary_identity hv, mul_inv_cancel_right₀ hx.ne']

theorem boundary_track (hc : Below A c g a ρ) :
    Tendsto (fun x => move D Xs b d u v y ρ x -
      shift A p g δ u v y a w ρ (fields A Xs x.1 x.2)) (inProbability P) (𝓝 0) := by
  have ht := (hp.boundary_tight_iff hiid hb hr h hv).mpr hc
  have hs := (hp.sensitivity_limit hiid hb hr (hp.boundary_zero hiid hb hr hv hc)).const_sub
    (slope G u v y)
  rw [sub_self] at hs
  have he := ((ht.mul_vanishing hs).sub (hp.readout_track hiid hb hr h hc)).div_const
    (slope G u v y)
  rw [sub_zero, zero_div] at he
  refine he.congr fun _ => ?_
  rw [mul_sub, boundary_identity hv, shift]
  have := hp.sensitivity_pos hv
  field_simp
  ring

omit hp hr hiid hb h hv [Nonempty I] in
theorem regular_shift (A : ∀ i, (D i).Atlas) (p : I → ℝ) (g : I → ℕ)
    (δ u v : I → ℝ) (y a w ρ : ℝ) :
    (chartCover A).Regular (shift A p g δ u v y a w ρ) :=
  fun n => (regular_response _ _ _ _ _ _ _ _ _ n).neg.div_const _

omit hp hr hiid hb h hv [Nonempty I] in
theorem analytic_shift (A : ∀ i, (D i).Atlas) (p : I → ℝ) (g : I → ℕ)
    (δ u v : I → ℝ) (y a w ρ : ℝ) (x : ChartSpace A) (hx : x ∈ (chartCover A).carrier)
    (z : ChartSpace A) (hz : z ∈ (chartCover A).carrier) :
    AnalyticOnNhd ℝ (fun t => shift A p g δ u v y a w ρ (Rotation.arc x z t)) univ :=
  fun t ht => (analytic_response _ _ _ _ _ _ _ _ _ x hx z hz t ht).neg.div_const

omit hr [Nonempty I] in
theorem shift_density :
    μ.map (shift A p g δ u v y a w ρ) ≪ volume ↔ Random A c g a ρ := by
  rw [h.density_regular_iff hiid (regular_shift _ _ _ _ _ _ _ _ _ _)
    (analytic_shift _ _ _ _ _ _ _ _ _ _), ← hp.response_density hiid hb h,
    h.density_regular_iff hiid (regular_response _ _ _ _ _ _ _ _ _)
      (analytic_response _ _ _ _ _ _ _ _ _)]
  simp only [shift, div_left_inj₀ (hp.sensitivity_pos hv).ne', neg_inj]

variable (hm : ∀ n, AEMeasurable (fun ω => b (n, ω)) P)
  (hd : ∀ i n, AEMeasurable (fun ω => d (n, ω) i) P)

include hm hd

omit hp hb hr h [IsProbabilityMeasure P] in
theorem measurable_move (ρ : ℝ) (n : ℕ) :
    AEMeasurable (fun ω => move D Xs b d u v y ρ (n, ω)) P := by
  have hx : AEMeasurable (fun ω => energies D (b (n, ω)) Xs (n, ω) + d (n, ω)) P :=
    AEMeasurable.of_eval fun i =>
      (adaptive_energy_measurable (D i).standing.measurable (D i).prior_integrable
        hiid (hm n) n).add (hd i n)
  exact (((hm n).const_mul (n:ℝ)).log.pow_const ρ).mul
    (hv.continuous_threshold.measurable.comp_aemeasurable hx)

theorem boundary_law (hc : Below A c g a ρ) :
    TendstoInDistribution (fun n ω => move D Xs b d u v y ρ (n, ω)) atTop
      (shift A p g δ u v y a w ρ) (fun _ => P) μ :=
  tendstoInDistribution_of_tendstoInMeasure_sub _ _
    (h.map_regular hiid (regular_shift _ _ _ _ _ _ _ _ _ _))
    (tendsto_inProbability_iff.mp (hp.boundary_track hiid hb hr h hv hc))
    (measurable_move hiid hv hm hd ρ)

/-- Uniform calibration of the actual decision curve. Even tilts
varying with sample size are included. The exceptional set where
the log time is nonpositive is controlled once for all thresholds. -/
theorem decision_uniform (hc : Below A c g a ρ) (he : Random A c g a ρ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t : ℝ,
      |P.real {ω | y ≤ read u (empirical D Xs b
        (Coexistence.tilted d v (t / (L (n, ω))^ρ)) n ω)} -
        cdf (μ.map (shift A p g δ u v y a w ρ)) t| < ε := by
  have ht := Coexistence.uniform_cdf (hp.boundary_law hiid hb hr h hv hm hd hc)
    (fun t => (hp.shift_density hiid hb h hv).mpr he (measure_singleton t)) (half_pos hε)
  filter_upwards [ht, eventually_inProbability.mp (hb.top.eventually_gt_atTop 0) _
    (half_pos hε)] with n hn hl t
  let U := {ω | y ≤ read u (empirical D Xs b (Coexistence.tilted d v (t / (L (n, ω))^ρ)) n ω)}
  let V := {ω | move D Xs b d u v y ρ (n, ω) ≤ t}
  let E := {ω | ¬ 0 < L (n, ω)}
  have hx (ω) (hw : ω ∉ E) : ω ∈ V ↔ ω ∈ U := by
    have hh := rpow_pos_of_pos (not_not.mp hw) ρ
    simp only [V, U, mem_ofPred_eq, move, ← le_div_iff₀' hh]
    exact not_lt.symm.trans ((not_congr
      (Coexistence.decision hv D Xs b d (n, ω) (t / (L (n, ω))^ρ)).1).symm.trans not_lt)
  have h₁ : U ⊆ V ∪ E := fun ω hw => or_iff_not_imp_right.mpr fun he => (hx ω he).mpr hw
  have h₂ : V ⊆ U ∪ E := fun ω hw => or_iff_not_imp_right.mpr fun he => (hx ω he).mp hw
  have hr' : |P.real U - P.real V| ≤ ε/2 := by
    have hh : P.real E ≤ ε/2 := hl
    rw [abs_le]
    exact ⟨by linarith [(measureReal_mono (μ := P) h₂).trans (measureReal_union_le _ _)],
      by linarith [(measureReal_mono (μ := P) h₁).trans (measureReal_union_le _ _)]⟩
  exact (abs_sub_le _ (P.real V) _).trans_lt
    ((add_lt_add_of_le_of_lt hr' (hn t)).trans_eq (add_halves ε))

end Pricing
end Rati.SLT.Phase.Basin.Mixed

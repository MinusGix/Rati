/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.MixedOrder
import RatiSLT.Analytic.AnnealedFace

/-!
# Exact log orders for competing empirical evidence

Test any real log precision ρ, with arbitrary signed contrasts,
different multiplicities and a possibly data-dependent temperature.
The scaled sum is tight iff all pairs of strictly smaller order cancel.
The tied terms give the full limit. If their sum vanishes too, the
scaled answer tends to zero. There is no generic-position condition at an order tie.
-/

noncomputable section
namespace Rati.SLT.Phase.Basin.Mixed

open MeasureTheory ProbabilityTheory Filter Topology Real Set SingularLearningTheory Function

variable {X I Ω : Type*} [MeasurableSpace X] [Fintype I]
  {q : Measure X} {D : I → Basin q} {A : ∀ i, (D i).Atlas}
  {c : I → ℝ} {g : I → ℕ} {a w ρ σ : ℝ} {Xs : ℕ → Ω → X} {b : ℕ × Ω → ℝ}

local notation "L" => logTime b

/-- Weights normalized at their pole, with g extra inverse-log
powers. They include the local empirical likelihood fluctuation. -/
def signed (D : I → Basin q) (Xs : ℕ → Ω → X) (b : ℕ × Ω → ℝ)
    (c : I → ℝ) (g : I → ℕ) (x : ℕ × Ω) :=
  ∑ i, c i * (1/logTime b x)^(g i) * (D i).normalized Xs b x

/-- First surviving order in a given temperature regime. -/
structure First (A : ∀ i, (D i).Atlas) (c : I → ℝ) (g : I → ℕ) (a ρ : ℝ) : Prop where
  below : Below A c g a ρ
  visible : ∃ j r : ℕ, a * j + r = ρ ∧ ¬ Vanishes A c g j r

theorem First.le (h : First A c g a ρ) (hs : Below A c g a σ) : σ ≤ ρ := by
  obtain ⟨j, r, he, hv⟩ := h.visible
  exact le_of_not_gt fun h' => hv (hs j r (he.trans_lt h'))

theorem First.unique (h : First A c g a ρ) (h' : First A c g a σ) : ρ = σ :=
  le_antisymm (h'.le h.below) (h.le h'.below)

variable [IsProbabilityMeasure q]

theorem vanishes_outside {r : ℕ} (hr : width D g ≤ r) (j : ℕ) : Vanishes A c g j r :=
  ⟨univ, univ_mem, fun _ _ _ _ => outside _ _ _ hr j _⟩

/-- There always is a first obstruction if the target precision fails.
Only a finite rectangle of indices must be tested. -/
theorem first_below (ha : 0 < a) (hn : ¬ Below A c g a ρ) :
    ∃ σ < ρ, First A c g a σ := by
  classical
  let f (p : ℕ × ℕ) := a * p.1 + p.2
  let S := ((Finset.range (depth a ρ + 1)) ×ˢ (Finset.range (width D g))).filter
    (fun p => f p < ρ ∧ ¬ Vanishes A c g p.1 p.2)
  have hem (j r : ℕ) (he : a * j + r < ρ) (hv : ¬ Vanishes A c g j r) : (j,r) ∈ S := by
    have hh : r < width D g := lt_of_not_ge fun h => hv (vanishes_outside h j)
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨contains _ _ ha he.le, Finset.mem_range.mpr hh⟩, he, hv⟩
  unfold Below at hn
  push Not at hn
  obtain ⟨j, r, he, hv⟩ := hn
  obtain ⟨p, hp, hmin⟩ := Finset.exists_min_image S f ⟨_, hem j r he hv⟩
  obtain ⟨_, hl, h⟩ := Finset.mem_filter.mp hp
  refine ⟨f p, hl, ?_, p.1, p.2, rfl, h⟩
  intro j r hr
  by_contra hj
  exact hr.not_ge (hmin _ (hem j r (hr.trans hl) hj))

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : Measure (ChartSpace A)} [IsProbabilityMeasure μ]
  (h : ChartLaw A Xs P μ) (hiid : IsIIDSample q Xs P)
  (hb : LogWindow (inProbability P) b a w)

include h hiid

/-- A vanishing term can be deleted before rescaling. -/
theorem exact_entry {j r : ℕ} (hv : Vanishes A c g j r) :
    ∀ᶠ x in inProbability P, entry A c g j r (fields A Xs x.1 x.2) = 0 :=
  eventually_of_ae (.of_forall (h.fields_mem hiid ((chartCover A).closed_preimage
    (regular_entry A c g j r) (isClosed_singleton (x := (0:ℝ))))
    ((vanishes_iff h hiid j r).mp hv)))

theorem tight_band (c : I → ℝ) (g : I → ℕ) (a w ρ : ℝ) :
    Tight P (fun x => band A c g a w ρ (fields A Xs x.1 x.2)) :=
  Tight.of_law (Z := band A c g a w ρ) (h.map_regular hiid (regular_band A c g a w ρ))

omit h hiid [Fintype I] [IsProbabilityMeasure q] in
theorem tight_sum {J : Type*} (s : Finset J) (u : J → ℕ × Ω → ℝ)
    (ht : ∀ j, Tight P (u j)) : Tight P (fun x => ∑ j ∈ s, u j x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Tight.bounded (K := 0) (.of_forall fun _ => by simp)
  | @insert i s hi ih => simpa only [Finset.sum_insert hi] using (ht i).add ih

section Control

variable {U : ℕ × Ω → ℝ} (hU : LogControl P b a U)

include hU

theorem tight_curve (c : I → ℝ) (g : I → ℕ) (ρ : ℝ) :
    Tight P (fun x => band A c g a (U x) ρ (fields A Xs x.1 x.2)) := by
  unfold band
  refine tight_sum (Finset.range (depth a ρ + 1)) (fun j x => ∑ r ∈ Finset.range (width D g),
    (if a * j + r = ρ then U x ^ j else 0) * entry A c g j r (fields A Xs x.1 x.2)) ?_
  intro j
  refine tight_sum (Finset.range (width D g)) (fun r x =>
    (if a * j + r = ρ then U x ^ j else 0) * entry A c g j r (fields A Xs x.1 x.2)) ?_
  intro r
  refine Tight.mul ?_ (Tight.of_law (Z := entry A c g j r)
    (h.map_regular hiid (regular_entry A c g j r)))
  split_ifs
  · exact hU.tight.pow j
  · exact Tight.bounded (K := 0) (.of_forall fun _ => by simp)

/-- One scaled monomial with its signed empirical coefficient. -/
theorem track_term (hv : Below A c g a ρ) (j r : ℕ) :
    Tendsto (fun x => (L x)^ρ * ((√(b x))^j * (1/L x)^r *
      entry A c g j r (fields A Xs x.1 x.2)) -
      (if a * j + r = ρ then U x ^ j else 0) * entry A c g j r (fields A Xs x.1 x.2))
      (inProbability P) (𝓝 0) := by
  by_cases hj : a * j + r < ρ
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [exact_entry h hiid (hv j r hj)] with x hx
    rw [hx, mul_zero, mul_zero, mul_zero, sub_zero]
  have hd : Tendsto (fun x => (L x)^ρ * ((√(b x))^j * (1/L x)^r) -
      (if a * j + r = ρ then U x ^ j else 0)) (inProbability P) (𝓝 0) := by
    split_ifs with he
    · exact hU.coefficient j r he.symm
    · simpa only [sub_zero] using hU.negligible j r (lt_of_le_of_ne (le_of_not_gt hj) (Ne.symm he))
  have hh : Tight P (fun x => entry A c g j r (fields A Xs x.1 x.2)) :=
    Tight.of_law (Z := entry A c g j r) (h.map_regular hiid (regular_entry A c g j r))
  exact (hh.mul_vanishing hd).congr' (.of_forall fun _ => by ring)

omit h in
/-- Truncation before discarding terms of lower or higher order.
This is useful for taking small differences of the normalized weights. -/
theorem series_error (c : I → ℝ) (g : I → ℕ) (ρ : ℝ) :
    Tendsto (fun x => (L x)^ρ * (signed D Xs b c g x -
      ∑ i, c i * (1/L x)^(g i) * (A i).jointSeries (depth a ρ)
        (fields A Xs x.1 x.2 i) (√(b x)) (1/L x))) (inProbability P) (𝓝 0) := by
  have ht (i : I) := ((A i).controlled_poles hiid hU (next _ ρ hU.order)).mul
    ((tendsto_const_nhds (x := c i)).mul
      ((tendsto_const_nhds (x := (1:ℝ))).div_atTop hU.top |>.pow (g i)))
  have hh := tendsto_finsetSum Finset.univ (fun i _ => ht i)
  simp only [zero_mul, Finset.sum_const_zero] at hh
  refine hh.congr' ?_
  filter_upwards [] with x
  rw [signed, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold fields
  ring

/-- An expansion at any real log order. In particular, the temperature
must converge at its own scale only. No higher-order expansion of the
temperature is needed because cancellation holds term by term. -/
theorem track_adaptive (hv : Below A c g a ρ) :
    Tendsto (fun x => (L x)^ρ * signed D Xs b c g x -
      band A c g a (U x) ρ (fields A Xs x.1 x.2)) (inProbability P) (𝓝 0) := by
  have ht := tendsto_finsetSum (Finset.range (depth a ρ + 1)) (fun j _ =>
    tendsto_finsetSum (Finset.range (width D g)) fun r _ => track_term h hiid hU hv j r)
  simp only [Finset.sum_const_zero, Finset.sum_sub_distrib, ← Finset.mul_sum] at ht
  have hh := (series_error (A := A) hiid hU c g ρ).add ht
  rw [add_zero] at hh
  refine hh.congr' ?_
  filter_upwards [] with x
  rw [joint, mul_sub, band, sub_add_sub_cancel]

end Control

include hb

theorem track (hv : Below A c g a ρ) :
    Tendsto (fun x => (L x)^ρ * signed D Xs b c g x -
      band A c g a w ρ (fields A Xs x.1 x.2)) (inProbability P) (𝓝 0) :=
  track_adaptive h hiid hb.control hv

omit h hiid hb [Fintype I] [IsProbabilityMeasure q] in
theorem decrease {F : ℕ × Ω → ℝ} (ht : Tight P (fun x => (L x) ^ ρ * F x))
    (hl : Tendsto L (inProbability P) atTop) (hs : σ < ρ) :
    Tendsto (fun x => (L x)^σ * F x) (inProbability P) (𝓝 0) := by
  refine (ht.mul_vanishing ((tendsto_rpow_neg_atTop (sub_pos.mpr hs)).comp hl)).congr' ?_
  filter_upwards [hl.eventually_gt_atTop 0] with x hx
  rw [comp_apply, mul_right_comm, ← rpow_add hx]
  ring_nf

/-- Exact test, including arbitrary noninteger log precisions. -/
theorem tight_iff :
    Tight P (fun x => (L x)^ρ * signed D Xs b c g x) ↔ Below A c g a ρ := by
  constructor
  · intro ht
    by_contra hn
    obtain ⟨σ, hs, hv⟩ := first_below hb.order hn
    have hz := (decrease ht hb.top hs).sub (track h hiid hb hv.below)
    simp only [sub_sub_cancel, sub_zero] at hz
    have hd := Blocks.deterministic (h.map_regular hiid (regular_band A c g a w σ)) 0
    obtain ⟨j, r, he, hh⟩ := hv.visible
    exact hh ((band_zero h hiid hb.order hb.weight).mp (hd.mp hz) j r he)
  intro hv
  exact ((Tight.of_tendsto_zero (track h hiid hb hv)).add
    (tight_band h hiid c g a w ρ)).congr (.of_forall fun _ => sub_add_cancel _ _)

/-- Vanishing on the target scale requires the tests at equality too. -/
theorem small_iff :
    Tendsto (fun x => (L x)^ρ * signed D Xs b c g x) (inProbability P) (𝓝 0) ↔
      ∀ j r : ℕ, a * j + r ≤ ρ → Vanishes A c g j r := by
  have hd := (Blocks.deterministic (h.map_regular hiid (regular_band A c g a w ρ)) 0).trans
    (band_zero h hiid hb.order hb.weight)
  constructor
  · intro ht j r he
    have hv := (tight_iff h hiid hb).mp (Tight.of_tendsto_zero ht)
    rcases he.eq_or_lt with he | he
    · apply hd.mp _ j r he
      simpa only [sub_sub_cancel, sub_zero, comp_apply] using ht.sub (track h hiid hb hv)
    exact hv j r he
  intro hv
  have ht := hd.mpr (fun j r he => hv j r he.le)
  simpa only [sub_add_cancel, zero_add, comp_apply] using
    (track h hiid hb (c := c) (g := g) (ρ := ρ) fun j r he => hv j r he.le).add ht

omit h hiid hb [Fintype I] [IsProbabilityMeasure q] in
theorem bounded {F : ℕ × Ω → ℝ} {d : ℝ} (ht : Tendsto F (inProbability P) (𝓝 d)) :
    Tight P F :=
  Tight.bounded (ht.abs.eventually_le_const (lt_add_one _))

theorem deterministic_iff (d : ℝ) :
    Tendsto (fun x => (L x)^ρ * signed D Xs b c g x) (inProbability P) (𝓝 d) ↔
      Below A c g a ρ ∧ band A c g a w ρ 0 = d ∧ ¬ Random A c g a ρ := by
  have hd := (Blocks.deterministic (h.map_regular hiid (regular_band A c g a w ρ)) d).trans
    (band_constant h hiid hb.order hb.weight)
  constructor
  · intro ht
    have hv := (tight_iff h hiid hb).mp (bounded ht)
    refine ⟨hv, hd.mp ?_⟩
    simpa only [sub_sub_cancel, sub_zero, comp_apply] using ht.sub (track h hiid hb hv)
  rintro ⟨hv, he⟩
  simpa only [sub_add_cancel, zero_add, comp_apply] using
    (track h hiid hb hv).add (hd.mpr he)

/-- A different resolution cannot change any test of the order,
including at a temperature tie. -/
theorem below_intrinsic {A' : ∀ i, (D i).Atlas} :
    Below A c g a ρ ↔ Below A' c g a ρ := by
  obtain ⟨μ', _, h'⟩ := chart_law A' hiid
  exact (tight_iff h hiid hb).symm.trans (tight_iff h' hiid hb)

variable (hm : ∀ n, AEMeasurable (fun ω => b (n, ω)) P)

include hm

omit h hb [Fintype I] [IsProbabilityMeasure q] [IsProbabilityMeasure P] in
theorem normalized_measurable (B : Basin q) (n : ℕ) :
    AEMeasurable (fun ω => B.normalized Xs b (n, ω)) P := by
  have he := adaptive_energy_measurable B.standing.measurable
    (B.prior.continuousOn.integrableOn_compact B.standing.compact) hiid (hm n) n
  have hv : AEMeasurable (fun ω => B.relative (b (n, ω)) Xs (n, ω)) P := by
    refine (((hm n).mul (((B.measurable_fit hiid n).aemeasurable (μ := P)).const_mul
      (n:ℝ))).sub he).exp.congr ?_
    filter_upwards [B.ae_valid hiid] with ω hω
    change exp (b (n, ω) * (n * B.fit Xs (n, ω)) - B.energy (b (n, ω)) Xs (n, ω)) = _
    rw [(hω n).energy_identity, sub_sub_cancel, exp_log ((hω n).positive _)]
  have hl : Measurable (laplaceScale B.lam B.m) := by unfold laplaceScale; fun_prop
  exact hv.div (hl.comp_aemeasurable ((hm n).const_mul n))

omit h hb [IsProbabilityMeasure q] [IsProbabilityMeasure P] in
theorem measurable (D : I → Basin q) (c : I → ℝ) (g : I → ℕ) (ρ : ℝ) (n : ℕ) :
    AEMeasurable (fun ω => (L (n, ω))^ρ * signed D Xs b c g (n, ω)) P := by
  have hl : AEMeasurable (fun ω => L (n, ω)) P := ((hm n).const_mul (n:ℝ)).log
  refine (hl.pow_const ρ).mul (Finset.aemeasurable_fun_sum _ fun i _ => ?_)
  exact (((aemeasurable_const.div hl).pow_const (g i)).const_mul (c i)).mul
    (normalized_measurable hiid hm (D i) n)

theorem law (hv : Below A c g a ρ) :
    TendstoInDistribution (fun n ω => (L (n, ω))^ρ * signed D Xs b c g (n, ω)) atTop
      (band A c g a w ρ) (fun _ => P) μ :=
  tendstoInDistribution_of_tendstoInMeasure_sub _ _
    (h.map_regular hiid (regular_band _ _ _ _ _ _))
    (tendsto_inProbability_iff.mp (track h hiid hb hv)) (measurable hiid hm _ _ _ _)

theorem uniform (hv : Below A c g a ρ) (hr : Random A c g a ρ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ y, |P.real {ω | (L (n, ω))^ρ * signed D Xs b c g (n, ω) ≤ y} -
      cdf (μ.map (band A c g a w ρ)) y| < ε :=
  Coexistence.uniform_cdf (law h hiid hb hm hv)
    (fun y => (density_iff h hiid hb.order hb.weight).mpr hr (measure_singleton y)) hε

omit hb hm in
theorem nonzero (ha : 0 < a) (hw : 0 < w) (hf : First A c g a ρ) :
    ∀ᵐ z ∂μ, band A c g a w ρ z ≠ 0 := by
  by_cases hr : Random A c g a ρ
  · have hd := (density_iff h hiid ha hw (c := c) (g := g) (ρ := ρ)).mpr hr
    have ht := hd (measure_singleton (0 : ℝ))
    rw [Measure.map_apply_of_aemeasurable
      (h.map_regular hiid (regular_band A c g a w ρ)).aemeasurable_limit
      (measurableSet_singleton _)] at ht
    simpa only [ae_iff, mem_preimage, mem_singleton_iff, not_not, Set.preimage, Ne] using ht
  have he := (band_constant h hiid ha hw (c := c) (g := g) (ρ := ρ)).mpr
    ⟨rfl, hr⟩
  have hn : band A c g a w ρ 0 ≠ 0 := by
    intro hz
    rw [hz] at he
    obtain ⟨j, r, hr, hv⟩ := hf.visible
    exact hv ((band_zero h hiid ha hw).mp he j r hr)
  exact he.mono fun _ hz => hz.trans_ne hn

omit h hiid hm [Fintype I] [IsProbabilityMeasure q] in
/-- One observed magnitude identifies the exponent, without knowing
the stochastic coefficient. -/
theorem order_of_law {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'}
    [IsProbabilityMeasure Q] {Z : Ω' → ℝ} {F : ℕ × Ω → ℝ}
    (ht : TendstoInDistribution (fun n ω => (L (n, ω)) ^ ρ * F (n, ω)) atTop Z
      (fun _ => P) Q) (hz : ∀ᵐ z ∂Q, Z z ≠ 0) :
    Tendsto (fun x => -log |F x| / log (L x)) (inProbability P) (𝓝 ρ) := by
  obtain ⟨hp, hd⟩ := Panel.positive_law (u := fun x => |(L x)^ρ * F x|)
    (ht.continuous_comp (g := fun u : ℝ => |u|) continuous_abs)
    (hz.mono fun _ he => abs_pos.mpr he)
  have hs := (tendsto_log_atTop.comp hb.top).inv_tendsto_atTop
  have he := (hd.mul_vanishing hs).const_sub ρ
  rw [sub_zero] at he
  refine he.congr' ?_
  filter_upwards [hp, hb.top.eventually_gt_atTop 1] with x hx hl
  have hv := zero_lt_one.trans hl
  have hv' := rpow_pos_of_pos hv ρ
  have hm : F x ≠ 0 := right_ne_zero_of_mul (abs_pos.mp hx)
  have := log_pos hl
  rw [abs_mul, abs_of_pos hv', log_mul hv'.ne' (abs_ne_zero.mpr hm), log_rpow hv,
    Pi.inv_apply, comp_apply]
  field_simp
  ring

theorem order_limit (hf : First A c g a ρ) :
    Tendsto (fun x => -log |signed D Xs b c g x| / log (L x))
      (inProbability P) (𝓝 ρ) :=
  order_of_law hb (F := signed D Xs b c g) (law h hiid hb hm hf.below)
    (nonzero h hiid hb.order hb.weight hf)

/-- Above a first order the magnitudes escape every bounded interval. -/
theorem escape (hf : First A c g a ρ) (hs : ρ < σ) :
    Tendsto (fun x => |(L x)^σ * signed D Xs b c g x|) (inProbability P) atTop := by
  have ht := (law h hiid hb hm hf.below).continuous_comp (g := fun u : ℝ => |u|) continuous_abs
  have hz := (nonzero h hiid hb.order hb.weight hf).mono fun _ he => abs_pos.mpr he
  have hh : Tendsto (fun x => (L x)^(σ-ρ)) (inProbability P) atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hs)).comp hb.top
  have he := (Panel.amplifies_iff_law
    (u := fun x => |(L x)^ρ * signed D Xs b c g x|) ht hz
    (hh.eventually_ge_atTop 0)).mpr hh
  refine he.congr' ?_
  filter_upwards [hb.top.eventually_gt_atTop 0] with x hx
  rw [← abs_of_pos (rpow_pos_of_pos hx (σ-ρ)), ← abs_mul, ← mul_assoc,
    ← rpow_add hx, sub_add_cancel]

end Rati.SLT.Phase.Basin.Mixed

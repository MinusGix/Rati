/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.MixedPosterior

/-!
# Fixed priors along a continuum of temperatures

At β = w²/(log n)^(2a), the response at any specified precision ρ
is a random polynomial in w. We track it uniformly on compact
positive intervals. Its coefficients are functions of the same
empirical fields at *all* temperatures. Both the polynomial and
the rescaled posterior use log n as the common time coordinate.

The uniformity argument permits arbitrary choices of w in the
interval as functions of the data, including nonmeasurable choices.
This is useful for root events and maxima of the empirical curve.
-/

noncomputable section
namespace Rati.SLT.Phase.Basin.Mixed.Axis

open MeasureTheory ProbabilityTheory Filter Topology Real Set SingularLearningTheory Function
open Pricing

variable {Ω : Type*} {a l r ρ w : ℝ}

/-- Parameterize the square root of the inverse temperature. -/
def power (a w : ℝ) (n : ℕ) := (w / (log n)^a)^2

theorem wbic (n : ℕ) (w : ℝ) (hn : 1 < n) :
    power (1/2) w n = w^2 / log n := by
  rw [power, div_pow, ← sqrt_eq_rpow, sq_sqrt (log_pos (by exact_mod_cast hn)).le]

theorem power_strict (a : ℝ) {n : ℕ} (hn : 1 < n) :
    StrictMonoOn (fun w => power a w n) (Ici 0) := by
  intro x hx y _ h
  have hp := rpow_pos_of_pos (log_pos (show 1 < (n:ℝ) by exact_mod_cast hn)) a
  exact pow_lt_pow_left₀ ((div_lt_div_iff_of_pos_right hp).mpr h)
    (div_nonneg hx hp.le) (by decide)

def schedule (a : ℝ) (U : ℕ × Ω → ℝ) (x : ℕ × Ω) := power a (U x) x.1

/-- A choice witnessing a violation need not be measurable. -/
theorem uniform_of_adaptive {α J : Type*} {f : Filter α} {s : Set J}
    (hs : s.Nonempty) {p : α → J → Prop}
    (h : ∀ u : α → J, (∀ x, u x ∈ s) → ∀ᶠ x in f, p x (u x)) :
    ∀ᶠ x in f, ∀ t ∈ s, p x t := by
  classical
  have he (x : α) : ∃ t ∈ s, p x t → ∀ v ∈ s, p x v := by
    by_cases hh : ∀ v ∈ s, p x v
    · exact ⟨hs.choose, hs.choose_spec, fun _ => hh⟩
    push Not at hh
    obtain ⟨t, ht, he⟩ := hh
    exact ⟨t, ht, fun ht' => (he ht').elim⟩
  choose u hu hv using he
  exact (h u hu).mono hv

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {U : ℕ × Ω → ℝ}

theorem ratio (ha : 0 < a) (hl : 0 < l) (hu : ∀ x, U x ∈ Icc l r) :
    LogControl P (schedule a U) a U ∧
    Tendsto (fun x => logTime (schedule a U) x / log x.1) (inProbability P) (𝓝 1) := by
  let ell (x : ℕ × Ω) := log x.1
  let b := schedule a U
  have hp (x) : 0 < U x := hl.trans_le (hu x).1
  have ht : Tight P U := Tight.bounded (K := r) (.of_forall fun x => by
    rw [abs_of_pos (hp x)]; exact (hu x).2)
  have he : Tendsto ell (inProbability P) atTop := Profile.log_top.comp horizon
  have hn := (tendsto_natCast_atTop_atTop.comp (horizon (P := P))).eventually_gt_atTop (0:ℝ)
  have hlog : Tendsto (fun x => log (U x) / ell x) (inProbability P) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      ((tendsto_const_nhds (x := log l)).div_atTop he)
      ((tendsto_const_nhds (x := log r)).div_atTop he) ?_ ?_
    · filter_upwards [he.eventually_gt_atTop 0] with x hx
      exact div_le_div_of_nonneg_right (log_le_log hl (hu x).1) hx.le
    filter_upwards [he.eventually_gt_atTop 0] with x hx
    exact div_le_div_of_nonneg_right (log_le_log (hp x) (hu x).2) hx.le
  have hr : Tendsto (fun x => logTime b x / ell x) (inProbability P) (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1:ℝ))).add
      ((hlog.sub ((Profile.log_div.comp he).const_mul a)).const_mul 2)
    rw [mul_zero, sub_zero, mul_zero, add_zero] at h
    refine h.congr' ?_
    filter_upwards [hn, he.eventually_gt_atTop 0] with x hn' hx
    change 0 < (x.1:ℝ) at hn'
    have hv := rpow_pos_of_pos hx a
    change 1 + 2 * (log (U x) / ell x - a * (log (ell x) / ell x)) =
      log (x.1 * (U x / (ell x)^a)^2) / ell x
    rw [log_mul hn'.ne' (pow_ne_zero _ (div_pos (hp x) hv).ne'), log_pow,
      log_div (hp x).ne' hv.ne', log_rpow hx, Nat.cast_ofNat]
    change _ = (ell x + _) / ell x
    field_simp
  have hs : Tendsto (fun x => x.1 * b x) (inProbability P) atTop := by
    refine tendsto_atTop_mono' _ ?_ (hr.pos_mul_atTop one_pos he)
    filter_upwards [he.eventually_gt_atTop 0] with x hx
    rw [div_mul_cancel₀ _ hx.ne']
    exact log_le_self (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
  have hz : Tendsto b (inProbability P) (𝓝 0) := by
    have h := (ht.mul_vanishing ((tendsto_rpow_atTop ha).comp he).inv_tendsto_atTop).pow 2
    change Tendsto (fun x => (U x / (ell x)^a)^2) _ _
    simpa only [Pi.inv_apply, comp_apply, ← div_eq_mul_inv, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow] using h
  refine ⟨⟨ha, MomentWindow.linear hz hs, ht, ?_⟩, hr⟩
  have h := (hr.rpow_const (p := a) (.inl one_ne_zero)).sub_const 1
  rw [one_rpow, sub_self] at h
  refine (ht.mul_vanishing h).congr' ?_
  filter_upwards [he.eventually_gt_atTop 0, hs.eventually_gt_atTop 1] with x hx htx
  have hv : 0 < logTime b x := log_pos htx
  change U x * ((logTime b x / ell x)^a - 1) =
    √((U x / (ell x)^a)^2) * (logTime b x)^a - U x
  rw [div_rpow hv.le hx.le, sqrt_sq (div_pos (hp x) (rpow_pos_of_pos hx a)).le]
  ring

variable {X I : Type*} [MeasurableSpace X] [Fintype I] [Nonempty I]
  {q : Measure X} {D : I → Basin q} {A : ∀ i, (D i).Atlas}
  {Xs : ℕ → Ω → X} {u v : I → ℝ} {y : ℝ} {j : I}

/-- Actual posterior readout at fixed priors proportional to exp(-v). -/
def reading (D : I → Basin q) (Xs : ℕ → Ω → X) (v u : I → ℝ)
    (a : ℝ) (x : ℕ × Ω) (w : ℝ) :=
  Coexistence.read u (Coexistence.empirical D Xs (schedule a (fun _ => w)) (fun _ => v) x.1 x.2)

omit [MeasurableSpace Ω] in
theorem continuous {x : ℕ × Ω} (hv : ∀ i, (D i).Valid Xs x) (v u : I → ℝ) (a : ℝ) :
    Continuous (reading D Xs v u a x) := by
  have hb : Continuous (fun w => power a w x.1) :=
    (continuous_id.div_const _).pow 2
  have hF : Continuous (fun w => energies D (power a w x.1) Xs x + v) :=
    (continuous_pi fun i => (hv i).energy_continuous.comp hb).add continuous_const
  have hp := ReadoutThreshold.continuous_posterior.comp hF
  exact continuous_finsetSum _ fun i _ =>
    continuous_const.mul ((continuous_apply i).comp hp)

variable [IsProbabilityMeasure q] {μ : Measure (ChartSpace A)} [IsProbabilityMeasure μ]
  (h : ChartLaw A Xs P μ) (hiid : IsIIDSample q Xs P)
  (hj : ∀ i, Ahead (D j) (D i)) (ha : 0 < a) (hr : 0 < ρ)

local notation "W" => active D j v
local notation "g" => delay D j

include h hiid hj ha hr

theorem adaptive (hc : Below A (Coexistence.contrast W u y) g a ρ)
    (hl : 0 < l) (hu : ∀ x, U x ∈ Icc l r) :
    Tendsto (fun x => (log x.1)^ρ * (reading D Xs v u a x (U x) - y) -
      response A W g 0 u y a (U x) ρ (fields A Xs x.1 x.2))
      (inProbability P) (𝓝 0) := by
  obtain ⟨hb, ht⟩ := ratio (P := P) ha hl hu
  have hp := Pricing.fixed hiid hb.basic j v hj ρ
  have hh := hp.readout_adaptive hiid hr h hb hc
  have hc' : Tight P (change D Xs (schedule a U) (fun _ => v) u y ρ) :=
    (hp.change_tight hiid hr hb.basic).mpr
      (((Tight.of_tendsto_zero (track_adaptive h hiid hb hc)).add
        (tight_curve h hiid hb (Coexistence.contrast W u y) g ρ)).congr
          (.of_forall fun _ => sub_add_cancel _ _))
  have he := ((ht.inv₀ one_ne_zero).rpow_const (p := ρ)
    (.inl (inv_ne_zero one_ne_zero))).sub_const 1
  rw [inv_one, one_rpow, sub_self] at he
  have hs := (hc'.mul_vanishing he).add hh
  rw [add_zero] at hs
  refine hs.congr' ?_
  filter_upwards [hb.top.eventually_gt_atTop 0,
    (Profile.log_top.comp (horizon (P := P))).eventually_gt_atTop 0] with x hx hn
  change 0 < log x.1 at hn
  rw [inv_div, div_rpow hn.le hx.le, mul_sub, mul_one, sub_add_sub_cancel, change,
    mul_right_comm, mul_div_cancel₀ _ (rpow_pos_of_pos hx _).ne']
  rfl

/-- One event controls all temperatures in a compact positive range at
the requested precision. There is no random choice of atlas or refit
when the temperature changes. -/
theorem uniform (hc : Below A (Coexistence.contrast W u y) g a ρ)
    (hl : 0 < l) (hlr : l ≤ r) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ x in inProbability P, ∀ w ∈ Icc l r,
      |(log x.1)^ρ * (reading D Xs v u a x w - y) -
        response A W g 0 u y a w ρ (fields A Xs x.1 x.2)| < ε := by
  refine uniform_of_adaptive (nonempty_Icc.mpr hlr) fun U hu => ?_
  simpa only [Real.dist_eq, sub_zero] using
    Metric.tendsto_nhds.mp (adaptive h hiid hj ha hr hc hl hu) ε he

omit h hiid hj ha hr

open scoped Classical in
/-- A version in the space of continuous paths. The fallback path is
used only off a common conull set for the entire experiment. -/
def path (D : I → Basin q) (Xs : ℕ → Ω → X) (v u : I → ℝ) (a y ρ l r : ℝ)
    (n : ℕ) (ω : Ω) : C(↥(Icc l r),ℝ) :=
  if hv : ∀ i, (D i).Valid Xs (n, ω) then
    ⟨fun w => (log n)^ρ * (reading D Xs v u a (n, ω) w - y),
      continuous_const.mul (((continuous hv v u a).comp continuous_subtype_val).sub
        continuous_const)⟩
  else 0

omit [MeasurableSpace Ω] [IsProbabilityMeasure q] in
theorem path_apply {n : ℕ} {ω : Ω} (hv : ∀ i, (D i).Valid Xs (n, ω))
    (v u : I → ℝ) (a y ρ : ℝ) (w : Icc l r) :
    path D Xs v u a y ρ l r n ω w =
      (log n)^ρ * (reading D Xs v u a (n, ω) w - y) := by
  rw [path, dite_eq_left hv]
  rfl

include hiid in
omit [IsProbabilityMeasure q] [IsProbabilityMeasure P] in
theorem measurable_path (D : I → Basin q) (v u : I → ℝ) (a y ρ l r : ℝ) (n : ℕ) :
    AEMeasurable (path D Xs v u a y ρ l r n) P := by
  apply NullMeasurable.aemeasurable
  change @Measurable (NullMeasurableSpace Ω P) _ _ _ (path D Xs v u a y ρ l r n)
  refine ContinuousMap.measurable_iff_eval.mpr fun w => ?_
  have he := Coexistence.Window.measurable (D := D) (b := schedule a (fun _ => (w:ℝ)))
    (d := fun _ => v) hiid (fun t => aemeasurable_const (b := power a w t))
    (fun _ _ => aemeasurable_const) n
  have hm := (((Coexistence.continuous_read u).measurable.comp_aemeasurable he).sub_const
    y).const_mul ((log n)^ρ)
  have hh : AEMeasurable (fun ω => path D Xs v u a y ρ l r n ω w) P := by
    refine hm.congr ?_
    filter_upwards [ae_all_iff.mpr fun i => (D i).ae_valid hiid] with ω hω
    exact (path_apply (fun i => hω i n) v u a y ρ w).symm
  exact hh.nullMeasurable.measurable'

omit [Nonempty I] in
private theorem response_continuous {T : Type*} [TopologicalSpace T]
    (p₀ : I → ℝ) (g₀ : I → ℕ) (u : I → ℝ) (a y ρ : ℝ)
    {z : T → ChartSpace A} {f : T → ℝ} (hf : Continuous f)
    (hz : ∀ j k, Continuous (fun t => entry A (Coexistence.contrast p₀ u y) g₀ j k (z t))) :
    Continuous (fun t => response A p₀ g₀ 0 u y a (f t) ρ (z t)) := by
  let b (j k : ℕ) (t : T) := (if a * j + k = ρ then f t ^ j else 0) *
    entry A (Coexistence.contrast p₀ u y) g₀ j k (z t)
  have h₁ (j k) : Continuous (b j k) := by
    unfold b
    split_ifs
    · exact (hf.pow _).mul (hz j k)
    · exact continuous_const.mul (hz j k)
  have h₂ (j : ℕ) := continuous_finsetSum (f := b j) (Finset.range (width D g₀))
    (fun k _ => h₁ j k)
  have h₃ := continuous_finsetSum (Finset.range (depth a ρ + 1)) fun j _ => h₂ j
  exact (h₃.add continuous_const).div_const _

/-- The limit polynomial, as a continuous function of temperature
with coefficients on the common Gaussian space. -/
def curve (A : ∀ i, (D i).Atlas) (p₀ : I → ℝ) (g₀ : I → ℕ) (u : I → ℝ)
    (a y ρ l r : ℝ) (z : ChartSpace A) : C(↥(Icc l r),ℝ) where
  toFun w := response A p₀ g₀ 0 u y a w ρ z
  continuous_toFun := response_continuous (z := fun _ => z) p₀ g₀ u a y ρ
    continuous_subtype_val (fun _ _ => continuous_const)

omit [Nonempty I] in
theorem regular_curve (p₀ : I → ℝ) (g₀ : I → ℕ) (u : I → ℝ) (a y ρ l r : ℝ) :
    (chartCover A).Regular (curve A p₀ g₀ u a y ρ l r) := by
  intro m
  apply continuousOn_iff_continuous_domRestrict.mpr
  apply ContinuousMap.continuous_of_continuous_uncurry
  let T := ↥((chartCover A).part m) × ↥(Icc l r)
  change Continuous (fun x : T => response A p₀ g₀ 0 u y a x.2 ρ x.1)
  exact response_continuous (A := A) (T := T) (z := fun x => x.1.val) (f := fun x => x.2.val)
    p₀ g₀ u a y ρ
    (continuous_subtype_val.comp continuous_snd) fun j k =>
      (regular_entry A (Coexistence.contrast p₀ u y) g₀ j k m).comp_continuous
        (continuous_subtype_val.comp continuous_fst) fun x => x.1.property

include h hiid hj ha hr

/-- Functional central limit theorem for the rescaled posterior
readout, in the uniform topology. In particular, every continuous
functional of the entire temperature path converges in law. -/
theorem functional_limit (hc : Below A (Coexistence.contrast W u y) g a ρ)
    (hl : 0 < l) (hlr : l ≤ r) :
    TendstoInDistribution (path D Xs v u a y ρ l r) atTop
      (curve A W g u a y ρ l r) (fun _ => P) μ := by
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _
    (h.map_regular hiid (regular_curve W g u a y ρ l r)) ?_
    (measurable_path hiid _ _ _ _ _ _ _ _)
  refine (tendsto_inProbability_iff (f := fun x : ℕ × Ω =>
    path D Xs v u a y ρ l r x.1 x.2 - curve A W g u a y ρ l r
      (fields A Xs x.1 x.2)) (a := 0)).mp (Metric.tendsto_nhds.mpr fun ε he => ?_)
  filter_upwards [uniform h hiid hj ha hr hc hl hlr he, Coexistence.Balance.valid hiid D]
    with x hx hv
  rw [dist_zero_right, ← dist_eq_norm]
  apply (ContinuousMap.dist_lt_iff he).mpr
  intro w
  rw [path_apply hv, Real.dist_eq]
  exact hx w w.property

omit h hiid hj ha hr

/-- Closed event of contact with zero on the interval. -/
def hits (l r : ℝ) : Set C(↥(Icc l r),ℝ) := {F | ∃ w, F w = 0}

/-- Open event of assuming both signs on the interval. -/
def switches (l r : ℝ) : Set C(↥(Icc l r),ℝ) :=
  {F | (∃ w, F w < 0) ∧ (∃ w, 0 < F w)}

theorem closed_hits (l r : ℝ) : IsClosed (hits l r) := by
  let S := {x : C(↥(Icc l r),ℝ) × ↥(Icc l r) | x.1 x.2 = 0}
  have he : hits l r = Prod.fst '' S := by
    ext F
    constructor
    · rintro ⟨w, hw⟩
      exact ⟨(F, w), hw, rfl⟩
    · rintro ⟨⟨G, w⟩, hw, rfl⟩
      exact ⟨w, hw⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace _ (isClosed_eq continuous_eval continuous_const)

theorem open_switches (l r : ℝ) : IsOpen (switches l r) := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro F ⟨⟨w, hw⟩, ⟨t, ht⟩⟩
  filter_upwards [((continuous_eval_const w).tendsto F).eventually_lt_const hw,
    ((continuous_eval_const t).tendsto F).eventually_const_lt ht] with G hw' ht'
  exact ⟨⟨w, hw'⟩, t, ht'⟩

theorem switches_subset (l r : ℝ) : switches l r ⊆ hits l r := by
  let : PreconnectedSpace ↥(Icc l r) := isPreconnected_iff_preconnectedSpace.mp
    isPreconnected_Icc
  rintro F ⟨⟨w, hw⟩, ⟨t, ht⟩⟩
  obtain ⟨v, _, hv⟩ := isPreconnected_univ.intermediate_value (mem_univ w)
    (mem_univ t) F.continuous.continuousOn (show 0 ∈ Icc (F w) (F t) from ⟨hw.le, ht.le⟩)
  exact ⟨v, hv⟩

section Sandwich

variable {T Z : Type*} [MeasurableSpace T] [MetricSpace T] [BorelSpace T]
  [MeasurableSpace Z] {Q : Measure Z} [IsProbabilityMeasure Q]

theorem event_limit {F : ℕ → Ω → T} {G : Z → T}
    (ht : TendstoInDistribution F atTop G (fun _ => P) Q) {S : Set T}
    (hm : MeasurableSet S) (hs : Q.map G (frontier S) = 0) :
    Tendsto (fun n => P.real (F n ⁻¹' S)) atTop (𝓝 (Q.real (G ⁻¹' S))) := by
  have hh := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' ht.tendsto
    (E := S) hs
  change Tendsto (fun n => P.map (F n) S) atTop (𝓝 (Q.map G S)) at hh
  simp only [Measure.map_apply_of_aemeasurable ht.aemeasurable_limit hm,
    Measure.map_apply_of_aemeasurable (ht.forall_aemeasurable _) hm] at hh
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hh

end Sandwich

include h hiid hj ha hr in
/-- On the empirical side the event can be any convention between a
strict switch and an exact tie. If the limiting polynomial almost surely
does not touch zero without changing sign, the conventions agree. -/
theorem crossing_limit (hc : Below A (Coexistence.contrast W u y) g a ρ)
    (hl : 0 < l) (hlr : l ≤ r)
    (he : ∀ᵐ z ∂μ, curve A W g u a y ρ l r z ∈ hits l r →
      curve A W g u a y ρ l r z ∈ switches l r) (E : ℕ → Set Ω)
    (hs : ∀ᶠ x in inProbability P,
      ((∃ w ∈ Icc l r, reading D Xs v u a x w < y) ∧
        (∃ w ∈ Icc l r, y < reading D Xs v u a x w) → x.2 ∈ E x.1) ∧
      (x.2 ∈ E x.1 → ∃ w ∈ Icc l r, reading D Xs v u a x w = y)) :
    Tendsto (fun n => P.real (E n)) atTop
      (𝓝 (μ.real (curve A W g u a y ρ l r ⁻¹' switches l r))) := by
  let F := path D Xs v u a y ρ l r
  let G := curve A W g u a y ρ l r
  have ht := functional_limit h hiid hj ha hr hc hl hlr
  have hu : μ.map G (hits l r \ switches l r) = 0 := by
    rw [Measure.map_apply_of_aemeasurable ht.aemeasurable_limit
      ((closed_hits l r).measurableSet.diff (open_switches l r).measurableSet)]
    refine measure_mono_null ?_ (ae_iff.mp he)
    exact fun _ hz ht' => hz.2 (ht' hz.1)
  have hv : μ.map G (frontier (switches l r)) = 0 := by
    rw [(open_switches l r).frontier_eq]
    exact measure_mono_null (sdiff_subset_sdiff (closure_minimal (switches_subset l r)
      (closed_hits l r)) Subset.rfl) hu
  refine Contact.probability_transfer (U := fun n => F n ⁻¹' switches l r) ?_
    (event_limit ht (open_switches l r).measurableSet hv)
  have hh : ∀ᶠ x in inProbability P, F x.1 x.2 ∈ hits l r → F x.1 x.2 ∈ switches l r := by
    have hw := event_limit ht ((closed_hits l r).measurableSet.diff
      (open_switches l r).measurableSet) (show μ.map G
        (frontier (hits l r \ switches l r)) = 0 from by
          apply measure_mono_null _ hu
          have hd := (closed_hits l r).sdiff (open_switches l r)
          exact hd.frontier_subset)
    rw [Measure.map_apply_of_aemeasurable ht.aemeasurable_limit
      ((closed_hits l r).measurableSet.diff (open_switches l r).measurableSet)] at hu
    rw [measureReal_def, hu, ENNReal.toReal_zero] at hw
    refine eventually_inProbability.mpr fun ε hε => ?_
    filter_upwards [hw.eventually_le_const hε] with n hn
    exact (measureReal_mono fun ω hw' => not_imp.mp hw').trans hn
  filter_upwards [hh, hs, Coexistence.Balance.valid hiid D,
    (Profile.log_top.comp (horizon (P := P))).eventually_gt_atTop 0] with x hw hx hD hn
  have hp := rpow_pos_of_pos (show 0 < log x.1 from hn) ρ
  constructor
  · rintro ⟨⟨w, hw⟩, ⟨t, ht⟩⟩
    unfold F at hw ht
    rw [path_apply hD] at hw ht
    exact hx.1 ⟨⟨_, w.property, sub_neg.mp (neg_of_mul_neg_right hw hp.le)⟩,
      t, t.property, sub_pos.mp (pos_of_mul_pos_right ht hp.le)⟩
  intro hE
  obtain ⟨w, hw', hy⟩ := hx.2 hE
  apply hw
  exact ⟨⟨w, hw'⟩, by unfold F; rw [path_apply hD, hy, sub_self, mul_zero]⟩

end Rati.SLT.Phase.Basin.Mixed.Axis

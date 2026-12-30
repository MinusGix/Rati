/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Phase.Dominance

/-!
# The empirical directions sampled by one data stream

The centered symbol counts, in square-root units, have a Gaussian
limit by evaluating the vendored empirical process at coordinate
vectors. Its support is exactly the zero-sum space on the true
support. The same space is visited densely, almost surely, on a
single infinite stream. Both assertions include null letters.

We also bound the count vector pathwise at the iterated-log scale.
This lets the empirical term compete with constant offsets, while the
larger geometric penalties still order the basins.
-/

noncomputable section
namespace Rati.SLT.Phase

open Filter MeasureTheory ProbabilityTheory Topology Set Real SingularLearningTheory
open scoped ProbabilityTheory ENNReal

variable {X Ω Ω' : Type*} [MeasurableSpace X] [MeasurableSpace Ω] [MeasurableSpace Ω']
  {q : Measure X} [IsProbabilityMeasure q] {P : Measure Ω} [IsProbabilityMeasure P]
  {Q : Measure Ω'} [IsProbabilityMeasure Q] {Xs : ℕ → Ω → X}

namespace Stream

variable {E : Type*} [MetricSpace E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E] {Y : ℕ → (ℕ → X) → E} {Z : Ω' → E}

omit [SecondCountableTopology E] in
/-- An open set with positive limiting measure is visited infinitely
often by a symmetric prefix statistic. The full trajectory need not
be independent across dates. -/
theorem Symmetric.frequentBlocks (hy : Symmetric (fun p => Y p.1 p.2))
    (ht : TendstoInDistribution Y atTop Z (fun _ => law q) Q)
    {U : Set E} (ho : IsOpen U) (hu : 0 < Q.map Z U) :
    FrequentBlocks q (fun n => Y n ⁻¹' U) := by
  have hl := ProbabilityMeasure.le_liminf_measure_open_of_tendsto ht.tendsto ho
  change Q.map Z U ≤ liminf (fun n => (law q).map (Y n) U) atTop at hl
  obtain ⟨δ, hd, hp⟩ := exists_between hu
  have hd' := ENNReal.toReal_pos hd.ne' (hp.trans_le le_top).ne
  have hd₁ : δ.toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal (by norm_num)
    (by simpa using hp.le.trans (prob_le_one (μ := Q.map Z)))
  refine ⟨?_, 1 - δ.toReal, ⟨sub_nonneg.mpr hd₁, sub_lt_self 1 hd'⟩, ?_⟩
  · intro e k hk ω
    filter_upwards [eventually_ge_atTop k] with n hn
    have he : Y n (ω ∘ e) = Y n ω :=
      hy n e (fun i hi => hk i (hn.trans hi)) (ω ∘ e) ω (fun _ _ => rfl)
    simp only [mem_preimage, he]
  filter_upwards [eventually_lt_of_lt_liminf
    (u := fun n => (law q).map (Y n) U) (hp.trans_le hl)] with n hn
  have hm := (ht.forall_aemeasurable n).nullMeasurable ho.measurableSet
  rw [measureReal_compl₀ hm, probReal_univ]
  rw [Measure.map_apply_of_aemeasurable (ht.forall_aemeasurable n) ho.measurableSet] at hn
  exact sub_le_sub_left (ENNReal.toReal_mono (measure_ne_top _ _) hn.le) _

/-- All support points are subsequential limits on the same event.
The converse requires the data to lie in the support, as they do
for standardized symbol counts. -/
theorem Symmetric.dense (hy : Symmetric (fun p => Y p.1 p.2))
    (ht : TendstoInDistribution Y atTop Z (fun _ => law q) Q) :
    ∀ᵐ ω ∂law q, ∀ z ∈ (Q.map Z).support, MapClusterPt z atTop (fun n => Y n ω) := by
  obtain ⟨s, hsub, hc, hd⟩ := (TopologicalSpace.IsSeparable.of_separableSpace
    (Q.map Z).support).exists_countable_dense_subset
  have hv (z : s) (k : ℕ) : ∀ᵐ ω ∂law q, ∃ᶠ n in atTop,
      Y n ω ∈ Metric.ball z.val (1 / (k + 1 : ℝ)) :=
    (hy.frequentBlocks ht (U := Metric.ball z.val (1 / (k + 1 : ℝ)))
      Metric.isOpen_ball ((Measure.mem_support_iff_forall _).mp
      (hsub z.property) _ (Metric.ball_mem_nhds _ (by positivity)))).recur
  have : Countable s := hc
  filter_upwards [ae_all_iff.mpr fun z => ae_all_iff.mpr (hv z)] with ω hw z hz
  have he : IsClosed {v | MapClusterPt v atTop (fun n => Y n ω)} := isClosed_setOfPred_clusterPt
  refine (he.closure_subset_iff.mpr ?_) (hd hz)
  exact fun y hy => Metric.nhds_basis_ball_inv_nat_succ.mapClusterPt_iff_frequently.mpr
    fun k _ => hw ⟨y,hy⟩ k

omit [MeasurableSpace X] in
/-- On a countable alphabet the quantifier over almost sure prefix
properties can move inside the full-measure event, even for an
uncountable family of properties. -/
theorem all_prefix [Countable X] (Xs : ℕ → Ω → X) (P : Measure Ω) :
    ∀ᵐ ω ∂P, ∀ n : ℕ, ∀ U : Set Ω,
      (∀ ω ω', (∀ i < n, Xs i ω = Xs i ω') → ω ∈ U → ω' ∈ U) →
        (∀ᵐ ω' ∂P, ω' ∈ U) → ω ∈ U := by
  refine ae_all_iff.mpr fun n => ?_
  let readout (ω : Ω) (i : Fin n) := Xs i ω
  have h (v : Fin n → X) : ∀ᵐ ω ∂P, readout ω = v → P {ω' | readout ω' = v} ≠ 0 := by
    by_cases he : P {ω' | readout ω' = v} = 0
    · filter_upwards [ae_iff.mpr (show P {ω' | ¬readout ω' ≠ v} = 0 by simpa using he)]
        with ω hw hω
      exact (hw hω).elim
    exact ae_of_all _ fun _ _ => he
  filter_upwards [ae_all_iff.mpr h] with ω hw U hu he
  by_contra hn
  apply hw (readout ω) rfl
  refine measure_mono_null ?_ (ae_iff.mp he)
  exact fun ω' hω' ht => hn (hu ω' ω (fun i hi => congrFun hω' ⟨i,hi⟩) ht)

end Stream

section Holds

variable {E F G : Type*} [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace G]
  {u : ℕ → E} {v : ℕ → F} {z : E} {w : F}

/-- Every neighborhood recurs on whole intervals of lengths
proportional to the starting dates. The proportion may depend on
the neighborhood. -/
def Sustained (u : ℕ → E) (z : E) : Prop :=
  ∀ U ∈ 𝓝 z, ∃ c > (0 : ℝ), ∃ᶠ n : ℕ in atTop,
    ∀ k : ℕ, (k : ℝ) ≤ c * n → u (n+k) ∈ U

theorem Sustained.cluster (h : Sustained u z) : MapClusterPt z atTop u := by
  refine mapClusterPt_iff_frequently.mpr fun U hu => ?_
  obtain ⟨c,hc,hf⟩ := h U hu
  exact hf.mono fun n hn => by simpa using hn 0 (by rw [Nat.cast_zero]; positivity)

theorem sustained_closed (u : ℕ → E) : IsClosed {z | Sustained u z} := by
  refine isClosed_of_closure_subset ?_
  intro z hz U hu
  obtain ⟨V,hv,ho,he⟩ := mem_nhds_iff.mp hu
  obtain ⟨y,hy,hs⟩ := mem_closure_iff_nhds.mp hz V (ho.mem_nhds he)
  exact hs U (mem_of_superset (ho.mem_nhds hy) hv)

theorem Sustained.map (h : Sustained u z) {f : E → F} (hf : ContinuousAt f z) :
    Sustained (fun n => f (u n)) (f z) := fun _ hu => h _ (hf hu)

theorem Sustained.pair (h : Sustained u z) (hv : Tendsto v atTop (𝓝 w)) :
    Sustained (fun n => (u n,v n)) (z,w) := by
  intro U hu
  obtain ⟨A,ha,B,hb,he⟩ := mem_nhds_prod_iff.mp hu
  obtain ⟨c,hc,hf⟩ := h A ha
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hv.eventually hb)
  exact ⟨c,hc,(hf.and_eventually (eventually_ge_atTop N)).mono fun n hn k hk =>
    he ⟨hn.1 k hk, hN _ (hn.2.trans (Nat.le_add_right n k))⟩⟩

/-- A fixed neighborhood is missed throughout arbitrarily late
blocks of positive relative length. -/
def Departures (u : ℕ → E) (z : E) : Prop :=
  ∃ U ∈ 𝓝 z, ∃ c > (0:ℝ), ∃ᶠ n : ℕ in atTop,
    ∀ k : ℕ, (k : ℝ) ≤ c * n → u (n+k) ∉ U

theorem Departures.not_tendsto (h : Departures u z) : ¬ Tendsto u atTop (𝓝 z) := by
  intro hu
  obtain ⟨U,hU,c,hc,hf⟩ := h
  obtain ⟨n,hn,ht⟩ := (hf.and_eventually (hu.eventually hU)).exists
  exact hn 0 (by rw [Nat.cast_zero]; positivity) ht

/-- A controller with compact range can avoid long departures from
a target only if the target can be attained at every sustained input. -/
theorem Sustained.selection [T2Space G] (h : Sustained u z)
    {K : Set F} (hk : IsCompact K) (hv : ∀ᶠ n in atTop, v n ∈ K)
    {f : E × F → G} (hf : Continuous f) {y : G}
    (hy : ¬ Departures (fun n => f (u n,v n)) y) : ∃ x ∈ K, f (z,x) = y := by
  by_contra! hn
  let U := {p : (E × G) × F | f (p.1.1,p.2) ≠ p.1.2}
  have ho : IsOpen U := isOpen_ne_fun
    (hf.comp (continuous_fst.fst.prodMk continuous_snd)) continuous_fst.snd
  have hsub : {(z,y)} ×ˢ K ⊆ U := by
    rintro ⟨⟨s,t⟩,x⟩ ⟨he,hx⟩
    have : s = z ∧ t = y := Prod.mk.inj he
    rw [this.1,this.2]
    exact hn x hx
  obtain ⟨V,W,ho',_,he,hw,hu⟩ := generalized_tube_lemma isCompact_singleton hk ho hsub
  obtain ⟨A,ha,B,hb,he'⟩ := mem_nhds_prod_iff.mp (ho'.mem_nhds (he (mem_singleton _)))
  obtain ⟨c,hc,hr⟩ := h A ha
  obtain ⟨N,hN⟩ := eventually_atTop.mp hv
  apply hy
  refine ⟨B,hb,c,hc,(hr.and_eventually (eventually_ge_atTop N)).mono ?_⟩
  intro n h₁ k h₂ ht
  have hh : ((u (n+k), f (u (n+k),v (n+k))),v (n+k)) ∈ U :=
    hu ⟨he' ⟨h₁.1 k h₂,ht⟩,hw (hN _ (h₁.2.trans (Nat.le_add_right ..)))⟩
  exact hh rfl

end Holds

namespace Frequencies

/-- Twice the standardized count vector. This normalization agrees
with the sub-Gaussian bound in `Pathwise`. -/
def fluctuation (q : Measure X) (Xs : ℕ → Ω → X) (n : ℕ) (ω : Ω) (x : X) :=
  Walk.scaled (centered q x) Xs n ω

variable [Fintype X] [MeasurableSingletonClass X]

/-- Signed perturbations on the support of the true law. -/
def tangent (q : Measure X) : Set (X → ℝ) :=
  {z | (∑ x, z x) = 0 ∧ ∀ x, q {x} = 0 → z x = 0}

omit [MeasurableSingletonClass X] [IsProbabilityMeasure q] in
theorem tangent_smul {z : X → ℝ} (hz : z ∈ tangent q) (c : ℝ) : c • z ∈ tangent q := by
  constructor
  · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hz.1, mul_zero]
  intro x hx
  simp [hz.2 x hx]

/-- Test a direction against a log likelihood or any function on
the alphabet. -/
def pairing (z f : X → ℝ) : ℝ := (∑ x, z x * f x) / 2

omit [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem pairing_continuous (f : X → ℝ) : Continuous (fun z => pairing z f) := by
  unfold pairing
  fun_prop

omit [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem pairing_smul (z f : X → ℝ) (c : ℝ) : pairing (c • z) f = c * pairing z f := by
  simp only [pairing, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, mul_div_assoc]

omit [MeasurableSpace Ω] in
theorem sample_eq (f : X → ℝ) (n : ℕ) (ω : Ω) :
    pairing (fluctuation q Xs n ω) f =
      (√n)⁻¹ * ((∑ i ∈ Finset.range n, f (Xs i ω)) - n * ∫ x, f x ∂q) := by
  simp only [pairing, fluctuation, Walk.scaled, mul_assoc, ← Finset.mul_sum]
  rw [show (∑ x, Walk.sum (centered q x) Xs n ω * f x) =
    2 * ((∑ i ∈ Finset.range n, f (Xs i ω)) - n * ∫ x, f x ∂q) from error_eq q Xs f n ω]
  ring

theorem tangent_iff (z : X → ℝ) :
    z ∈ tangent q ↔ ∀ f : X → ℝ, (∀ᵐ x ∂q, f x = ∫ y, f y ∂q) → pairing z f = 0 := by
  classical
  constructor
  · rintro ⟨hs, hz⟩ f he
    have hh (x) : z x * f x = z x * ∫ y, f y ∂q := by
      by_cases hx : q {x} = 0
      · simp [hz x hx]
      rw [ae_iff_of_countable.mp he _ hx]
    simp only [pairing, hh, ← Finset.sum_mul, hs, zero_mul, zero_div]
  intro h
  constructor
  · simpa [pairing] using h (fun _ => 1) (by simp)
  intro x hx
  let f := ({x} : Set X).indicator fun _ => (1 : ℝ)
  have he : ∫ y, f y ∂q = 0 := by
    unfold f
    rw [integral_indicator_const _ (measurableSet_singleton _)]
    simp [measureReal_def, hx]
  have hf : ∀ᵐ y ∂q, f y = ∫ u, f u ∂q := by
    rw [he]
    filter_upwards [ae_iff.mpr (show q {y | ¬ y ≠ x} = 0 by simpa using hx)] with y hy
    simp [f, hy]
  simpa [pairing, f, Pi.single_apply, mul_ite] using h f hf

omit [MeasurableSpace Ω] in
theorem sample_mem {ω : Ω} (hw : ∀ i, q {Xs i ω} ≠ 0) (n : ℕ) :
    fluctuation q Xs n ω ∈ tangent q := by
  rw [tangent_iff]
  intro f he
  rw [sample_eq, Finset.sum_congr (s₂ := Finset.range n)
    (g := fun _ => ∫ x, f x ∂q) rfl (fun i _ => ae_iff_of_countable.mp he _ (hw i)),
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, sub_self, mul_zero]

omit [Fintype X] in
theorem centered_zero [Finite X] (x : X) : ∫ y, centered q x y ∂q = 0 := by
  rw [show centered q x = (fun y => ({x} : Set X).indicator (fun _ => (2:ℝ)) y -
    q.real {x} * 2) from rfl, integral_sub Integrable.of_finite Integrable.of_finite,
    integral_indicator_const _ (measurableSet_singleton _), integral_const]
  simp


/-- A single Gaussian vector for the data, before any basins are
chosen. In particular the covariance can be singular. -/
structure Bridge (q : Measure X) (Xs : ℕ → Ω → X) (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Ω' → X → ℝ) (Q : Measure Ω') [IsProbabilityMeasure Q] : Prop where
  limit : TendstoInDistribution (fluctuation q Xs) atTop Z (fun _ => P) Q
  gaussian : IsGaussian (Q.map Z)
  mean : ∀ x, ∫ ω, Z ω x ∂Q = 0
  cov : ∀ x y, cov[fun ω => Z ω x, fun ω => Z ω y; Q] = cov[centered q x, centered q y; q]

open Coordinates in
theorem of_process (E : EmpiricalProcessLimit q
    (fun x (w : range (point (I := X))) => linear (centered q) x w) Xs P Q) :
    Bridge q Xs P (fun ω x => E.Ψlim ω (atIndex x)) Q := by
  let ev (u : C(range (point (I := X)), ℝ)) (x : X) := u (atIndex x)
  have hm : Continuous ev := continuous_pi fun x => continuous_eval_const _
  have ht : TendstoInDistribution (fluctuation q Xs) atTop (ev ∘ E.Ψlim) (fun _ => P) Q := by
    refine (E.tendsto.continuous_comp hm).congr (fun n => ?_) EventuallyEq.rfl
    filter_upwards [E.Ψ_ae_eq n] with ω hw
    ext x
    simp only [Function.comp_apply, ev, hw, empiricalProcess, atIndex_apply, centered_zero,
      sub_zero, fluctuation, Walk.scaled, Walk.sum]
  refine ⟨ht, ?_, fun _ => E.mean_zero _, fun i j => ?_⟩
  · let e := Fintype.equivFin X
    let L := (ContinuousLinearEquiv.piCongrLeft ℝ (fun _ => ℝ) e.symm).symm
    change IsGaussian (Q.map (ev ∘ E.Ψlim))
    apply (isGaussian_map_equiv_iff L).mp
    rw [AEMeasurable.map_map_of_aemeasurable L.continuous.measurable.aemeasurable
      ht.aemeasurable_limit]
    exact E.gaussian _ (atIndex ∘ e.symm)
  simpa only [atIndex_apply] using E.cov (atIndex i) (atIndex j)

variable {Z : Ω' → X → ℝ}

/-- The usual zero-sum constraint suffices when every symbol has
positive probability. No assumption on the rank of the covariance. -/
theorem Bridge.support (h : Bridge q Xs P Z Q) : (Q.map Z).support = tangent q := by
  ext z
  rw [Gaussian.support_iff h.gaussian h.limit.aemeasurable_limit h.mean
    (fun _ => Walk.finite_lp _ _) centered_zero h.cov z, tangent_iff]
  refine forall_congr' fun f => ?_
  have he (x) : ∑ i, f i * centered q i x = 2 * (f x - ∫ y, f y ∂q) :=
    (Finset.sum_congr rfl fun i _ => mul_comm _ _).trans (centered_sum q f x)
  simp only [he, mul_eq_zero, OfNat.ofNat_ne_zero, false_or, sub_eq_zero, pairing,
    div_eq_zero_iff, show ∑ i, f i * z i = ∑ i, z i * f i from
      Finset.sum_congr rfl fun _ _ => mul_comm _ _]
  simp

private theorem budget_bound {δ : ℝ} {k : ℕ} (hk : 0 < k) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, budget k δ (Nat.log 2 n) ≤ 48 * log (log n) := by
  let a := (log 2)⁻¹ + 2
  have hl := log_pos (show (1:ℝ) < 2 by norm_num)
  have ha : 0 < a := by unfold a; positivity
  let c : ℝ := 4 * k * a ^ 2 / δ
  have hc : 0 < c := by unfold c; positivity
  filter_upwards [eventually_gt_atTop 0, Profile.log_top.eventually_ge_atTop 1,
    (tendsto_log_atTop.comp Profile.log_top).eventually_ge_atTop (log c)] with n hn hn' he
  change log c ≤ log (log n) at he
  let j := Nat.log 2 n
  have ht : (j : ℝ) * log 2 ≤ log n := by
    rw [← log_pow]
    exact log_le_log (by positivity) (by exact_mod_cast Nat.pow_log_le_self 2 hn.ne')
  have hj : (j : ℝ) + 2 ≤ a * log n := by
    unfold a
    rw [add_mul, ← div_eq_inv_mul]
    linarith [(le_div_iff₀ hl).mpr ht]
  have hx : 0 < log n := by linarith
  have hu : 4 * k * (j + 1 : ℝ) * (j + 2 : ℝ) / δ ≤ c * (log n)^2 := by
    rw [show c * (log n)^2 = 4 * k * (a * log n) * (a * log n) / δ by unfold c; ring]
    gcongr
    linarith
  unfold budget
  have hd := log_le_log (by positivity) hu
  rw [log_mul hc.ne' (by positivity), log_pow] at hd
  norm_num at hd
  change 16 * log (4 * k * (j + 1 : ℝ) * (j + 2 : ℝ) / δ) ≤ _
  linarith

variable [Nonempty X]

omit [IsProbabilityMeasure q] in
/-- Upper iterated-log bound, without an optimal constant. -/
theorem iterated_bound (hiid : IsIIDSample q Xs P) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, countError q Xs n ω ≤ 48 * log (log n) := by
  rw [ae_iff, ← measureReal_eq_zero_iff]
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) measureReal_nonneg
  rw [zero_add, ← ENNReal.ofReal_le_ofReal_iff hε.le, ofReal_measureReal]
  let δ := min ε 1
  have hδ : δ ∈ Ioc 0 1 := ⟨lt_min hε one_pos, min_le_right _ _⟩
  refine (measure_mono ?_).trans ((anytime hiid hδ).trans (ENNReal.ofReal_le_ofReal
    (min_le_left ε 1)))
  intro ω hw
  change ¬ ∀ᶠ n in atTop, countError q Xs n ω ≤ _ at hw
  by_contra hx
  apply hw
  filter_upwards [eventually_gt_atTop 0, budget_bound (Fintype.card_pos (α := X)) hδ.1]
    with n hn hb
  exact (le_of_not_ge fun hc => hx ⟨n,hn,hc⟩).trans hb

omit [MeasurableSpace Ω] [IsProbabilityMeasure q] [MeasurableSingletonClass X] in
theorem fluctuation_sq (n : ℕ) (ω : Ω) (x : X) :
    fluctuation q Xs n ω x ^ 2 ≤ countError q Xs n ω := by
  rw [fluctuation, Walk.scaled, mul_pow, inv_pow, sq_sqrt (by positivity), ← div_eq_inv_mul]
  exact Finset.le_sup' (f := fun x =>
    PartialSums.total (fun i => centered q x ∘ Xs i) n ω ^ 2 / n) (Finset.mem_univ x)

omit [MeasurableSpace Ω] [IsProbabilityMeasure q] [MeasurableSingletonClass X] in
theorem sublog {ω : Ω}
    (h : ∀ᶠ n in atTop, countError q Xs n ω ≤ 48 * log (log n)) :
    Tendsto (fun n : ℕ => (log (log n))⁻¹ • fluctuation q Xs n ω) atTop (𝓝 0) := by
  have hh : Tendsto (fun n : ℕ => log (log n)) atTop atTop :=
    tendsto_log_atTop.comp Profile.log_top
  refine tendsto_pi_nhds.mpr fun x => ?_
  have ht := ((tendsto_const_nhds (x := (48:ℝ))).div_atTop hh).sqrt
  rw [sqrt_zero] at ht
  exact squeeze_zero_norm' (by
    filter_upwards [h, hh.eventually_gt_atTop 0] with n hn hp
    simp only [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs]
    apply le_sqrt_of_sq_le
    rw [← div_eq_inv_mul, sq_abs, div_pow]
    field_simp
    rw [mul_comm _ (48 : ℝ)]
    exact (fluctuation_sq n ω x).trans hn) ht

open Rati.SLT.Phase.Stream

omit [Nonempty X] [MeasurableSingletonClass X] [IsProbabilityMeasure q] [Fintype X] in
theorem symmetric (q : Measure X) : Stream.Symmetric
    (fun p => fluctuation q Stream.obs p.1 p.2) := by
  intro n e he ω ω' h
  ext x
  exact congrArg ((√n)⁻¹ * ·) (Stream.sum_symmetric (centered q x) n e he ω ω' h)

omit [Nonempty X] [MeasurableSingletonClass X] [IsProbabilityMeasure q] [Fintype X] in
private theorem after {n : ℕ} (hn : 0 < n) (k : ℕ) (ω : ℕ → X) :
    fluctuation q obs (n+k) ω =
      (√(1 + (k:ℝ) / n))⁻¹ • (fluctuation q obs n ω +
        fun x => (√n)⁻¹ * Walk.sum (centered q x) obs k (fun j => ω (n+j))) := by
  have hp : (0:ℝ) < n := by positivity
  have he : √(↑(n+k : ℕ) : ℝ) = √(1 + (k:ℝ)/n) * √n := by
    rw [← sqrt_mul' _ hp.le, add_mul, one_mul, div_mul_cancel₀ _ hp.ne', Nat.cast_add]
  ext x
  simp only [fluctuation, Walk.scaled, Walk.sum, he, Finset.sum_range_add,
    Pi.smul_apply, Pi.add_apply, smul_eq_mul, mul_inv, obs]
  ring

omit [MeasurableSpace X] [Nonempty X] [MeasurableSingletonClass X] in
private theorem controls {z : X → ℝ} {U : Set (X → ℝ)} (hu : U ∈ 𝓝 z)
    {K : ℝ} (hk : 0 < K) :
    ∃ ε > (0:ℝ), ∃ c > (0:ℝ), ∀ (n k : ℕ), 0 < n → (k:ℝ) ≤ c*n →
      ∀ y u : X → ℝ, dist y z < ε → (∀ x, |u x| ≤ K * √(c*n)) →
        (√(1 + (k:ℝ) / n))⁻¹ • (y + (fun x => (√n)⁻¹ * u x)) ∈ U := by
  let F (p : ℝ × (X → ℝ) × (X → ℝ)) := (√(1+p.1))⁻¹ • (p.2.1 + p.2.2)
  have hf : ContinuousAt F (0,z,0) := by unfold F; fun_prop (disch := norm_num)
  have he : F (0,z,0) = z := by simp [F]
  obtain ⟨ε,hε,h⟩ := Metric.mem_nhds_iff.mp (hf (show U ∈ 𝓝 (F (0,z,0)) by rwa [he]))
  let c := min (ε/2) ((ε/2/K)^2)
  have hc : 0 < c := by unfold c; positivity
  refine ⟨ε,hε,c,hc,fun n k hn hl y u hy ht => ?_⟩
  have hp : (0:ℝ) < n := by positivity
  refine h (show ((k:ℝ) / n,y,fun x => (√n)⁻¹ * u x) ∈ Metric.ball (0,z,0) ε from ?_)
  rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff]
  refine ⟨?_,hy,(dist_pi_lt_iff hε).mpr fun x => ?_⟩
  · rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    exact ((div_le_iff₀ hp).mpr hl).trans_lt ((min_le_left ..).trans_lt (by linarith))
  change dist ((√n)⁻¹ * u x) 0 < ε
  rw [dist_zero_right, norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
  have hh : √c ≤ ε/2/K := by
    simpa only [sqrt_sq (by positivity : 0 < ε/2/K).le] using
      sqrt_le_sqrt (show c ≤ _ from min_le_right ..)
  refine (mul_le_mul_of_nonneg_left (ht x) (by positivity : 0 ≤ (√n)⁻¹)).trans_lt ?_
  rw [sqrt_mul hc.le, show (√n)⁻¹ * (K * (√c * √n)) = √c * K by field_simp]
  linarith [(le_div_iff₀ hk).mp hh]

/-- An open neighborhood of a realizable direction is hit throughout
blocks whose length is proportional to the sample size. -/
theorem Bridge.windows (h : Bridge q obs (law q) Z Q)
    {z : X → ℝ} (hz : z ∈ tangent q) {U : Set (X → ℝ)} (hu : U ∈ 𝓝 z) :
    ∃ c > (0:ℝ), FrequentBlocks q
      (fun n => {ω | ∀ k : ℕ, (k:ℝ) ≤ c * n → fluctuation q obs (n+k) ω ∈ U}) := by
  obtain ⟨K,hk,hb⟩ := Walk.controlled_prefix (iid q) (centered q) Finset.univ
    (fun x _ => centered_zero x)
  obtain ⟨ε,hε,c,hc,ht⟩ := controls hu hk
  rw [← h.support] at hz
  let V := Metric.ball z ε
  have hp : 0 < Q.map Z V :=
    (Measure.mem_support_iff_forall _).mp hz V (Metric.ball_mem_nhds _ hε)
  obtain ⟨δ,hd,he⟩ := ((symmetric q).frequentBlocks h.limit Metric.isOpen_ball hp).chance
  refine ⟨c,hc,?_,1-(1-δ)/2,⟨by linarith [hd.1],by linarith [hd.2]⟩,?_⟩
  · intro e a ha ω
    filter_upwards [eventually_ge_atTop a] with n hn
    have heq (k : ℕ) : fluctuation q obs (n+k) (ω ∘ e) = fluctuation q obs (n+k) ω :=
      symmetric q (n+k) e (fun i hi => ha i (by omega)) _ _ (fun _ _ => rfl)
    simp only [heq]
  filter_upwards [he, eventually_gt_atTop 0,
    (tendsto_natCast_atTop_atTop.const_mul_atTop hc).eventually_ge_atTop 1] with n hn hn' hn₁
  let b := ⌊c * n⌋₊
  let A := fluctuation q obs n ⁻¹' V
  let B := {ω | ∀ k ≤ b, ∀ x ∈ (Finset.univ : Finset X),
    |Walk.sum (centered q x) obs k ω| ≤ K * √b}
  have ha (ω ω') (hw : ∀ j ∈ Finset.range n, ω j = ω' j) (hω : ω ∈ A) : ω' ∈ A := by
    have heq : fluctuation q obs n ω' = fluctuation q obs n ω :=
      symmetric q n (Equiv.refl _) (fun _ _ => rfl) ω' ω
        (fun i hi => (hw i (Finset.mem_range.mpr hi)).symm)
    simpa only [A,mem_preimage,heq] using hω
  have hh (ω ω') (hw : ∀ j ∈ Finset.range b, ω j = ω' j) (hω : ω ∈ B) : ω' ∈ B := by
    intro k hle x hx
    have heq : Walk.sum (centered q x) obs k ω' = Walk.sum (centered q x) obs k ω :=
      Finset.sum_congr rfl fun i hi => congrArg _ (hw i (Finset.range_mono hle hi)).symm
    rw [heq]
    exact hω k hle x hx
  have hd₁ : 1 - δ ≤ (law q).real A := by
    change (law q).real Aᶜ ≤ δ at hn
    rw [measureReal_compl (cylinder_measurable ha), probReal_univ] at hn
    linarith
  let shift := fun (ω : ℕ → X) (i : ℕ) => ω (n+i)
  refine (measureReal_mono (s₂ := (A ∩ shift ⁻¹' B)ᶜ) ?_).trans ?_
  · intro ω hω hs
    apply hω
    intro k hkc
    rw [after hn' k]
    refine ht n k hn' hkc _ _ hs.1 (fun x => ?_)
    exact (hs.2 k (Nat.le_floor hkc) x (Finset.mem_univ _)).trans
      (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (Nat.floor_le (by positivity))) hk.le)
  rw [consecutive q ha hh]
  refine sub_le_sub_left ?_ _
  rw [div_eq_mul_one_div]
  exact mul_le_mul hd₁ (hb b (Nat.floor_pos.mpr hn₁)) (by norm_num) measureReal_nonneg

omit [IsProbabilityMeasure P] in
/-- All directions recur on long intervals on one event. -/
theorem Bridge.sustained (h : Bridge q obs (law q) Z Q) (hiid : IsIIDSample q Xs P) :
    ∀ᵐ ω ∂P, ∀ z ∈ tangent q, Sustained (fun n => fluctuation q Xs n ω) z := by
  obtain ⟨s, hsub, hc, hd⟩ := (TopologicalSpace.IsSeparable.of_separableSpace
    (tangent q)).exists_countable_dense_subset
  have hv (z : s) (k : ℕ) : ∀ᵐ ω ∂law q, ∃ c > (0:ℝ), ∃ᶠ n : ℕ in atTop,
      ∀ j : ℕ, (j:ℝ) ≤ c*n → fluctuation q obs (n+j) ω ∈
        Metric.ball z.val (1 / (k + 1 : ℝ)) := by
    obtain ⟨c,hc',hf⟩ := h.windows (hsub z.property)
      (Metric.ball_mem_nhds _ (by positivity : (0:ℝ) < 1 / (k + 1 : ℝ)))
    exact hf.recur.mono fun _ hω => ⟨c,hc',hω⟩
  have : Countable s := hc
  suffices ∀ᵐ ω ∂law q, ∀ z ∈ tangent q, Sustained (fun n => fluctuation q obs n ω) z from
    (Stream.preserving hiid).quasiMeasurePreserving.ae this
  filter_upwards [ae_all_iff.mpr fun z => ae_all_iff.mpr (hv z)] with ω hw z hz
  refine ((sustained_closed (fun n => fluctuation q obs n ω)).closure_subset_iff.mpr ?_) (hd hz)
  intro y hy U hu
  obtain ⟨k,_,hk⟩ := Metric.nhds_basis_ball_inv_nat_succ.mem_iff.mp hu
  obtain ⟨c,hc',hf⟩ := hw ⟨y,hy⟩ k
  exact ⟨c,hc',hf.mono fun _ hn j hj => hk (hn j hj)⟩

end Frequencies

end Rati.SLT.Phase

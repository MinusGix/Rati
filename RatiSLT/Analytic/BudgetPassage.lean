/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.TurnoverDensity
import RatiSLT.Analytic.Passage

/-!
# First passage through a growing revision budget

Invert the square-root growth law for forward posterior KL. The loss
of continuity at flat stretches is handled by testing deterministic
calendar dates and using the density of the limit. A budget may be
chosen from the full history provided it converges after rescaling.
Every measurable rule between first arrival and permanent strict
excess has the same limit.
-/

noncomputable section
namespace Rati.SLT.Phase.Basin.Ensemble

open MeasureTheory ProbabilityTheory Filter Topology Real Set SingularLearningTheory Function

namespace Budget

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure E} [IsProbabilityMeasure Q]
  {F B U : ℕ → Ω → ℝ} {Z : E → ℝ} {s : ℕ → ℝ} {β d : ℝ}

private theorem interval {a b : ℝ} (hab : a < b) (hZ : AEMeasurable Z Q) :
    (Q.map Z).real (Ioc a b) = Q.real {x | Z x ≤ b} - Q.real {x | Z x ≤ a} := by
  rw [← Iic_sdiff_Iic,measureReal_sdiff (Iic_subset_Iic.mpr hab.le) measurableSet_Iic
    (measure_ne_top _ _)]
  simp only [measureReal_def,Measure.map_apply_of_aemeasurable hZ measurableSet_Iic]
  rfl

/-- CDF convergence on the line. Half-open intervals form a
convergence-determining system. -/
theorem of_cdf (hu : ∀ n, AEMeasurable (U n) P) (hz : AEMeasurable Z Q)
    (ht : ∀ t, Tendsto (fun n => P.real {ω | U n ω ≤ t}) atTop
      (𝓝 (Q.real {z | Z z ≤ t}))) :
    TendstoInDistribution U atTop Z (fun _ => P) Q := by
  refine ⟨hu,hz,(isPiSystem_Ioc (id : ℝ → ℝ) id).tendsto_probabilityMeasure_of_tendsto_of_mem
    ?_ ?_ ?_⟩
  · rintro _ ⟨a,b,_,rfl⟩
    exact measurableSet_Ioc
  · intro u ho x hx
    obtain ⟨l,r,⟨hl,hr⟩,hu'⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ho.mem_nhds hx)
    obtain ⟨b,hb,hb'⟩ := exists_between hr
    refine ⟨Ioc l b,⟨l,b,hl.trans hb,rfl⟩,Ioc_mem_nhds hl hb,?_⟩
    exact fun z hz' => hu' ⟨hz'.1,hz'.2.trans_lt hb'⟩
  rintro _ ⟨a,b,hab,rfl⟩
  apply NNReal.tendsto_coe.mp
  change Tendsto (fun n => (P.map (U n)).real (Ioc a b)) atTop (𝓝 ((Q.map Z).real (Ioc a b)))
  change a < b at hab
  simp only [interval hab hz,fun n => interval hab (hu n)]
  exact (ht b).sub (ht a)

theorem tail (ht : TendstoInDistribution U atTop Z (fun _ => P) Q)
    (hz : Q.map Z {0} = 0) :
    Tendsto (fun n => P.real {ω | 0 < U n ω}) atTop (𝓝 (Q.real {z | 0 < Z z})) := by
  have hw := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' ht.tendsto
    (E := Ioi 0) (by rw [frontier_Ioi]; exact hz)
  change Tendsto (fun n => P.map (U n) (Ioi 0)) atTop (𝓝 (Q.map Z (Ioi 0))) at hw
  rw [Measure.map_apply_of_aemeasurable ht.aemeasurable_limit measurableSet_Ioi] at hw
  refine ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hw).congr fun n => ?_
  simp only [Function.comp_apply,Measure.map_apply_of_aemeasurable
    (ht.forall_aemeasurable n) measurableSet_Ioi]
  rfl

/-- Observable, nondecreasing accumulated expenditure and a continuous
positive scaling limit. The parameter β fixes the units. -/
structure Process (P : Measure Ω) [IsProbabilityMeasure P] (F : ℕ → Ω → ℝ) (β : ℝ)
    (Q : Measure E) [IsProbabilityMeasure Q] (Z : E → ℝ) : Prop where
  power : 0 < β
  meas : ∀ n, AEMeasurable (F n) P
  zero : ∀ ω, F 0 ω = 0
  mono : ∀ ω, Monotone (fun k => F k ω)
  diverges : ∀ᵐ ω ∂P, Tendsto (fun k => F k ω) atTop atTop
  growth : TendstoInDistribution (fun n ω => F n ω / (β * √n)) atTop Z (fun _ => P) Q
  pos : ∀ᵐ z ∂Q, 0 < Z z
  diffuse : ∀ x, Q.map Z {x} = 0

/-- A growing, possibly random, budget. No independence from the
process and no predictability condition is needed. -/
structure Target (P : Measure Ω) [IsProbabilityMeasure P] (B : ℕ → Ω → ℝ)
    (β : ℝ) (s : ℕ → ℝ) (d : ℝ) : Prop where
  meas : ∀ n, AEMeasurable (B n) P
  large : Tendsto s atTop atTop
  pos : 0 < d
  size : Tendsto (fun x => B x.1 x.2 / (β * s x.1)) (inProbability P) (𝓝 d)

def duration (C : Passage.Choice 0) (F B : ℕ → Ω → ℝ) (s : ℕ → ℝ) (n : ℕ) (ω : Ω) :=
  (C.date (fun k => F k ω - B n ω) : ℝ) / s n ^ 2

def date (s : ℕ → ℝ) (t : ℝ) (n : ℕ) := ⌊t * (s n)^2⌋₊

def gap (F B : ℕ → Ω → ℝ) (β : ℝ) (s : ℕ → ℝ) (t : ℝ) (n : ℕ) (ω : Ω) :=
  (F (date s t n) ω - B n ω) / (β * s n)

theorem Process.measurable (h : Process P F β Q Z) (hb : Target P B β s d)
    (C : Passage.Choice 0) (n : ℕ) : AEMeasurable (duration C F B s n) P := by
  have hm : AEMeasurable (fun ω k => F k ω - B n ω) P :=
    aemeasurable_pi_iff.mpr fun k => (h.meas k).sub (hb.meas n)
  exact ((measurable_of_countable (f := (Nat.cast : ℕ → ℝ))).comp_aemeasurable
    (C.measurable.comp_aemeasurable hm)).div_const _

theorem date_large (hs : Tendsto s atTop atTop) {t : ℝ} (ht : 0 < t) :
    Tendsto (date s t) atTop atTop :=
  tendsto_nat_floor_atTop.comp (((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
    hs).const_mul_atTop ht)

theorem calendar (hs : Tendsto s atTop atTop) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n => √(date s t n) / s n) atTop (𝓝 (√t)) := by
  have hu := (tendsto_nat_floor_mul_div_atTop ht).comp
    ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hs)
  refine hu.sqrt.congr' ?_
  filter_upwards [hs.eventually_gt_atTop 0] with n hn
  simp only [Function.comp_apply,sqrt_div (Nat.cast_nonneg _),sqrt_sq hn.le,date]

theorem Process.balance (h : Process P F β Q Z) (hb : Target P B β s d)
    {t : ℝ} (ht : 0 < t) :
    TendstoInDistribution (gap F B β s t) atTop (fun z => √t * Z z - d)
      (fun _ => P) Q := by
  let u n ω := (√(date s t n) / s n, B n ω / (β * s n))
  have hm (n) : AEMeasurable (u n) P :=
    aemeasurable_const.prodMk ((hb.meas n).div_const _)
  have ht' : TendstoInMeasure P u atTop (fun _ => (√t,d)) :=
    (tendsto_inProbability_iff (f := uncurry u) (a := (√t,d))).mp
      (((calendar hb.large ht.le).comp (horizon (P := P))).prodMk_nhds hb.size)
  let g (p : ℝ × ℝ × ℝ) := p.2.1 * p.1 - p.2.2
  have hg : Continuous g := by unfold g; fun_prop
  have hd := date_large hb.large ht
  have hw := (Blocks.along h.growth hd).continuous_comp_prodMk_of_tendstoInMeasure_const
    hg ht' hm
  refine ⟨fun n => ((h.meas _).sub (hb.meas n)).div_const _,
    hw.aemeasurable_limit,hw.tendsto.congr' ?_⟩
  filter_upwards [hd.eventually_gt_atTop 0,hb.large.eventually_gt_atTop 0] with n hn hs
  have he : (fun ω => g (F (date s t n) ω / (β * √(date s t n)),u n ω)) =
      gap F B β s t n := by
    funext ω
    have := h.power
    unfold gap g u
    field_simp
  exact Subtype.ext (congrArg (Measure.map · P) he)

theorem Process.no_tie (h : Process P F β Q Z) {t : ℝ} (ht : 0 < t) :
    Q.map (fun z => √t * Z z - d) {0} = 0 := by
  have hm := h.growth.aemeasurable_limit
  have he := h.diffuse (d/√t)
  rw [Measure.map_apply_of_aemeasurable hm (measurableSet_singleton _)] at he
  rw [Measure.map_apply_of_aemeasurable ((hm.const_mul _).sub_const _) (measurableSet_singleton _)]
  refine measure_mono_null (fun z hz => ?_) he
  exact (eq_div_iff (by positivity : √t ≠ 0)).mpr
    ((mul_comm _ _).trans (sub_eq_zero.mp hz))

theorem Process.dates (h : Process P F β Q Z) (hb : Target P B β s d) :
    ∀ᶠ x in inProbability P, ∃ H, Passage.Bracket 0 (fun k => F k x.2 - B x.1 x.2) H := by
  have hu := hb.size.eventually (lt_mem_nhds hb.pos)
  have hp : ∀ᶠ x in inProbability P, Tendsto (fun k => F k x.2) atTop atTop :=
    eventually_of_ae (.of_forall fun _ => h.diverges)
  filter_upwards [hu,hp,horizon.eventually (hb.large.eventually_gt_atTop 0)] with x hx hd hs
  have he := h.power
  have hy := (div_pos_iff_of_pos_right (by positivity : 0 < β * s x.1)).mp hx
  obtain ⟨H,hH⟩ := eventually_atTop.mp (hd.eventually_gt_atTop (B x.1 x.2))
  exact ⟨H,Passage.bracket (by simp [h.zero,hy]) fun k hk => sub_pos.mpr (hH k hk)⟩

theorem Process.after_start (h : Process P F β Q Z) (hb : Target P B β s d)
    (C : Passage.Choice 0) :
    ∀ᶠ x in inProbability P, 0 < duration C F B s x.1 x.2 := by
  filter_upwards [h.dates hb,horizon.eventually (hb.large.eventually_gt_atTop 0)]
    with x ⟨_,hh⟩ hs
  exact div_pos (Nat.cast_pos.mpr (hh.pos.trans_le (C.between hh).1)) (sq_pos_of_pos hs)

/-- A deterministic positive date decides any such passage by the
sign of the remaining balance. Ties are controlled by the limit. -/
theorem Process.classify (h : Process P F β Q Z) (hb : Target P B β s d)
    (C : Passage.Choice 0) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ x in inProbability P,
      0 < gap F B β s t x.1 x.2 ↔ duration C F B s x.1 x.2 ≤ t := by
  have h₀ : Contact.Separated P (uncurry (gap F B β s t)) :=
    Contact.Separated.of_weak (h.balance hb ht) (h.no_tie ht)
  filter_upwards [h.dates hb,horizon.eventually (hb.large.eventually_gt_atTop 0),
    h₀ _ (tendsto_const_nhds (x := (0 : ℝ)))] with x ⟨H,hh⟩ hs hx
  let k := date s t x.1
  let f j := F j x.2 - B x.1 x.2
  have hp := h.power
  have he : f k ≠ 0 := by
    intro hz
    have he' : uncurry (gap F B β s t) x = 0 :=
      (congrArg (· / (β * s x.1)) hz).trans (zero_div _)
    rw [he',abs_zero] at hx
    exact lt_irrefl _ hx
  have hm : Monotone f := fun i j hij => sub_le_sub (h.mono _ hij) le_rfl
  rw [duration,div_le_iff₀ (by positivity),← Nat.le_floor_iff (by positivity),gap,
    div_pos_iff_of_pos_right (by positivity)]
  change 0 < f k ↔ C.date f ≤ k
  constructor
  · intro hk
    refine (C.between hh).2.trans ?_
    exact Nat.sInf_le (s := {i | ∀ j ≥ i, 0 < f j}) (show ∀ j ≥ k, 0 < f j from
      fun j hj => hk.trans_le (hm hj))
  · exact fun hk => lt_of_le_of_ne (hh.reached.trans (hm ((C.between hh).1.trans hk))) he.symm

theorem Process.cdf (h : Process P F β Q Z) (hb : Target P B β s d)
    (C : Passage.Choice 0) (t : ℝ) :
    Tendsto (fun n => P.real {ω | duration C F B s n ω ≤ t}) atTop
      (𝓝 (Q.real {z | (d / Z z)^2 ≤ t})) := by
  have hd := hb.pos
  by_cases ht : 0 < t
  · have he : Q.real {z | (d / Z z)^2 ≤ t} = Q.real {z | 0 < √t * Z z - d} := by
      have hu := h.no_tie (d := d) ht
      rw [Measure.map_apply_of_aemeasurable
        ((h.growth.aemeasurable_limit.const_mul _).sub_const _) (measurableSet_singleton _)] at hu
      have hn : ∀ᵐ z ∂Q, √t * Z z - d ≠ 0 := by
        rw [ae_iff]
        simpa only [preimage_singleton,ne_eq,not_not] using hu
      refine measureReal_congr ?_
      filter_upwards [h.pos,hn] with z hz he'
      rw [← le_sqrt (by positivity) ht.le,div_le_iff₀ hz,← sub_nonneg]
      exact ⟨fun he => he.lt_of_ne he'.symm,fun he => he.le⟩
    rw [he]
    have hh := tail (h.balance hb ht) (h.no_tie ht)
    exact Contact.probability_transfer (U := fun n => {ω | 0 < gap F B β s t n ω})
      (V := fun n => {ω | duration C F B s n ω ≤ t}) (h.classify hb C ht) hh
  have he : Q.real {z | (d / Z z)^2 ≤ t} = 0 := by
    rw [measureReal_eq_zero_iff]
    have hn : ∀ᵐ z ∂Q, ¬ (d / Z z)^2 ≤ t :=
      h.pos.mono fun z hz => ((le_of_not_gt ht).trans_lt (by positivity : 0 < (d / Z z)^2)).not_ge
    simpa only [not_not] using ae_iff.mp hn
  rw [he]
  refine Contact.probability_transfer (U := fun _ => ∅) ?_ (by simp)
  filter_upwards [h.after_start hb C] with x hx
  exact iff_of_false (notMem_empty _) ((le_of_not_gt ht).trans_lt hx).not_ge

/-- Invert the square-root law at growing budgets. The observable
scale s may grow at any rate. -/
theorem Process.passage (h : Process P F β Q Z) (hb : Target P B β s d)
    (C : Passage.Choice 0) :
    TendstoInDistribution (duration C F B s) atTop (fun z => (d / Z z)^2) (fun _ => P) Q :=
  of_cdf (h.measurable hb C) ((aemeasurable_const.div h.growth.aemeasurable_limit).pow_const _)
    (h.cdf hb C)

private theorem mesh {x y M u : ℝ} (hu : 0 < u) (hx : 0 ≤ x) (hm : x ≤ M)
    (h : ∀ i : Fin (⌊M/u⌋₊ + 1), x ≤ (i.val + 1 : ℝ)*u → y ≤ (i.val + 1 : ℝ)*u) :
    y ≤ x + u := by
  let j : Fin (⌊M/u⌋₊+1) :=
    ⟨⌊x/u⌋₊, Nat.lt_succ_of_le (Nat.floor_mono (div_le_div_of_nonneg_right hm hu.le))⟩
  have h₀ : x ≤ (j.val + 1 : ℝ)*u :=
    ((div_lt_iff₀ hu).mp (Nat.lt_floor_add_one _)).le
  have h₁ := (le_div_iff₀ hu).mp (Nat.floor_le (div_nonneg hx hu.le))
  refine (h j h₀).trans ?_
  unfold j
  simp only [add_mul,one_mul]
  exact add_le_add h₁ le_rfl

/-- If two nonnegative times agree against each positive deterministic
deadline with high probability and one is tight, they are close on the
original sample space. -/
theorem common {U V : ℕ × Ω → ℝ} (hu : Tight P U)
    (hp : ∀ᶠ x in inProbability P, 0 < U x ∧ 0 < V x)
    (he : ∀ t > (0 : ℝ), ∀ᶠ x in inProbability P, U x ≤ t ↔ V x ≤ t) :
    Tendsto (fun x => U x - V x) (inProbability P) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => eventually_inProbability.mpr fun δ hδ => ?_
  obtain ⟨M,hM⟩ := hu _ (half_pos hδ)
  let u := ε/2
  have hu' : 0 < u := half_pos hε
  have ha := eventually_all.mpr fun i : Fin (⌊M/u⌋₊+1) =>
    he ((i.val + 1 : ℝ)*u) (by positivity)
  filter_upwards [hM,eventually_inProbability.mp (hp.and ha) _ (half_pos hδ)] with n hn hh
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans
    ((add_le_add hn hh).trans_eq (add_halves δ)))
  intro ω hw
  by_contra hh'
  have h := not_or.mp hh'
  have hm : U (n,ω) ≤ M := (le_abs_self _).trans (le_of_not_gt h.1)
  obtain ⟨⟨hU,hV⟩,he'⟩ := not_not.mp h.2
  have hs := mesh (y := V (n,ω)) hu' hU.le hm fun i => (he' i).mp
  have ht : U (n,ω) ≤ V (n,ω) + u := by
    rcases le_total (V (n,ω)) (U (n,ω)) with h₀|h₀
    · exact mesh hu' hV.le (h₀.trans hm) fun i => (he' i).mpr
    exact h₀.trans (le_add_of_nonneg_right hu'.le)
  apply hw
  rw [Real.dist_eq,sub_zero,abs_lt]
  unfold u at hs ht
  constructor <;> linarith

variable {G A : ℕ → Ω → ℝ} {γ : ℝ}

/-- Normalized costs computed from the same history need only agree
at a typical date. No uniform approximation over the time axis. -/
theorem gap_close (hb : Target P B β s d) (ha : Target P A γ s d)
    (he : Tendsto (fun x => F x.1 x.2 / (β * √x.1) - G x.1 x.2 / (γ * √x.1))
      (inProbability P) (𝓝 0)) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun x => gap F B β s t x.1 x.2 - gap G A γ s t x.1 x.2)
      (inProbability P) (𝓝 0) := by
  let m := date s t
  have hd : Tendsto m atTop atTop := date_large hb.large ht
  let D (x : ℕ × Ω) := F x.1 x.2 / (β * √x.1) - G x.1 x.2 / (γ * √x.1)
  have hw : Tendsto (fun x : ℕ × Ω => (m x.1,x.2)) (inProbability P) (inProbability P) := by
    apply tendsto_def.mpr
    intro U hu
    exact eventually_inProbability.mpr fun ε hε =>
      hd.eventually ((eventually_inProbability (P := P) (p := (· ∈ U))).mp hu ε hε)
  have hs := (show Tendsto D (inProbability P) (𝓝 0) from he).comp hw
  have hh := ((((calendar hb.large ht.le).comp (horizon (P := P))).mul hs).sub
    (hb.size.sub ha.size))
  simp only [mul_zero,sub_self] at hh
  refine hh.congr' ?_
  filter_upwards [horizon.eventually (hd.eventually_gt_atTop 0)] with x hx
  change 0 < m x.1 at hx
  have hz : √(m x.1) ≠ 0 := by positivity
  have hu (a b : ℝ) : √(m x.1) / s x.1 * (a / (b * √(m x.1))) = a / (b * s x.1) := by
    simp only [div_eq_mul_inv,mul_inv_rev]
    calc
      _ = (√(m x.1) * (√(m x.1))⁻¹) * (a * ((s x.1)⁻¹ * b⁻¹)) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hz,one_mul]
  simp only [Function.comp_apply,D,gap,← show m = date s t from rfl]
  rw [mul_sub,hu,hu,sub_div,sub_div]
  ring

theorem Process.shared (h : Process P F β Q Z) (g : Process P G γ Q Z)
    (hb : Target P B β s d) (ha : Target P A γ s d)
    (he : Tendsto (fun x => F x.1 x.2 / (β * √x.1) - G x.1 x.2 / (γ * √x.1))
      (inProbability P) (𝓝 0)) (C C' : Passage.Choice 0) :
    Tendsto (fun x => duration C F B s x.1 x.2 - duration C' G A s x.1 x.2)
      (inProbability P) (𝓝 0) := by
  refine common (U := uncurry (duration C F B s)) (V := uncurry (duration C' G A s))
    (Tight.of_law (h.passage hb C)) ((h.after_start hb C).and (g.after_start ha C')) ?_
  intro t ht
  have hz : Contact.Separated P (uncurry (gap F B β s t)) :=
    Contact.Separated.of_weak (h.balance hb ht) (h.no_tie ht)
  have hw := (gap_close hb ha he ht).abs
  rw [abs_zero] at hw
  filter_upwards [h.classify hb C ht,g.classify ha C' ht,hz _ hw] with x hx hy hp
  refine hx.symm.trans (Iff.trans ?_ hy)
  simp only [uncurry] at hp
  rw [abs_lt] at hp
  rcases le_total 0 (gap F B β s t x.1 x.2) with h₁|h₁
  · rw [abs_of_nonneg h₁] at hp
    constructor <;> intro <;> linarith
  rw [abs_of_nonpos h₁] at hp
  constructor <;> intro <;> linarith

theorem Target.fixed (P : Measure Ω) [IsProbabilityMeasure P] (hs : Tendsto s atTop atTop)
    (hβ : 0 < β) (hd : 0 < d) :
    Target P (fun n _ => d * (β * s n)) β s d := by
  refine ⟨fun _ => aemeasurable_const,hs,hd,tendsto_const_nhds.congr' ?_⟩
  filter_upwards [horizon.eventually (hs.eventually_gt_atTop 0)] with x hx
  exact (mul_div_cancel_right₀ d (by positivity : β * s x.1 ≠ 0)).symm

open Sequential.Reflection

def excess (C : Passage.Choice 0) (F B : ℕ → Ω → ℝ) (s : ℕ → ℝ) (n : ℕ) (ω : Ω) :=
  (F (C.date (fun k => F k ω - B n ω)) ω - B n ω) / s n

/-- The largest jump up to any fixed multiple of the time scale is
negligible in budget units. This controls all possible passage rules
at once, including ones depending on the future. -/
theorem Process.jumps (h : Process P F β Q Z) (hs : Tendsto s atTop atTop)
    (hj : ∀ᵐ ω ∂P, Tendsto (fun n => (F (n + 1) ω - F n ω) / √n) atTop (𝓝 0))
    {t : ℝ} (ht : 0 < t) :
    Tendsto (fun x => Sequential.Reflection.peak (fun i => |F (i+1) x.2 - F i x.2|)
      (date s t x.1) / s x.1)
      (inProbability P) (𝓝 0) := by
  refine tendsto_inProbability_iff.mpr (tendstoInMeasure_of_tendsto_ae (fun n => ?_) ?_)
  · have he (k) : AEMeasurable
        (fun ω => Sequential.Reflection.peak (fun i => |F (i+1) ω - F i ω|) k) P := by
      induction k with
      | zero => exact ((h.meas _).sub (h.meas _)).abs
      | succ k ih => exact ih.max ((h.meas _).sub (h.meas _)).abs
    exact ((he (date s t n)).div_const (s n)).aestronglyMeasurable
  filter_upwards [hj] with ω hw
  have he := ((peak_small (z := fun i => F (i+1) ω - F i ω) hw).comp
    (date_large hs ht)).mul (calendar hs ht.le)
  rw [zero_mul] at he
  refine he.congr' ?_
  filter_upwards [(date_large hs ht).eventually_gt_atTop 0] with n hn
  simp only [Function.comp_apply,div_mul_div_cancel₀ (show √(date s t n) ≠ 0 by positivity)]

theorem Process.overshoot (h : Process P F β Q Z) (hb : Target P B β s d)
    (hj : ∀ᵐ ω ∂P, Tendsto (fun n => (F (n + 1) ω - F n ω) / √n) atTop (𝓝 0))
    (C : Passage.Choice 0) :
    Tendsto (uncurry (excess C F B s)) (inProbability P) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => eventually_inProbability.mpr fun δ hδ => ?_
  have hu : Tight P (uncurry (duration C F B s)) := Tight.of_law (h.passage hb C)
  obtain ⟨M,hM⟩ := hu _ (half_pos hδ)
  let t := |M|+1
  have ht : 0 < t := by unfold t; positivity
  have hw := (h.jumps hb.large hj ht).eventually (gt_mem_nhds hε)
  have he := (h.dates hb).and (hw.and (horizon.eventually (hb.large.eventually_gt_atTop 0)))
  filter_upwards [hM,eventually_inProbability.mp he _ (half_pos hδ)] with n hn hh
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans
    ((add_le_add hn hh).trans_eq (add_halves δ)))
  intro ω hw'
  by_contra hu'
  obtain ⟨h₁,h₂⟩ := not_or.mp hu'
  obtain ⟨⟨H,hH⟩,hu'',hs⟩ := not_not.mp h₂
  change 0 < s n at hs
  let f k := F k ω - B n ω
  let N := C.date f
  have hm : Monotone f := fun _ _ h' => sub_le_sub (h.mono _ h') le_rfl
  have hN : 0 < N := hH.pos.trans_le (C.between hH).1
  have hn' : N ≤ date s t n := by
    apply Nat.le_floor
    apply (div_le_iff₀ (sq_pos_of_pos hs)).mp
    exact ((le_abs_self _).trans (le_of_not_gt h₁)).trans
      ((le_abs_self M).trans (le_add_of_nonneg_right zero_le_one))
  have h₀ : f (N-1) ≤ 0 :=
    (hm (Nat.sub_le_sub_right (C.between hH).2 _)).trans hH.previous
  have hpos : 0 ≤ f N := hH.reached.trans (hm (C.between hH).1)
  have hv := le_peak (fun i => |F (i+1) ω - F i ω|) ((Nat.sub_le N 1).trans hn')
  rw [Nat.sub_add_cancel hN] at hv
  apply hw'
  change dist (f N / s n) 0 < ε
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg hpos hs.le)]
  refine lt_of_le_of_lt (div_le_div_of_nonneg_right ?_ hs.le) hu''
  exact (show f N ≤ F N ω - F (N-1) ω by unfold f at *; linarith).trans
    ((le_abs_self _).trans hv)

end Budget

open Budget Grid

variable {I Ω X : Type*} [Fintype I] [Nonempty I] [MeasurableSpace Ω] [MeasurableSpace X]
  {P : Measure Ω} [IsProbabilityMeasure P] {q : Measure X} [IsProbabilityMeasure q]
  {Xs : ℕ → Ω → X} {β γ d : ℝ} {B A : ℕ → Ω → ℝ} {s : ℕ → ℝ}
  {D : I → Basin q} {a : I} {ν : ProbabilityMeasure (State I)}

theorem revision_process (hν : Limit q (optimalScores D a) ν)
    (hiid : IsIIDSample q Xs P) (ha : ∀ i, (D a).loss ≤ (D i).loss)
    (hi : ∀ i, Integrable (D i).reference q)
    (h₂ : ∀ i, MemLp ((D i).contrast (D a)) 2 q) (hβ : 0 < β)
    (hconf : ∃ i, (D i).loss = (D a).loss ∧ ¬ (D i).reference =ᵐ[q] (D a).reference) :
    Budget.Process P (movement D β Xs) β (ν : Measure (State I)) shortfall :=
  ⟨hβ,fun _ => Finset.aemeasurable_fun_sum _ fun k _ =>
      (change_integrable D hiid hi β k).aemeasurable,fun _ => by simp [movement],
    movement_mono D β Xs,movement_diverges D a hiid ha hi h₂ hβ hconf,
    turnover_of_limit hν hiid ha hi h₂ hβ,shortfall_positive hν hiid hi h₂ hconf,
    fun x => turnover_density hν hiid hi h₂ hconf (measure_singleton x)⟩

/-- The first and permanent passage times for posterior KL have the
inverse-square limit at all diverging scales and asymptotically
proportional budgets, allowing dependence on the observations. -/
theorem budget_limit (hν : Limit q (optimalScores D a) ν)
    (hiid : IsIIDSample q Xs P) (ha : ∀ i, (D a).loss ≤ (D i).loss)
    (hi : ∀ i, Integrable (D i).reference q)
    (h₂ : ∀ i, MemLp ((D i).contrast (D a)) 2 q) (hβ : 0 < β)
    (hconf : ∃ i, (D i).loss = (D a).loss ∧ ¬ (D i).reference =ᵐ[q] (D a).reference)
    (hb : Budget.Target P B β s d) (C : Passage.Choice 0) :
    TendstoInDistribution (duration C (movement D β Xs) B s) atTop
      (fun z => (d / shortfall z)^2) (fun _ => P) (ν : Measure (State I)) :=
  (revision_process hν hiid ha hi h₂ hβ hconf).passage hb C

/-- On the very same sample, temperatures with proportional budgets
have asymptotically equal passage dates. Even the comparison of
first arrival at one power and strict settlement at another works. -/
theorem budget_temperatures (D : I → Basin q) (a : I)
    (hiid : IsIIDSample q Xs P) (ha : ∀ i, (D a).loss ≤ (D i).loss)
    (hi : ∀ i, Integrable (D i).reference q)
    (h₂ : ∀ i, MemLp ((D i).contrast (D a)) 2 q) (hβ : 0 < β) (hγ : 0 < γ)
    (hconf : ∃ i, (D i).loss = (D a).loss ∧ ¬ (D i).reference =ᵐ[q] (D a).reference)
    (hb : Budget.Target P B β s d) (hc : Budget.Target P A γ s d)
    (C C' : Passage.Choice 0) :
    Tendsto (fun x => duration C (movement D β Xs) B s x.1 x.2 -
      duration C' (movement D γ Xs) A s x.1 x.2) (inProbability P) (𝓝 0) := by
  obtain ⟨ν,hν,_⟩ := revision_limit D a hiid ha hi h₂ hβ
  have h := revision_process hν hiid ha hi h₂ hβ hconf
  have g := revision_process hν hiid ha hi h₂ hγ hconf
  refine h.shared g hb hc ?_ C C'
  exact small_mean (f := fun n ω => turnover D β Xs n ω - turnover D γ Xs n ω)
    (fun n => (turnover_integrable D hiid hi β n).sub (turnover_integrable D hiid hi γ n))
    (temperatures D a hiid ha hi h₂ hβ hγ)

open Learning

/-- The sum of both directed KL costs is controlled by the changes
of log odds relative to any anchor. Common evidence factors cancel. -/
theorem two_way_bound (a : I) (F G : I → ℝ) :
    klDiv (posterior F) (posterior G) + klDiv (posterior G) (posterior F) ≤
      ∑ i, |(G i - F i) - (G a - F a)| := by
  have he (X : I → ℝ) : ∑ i, posterior X i * (G a - F a) = G a - F a := by
    rw [← Finset.sum_mul,(posterior X).sum_eq_one,one_mul]
  have hu : ∑ i, (posterior F i - posterior G i) * ((G i - F i) - (G a - F a)) =
      klDiv (posterior F) (posterior G) + klDiv (posterior G) (posterior F) := by
    have hx (i) : (posterior F i - posterior G i) * ((G i - F i) - (G a - F a)) =
        posterior F i * (G i - F i) + posterior G i * (F i - G i) -
        (posterior F i * (G a - F a) - posterior G i * (G a - F a)) := by ring
    simp only [advantage,hx,Finset.sum_sub_distrib,Finset.sum_add_distrib,he]
    ring
  rw [← hu]
  refine Finset.sum_le_sum fun i _ => (le_abs_self _).trans ?_
  rw [abs_mul]
  refine mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr ?_)
  exact ⟨by linarith [(posterior F).nonneg i,(posterior G).le_one i],
    by linarith [(posterior G).nonneg i,(posterior F).le_one i]⟩

private theorem step_small {u : ℕ → ℝ}
    (h : Tendsto (fun n => u n / √n) atTop (𝓝 0)) :
    Tendsto (fun n => (u (n+1) - u n) / √n) atTop (𝓝 0) := by
  have h₁ := (tendsto_natCast_div_add_atTop (1 : ℝ)).sqrt
  rw [sqrt_one] at h₁
  have hs := ((h.comp (tendsto_add_atTop_nat 1)).div h₁ one_ne_zero).sub h
  rw [zero_div,sub_zero] at hs
  refine hs.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Pi.div_apply,Function.comp_apply,Nat.cast_add,Nat.cast_one,
    sqrt_div (Nat.cast_nonneg _)]
  field_simp

omit [IsProbabilityMeasure P] [Nonempty I] [Fintype I] in
theorem relative_increment (D : I → Basin q) (a i : I)
    (hiid : IsIIDSample q Xs P) (h₂ : MemLp ((D i).contrast (D a)) 2 q) (hβ : 0 < β) :
    ∀ᵐ ω ∂P, Tendsto (fun n => ((D i).forecastScore β Xs n ω -
      (D a).forecastScore β Xs n ω) / √n) atTop (𝓝 0) := by
  have hf := Sequential.Reflection.increment_small hiid
    (g := (D i).contrast (D a)) ((D i).measurable_reference.sub (D a).measurable_reference) h₂
  have hu (B : Basin q) : ∀ᵐ ω ∂P, Tendsto (fun n =>
      (-log (B.relative β Xs (n+1,ω)) - -log (B.relative β Xs (n,ω))) / √n) atTop (𝓝 0) := by
    filter_upwards [B.relative_rate hiid hβ] with ω hh
    refine step_small (u := fun n => -log (B.relative β Xs (n,ω))) ?_
    have ht := hh.mul log_div_sqrt
    rw [mul_zero] at ht
    refine ht.congr' ?_
    filter_upwards [Profile.log_top.eventually_gt_atTop 0] with n hn
    rw [div_mul_div_cancel₀ hn.ne']
  filter_upwards [hf,hu (D a),hu (D i),(D a).ae_valid hiid,(D i).ae_valid hiid]
    with ω hg ha hi hva hvi
  have ht := ((hg.const_mul (-β)).add hi).sub ha
  simp only [mul_zero,add_zero,sub_zero] at ht
  refine ht.congr fun n => ?_
  simp only [forecastScore,(hva _).energy,(hvi _).energy,Finset.sum_range_succ,contrast,
    Pi.sub_apply]
  ring

omit [IsProbabilityMeasure P] in
/-- Every single revision is lower order than the cumulative scale,
including changes of empirical leader. Integrability of the common
reference is not required. -/
theorem change_small (D : I → Basin q) (a : I) (hiid : IsIIDSample q Xs P)
    (h₂ : ∀ i, MemLp ((D i).contrast (D a)) 2 q) (hβ : 0 < β) :
    ∀ᵐ ω ∂P, Tendsto (fun n => change D β Xs n ω / √n) atTop (𝓝 0) := by
  filter_upwards [ae_all_iff.mpr fun i => relative_increment D a i hiid (h₂ i) hβ] with ω hw
  have ht := tendsto_finsetSum Finset.univ fun i _ => (hw i).abs
  simp only [abs_zero,Finset.sum_const_zero] at ht
  refine squeeze_zero (fun n => div_nonneg (change_nonneg ..) (sqrt_nonneg _)) (fun n => ?_) ht
  simp only [abs_div,abs_of_nonneg (sqrt_nonneg _),← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ (sqrt_nonneg _)
  exact le_trans (le_add_of_nonneg_right (nonneg _ _)) (two_way_bound a
    (energies D β Xs (n,ω)) (energies D β Xs (n+1,ω)))

/-- The expenditure on the crossing date matches the budget up to
a vanishing fraction of its scale. -/
theorem budget_overshoot (D : I → Basin q) (a : I)
    (hiid : IsIIDSample q Xs P) (ha : ∀ i, (D a).loss ≤ (D i).loss)
    (hi : ∀ i, Integrable (D i).reference q)
    (h₂ : ∀ i, MemLp ((D i).contrast (D a)) 2 q) (hβ : 0 < β)
    (hconf : ∃ i, (D i).loss = (D a).loss ∧ ¬ (D i).reference =ᵐ[q] (D a).reference)
    (hb : Budget.Target P B β s d) (C : Passage.Choice 0) :
    Tendsto (uncurry (Budget.excess C (movement D β Xs) B s)) (inProbability P) (𝓝 0) := by
  obtain ⟨ν,hν,_⟩ := revision_limit D a hiid ha hi h₂ hβ
  refine (revision_process hν hiid ha hi h₂ hβ hconf).overshoot hb ?_ C
  simpa only [movement,Finset.sum_range_succ,add_sub_cancel_left]
    using change_small D a hiid h₂ hβ

end Rati.SLT.Phase.Basin.Ensemble

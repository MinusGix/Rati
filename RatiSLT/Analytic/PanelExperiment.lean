/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.Detection
import RatiSLT.Analytic.PanelShift

/-!
# Critical experiments for empirical selection

A report is a finite channel applied to a posterior draw. Conditioned
on the hidden training data the reports are iid. The local experiment
is driven by the first visible contrast of the empirical evidence.
Its amplitude can depend on the very same Gaussian field as the
contrast, for example through a data-dependent inverse temperature.

Both exact ties with fixed priors and comparisons of fitted residuals
are covered by `Balanced`. The formulas compare the actual panel
marginals, averaging the random row *after* forming its product.
-/

noncomputable section
namespace Rati.SLT.Phase

open Filter Topology MeasureTheory ProbabilityTheory Real Set Function
open Rati.Learning SingularLearningTheory Panel Panel.Local

variable {Ω Ω' Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} [IsProbabilityMeasure Q]
  [Fintype Y] {N : ℕ → ℕ}

namespace Panel.Local

variable {D : ℕ → Source P Y} {p : ProbDist Y ℝ} {s : ℕ × Ω → ℝ}
  {V : Ω' → Y → ℝ} {d : Ω' → ℝ}

/-- The row change and its random scale need only converge jointly. -/
theorem of_joint (hN : Tendsto N atTop atTop)
    (hs : ∀ᶠ n in atTop, ∀ᵐ ω ∂P, Same p ((D n).row ω))
    (hp : ∀ᶠ x in inProbability P, 0 < s x)
    (h : TendstoInDistribution
      (fun n ω => (change D p s (n, ω), (N n : ℝ) * s (n, ω) ^ 2)) atTop
      (fun x => (V x, d x)) (fun _ => P) Q) :
    LocalLaw D p N Q (fun x => √(d x) • V x) := by
  let F (v : (Y → ℝ) × ℝ) := √v.2 • v.1
  have ht := h.continuous_comp (g := F) (by unfold F; fun_prop)
  let Z (x : ℕ × Ω) := F (change D p s x, (N x.1 : ℝ) * s x ^ 2)
  have he : Tendsto (fun x => shifts D p N x.1 x.2 - Z x) (inProbability P) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hp] with x hx
    refine (sub_eq_zero.mpr ?_).symm
    ext y
    simp only [Z, F, sqrt_mul (Nat.cast_nonneg _), sqrt_sq hx.le, Pi.smul_apply,
      smul_eq_mul, shifts, drift, change]
    field_simp
  refine ⟨hN, hs, tendstoInDistribution_of_tendstoInMeasure_sub _ _ ht
    ((tendsto_inProbability_iff (f := fun x => shifts D p N x.1 x.2 - Z x)).mp he) ?_⟩
  exact fun n => AEMeasurable.of_eval fun y =>
    (((D n).measurable y).sub_const (p y)).const_mul _

theorem of_response {d : ℝ} (hr : Response D p s Q V) (hN : Tendsto N atTop atTop)
    (hs : ∀ᶠ n in atTop, ∀ᵐ ω ∂P, Same p ((D n).row ω))
    (hd : Tendsto (fun x => (N x.1 : ℝ) * s x ^ 2) (inProbability P) (𝓝 d)) :
    LocalLaw D p N Q (fun x => √d • V x) := by
  refine of_joint (V := V) (d := fun _ => d) hN hs hr.positive ?_
  exact hr.law.prodMk_of_tendstoInMeasure_const _ _ _
    ((tendsto_inProbability_iff (f := fun x => (N x.1 : ℝ) * s x ^ 2)).mp hd)
    (fun n => ((hr.measurable n).pow_const (2 : ℕ)).const_mul _)

variable {E : Type*} [TopologicalSpace E]
  [MeasurableSpace E] [BorelSpace E]
  {M : Measure E} [IsProbabilityMeasure M] {W : ℕ → Ω → E}

/-- Coupled version. A single field controls both the amplitude of
the response and the direction it takes. -/
theorem of_field {L : E → Y → ℝ} {a : E → ℝ}
    (hN : Tendsto N atTop atTop)
    (hs : ∀ᶠ n in atTop, ∀ᵐ ω ∂P, Same p ((D n).row ω))
    (hW : TendstoInDistribution W atTop id (fun _ => P) M)
    (hr : Response D p s M L) (hc : Continuous L) (ha : Continuous a)
    (hu : Tendsto (fun x => change D p s x - L (W x.1 x.2)) (inProbability P) (𝓝 0))
    (hv : Tendsto (fun x => (N x.1 : ℝ) * s x ^ 2 - a (W x.1 x.2)) (inProbability P) (𝓝 0)) :
    LocalLaw D p N M (fun z => √(a z) • L z) := by
  refine of_joint (V := L) (d := a) hN hs hr.positive ?_
  let F (z) := (L z, a z)
  let U (x : ℕ × Ω) := (change D p s x, (N x.1 : ℝ) * s x ^ 2)
  let G (x : ℕ × Ω) := F (W x.1 x.2)
  have he : Tendsto (fun x => U x - G x) (inProbability P) (𝓝 0) :=
    hu.prodMk_nhds hv
  have ht := hW.continuous_comp (g := F) (hc.prodMk ha)
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ ht
    ((tendsto_inProbability_iff (f := fun x => U x - G x)).mp he) ?_
  exact fun n => (hr.law.forall_aemeasurable n).prodMk
    (((hr.measurable n).pow_const (2 : ℕ)).const_mul _)

/-! ## Reading against a fixed baseline -/

/-- State false is the entire empirical alternative, true the
noise-only baseline. Both are observed only through their words. -/
def versus (D : ℕ → Source P Y) (p : ProbDist Y ℝ) (i : Bool) : ℕ → Source P Y :=
  if i then fixed P (fun _ => p) else D

def against (D : ℕ → Source P Y) (p : ProbDist Y ℝ) (N : ℕ → ℕ) (n : ℕ) :
    Channel Bool (Fin (N n) → Y) ℝ :=
  ⟨fun i => observations (versus D p i) N n⟩

def alternative (V : Ω' → Y → ℝ) (i : Bool) : Ω' → Y → ℝ := if i then 0 else V

theorem LocalLaw.versus_law (h : LocalLaw D p N Q V) (i : Bool) :
    LocalLaw (versus D p i) p N Q (alternative V i) := by
  cases i
  · exact h
  refine ⟨h.grows, .of_forall fun _ => .of_forall fun _ _ => Iff.rfl, ?_⟩
  have ht := h.limit.continuous_comp (g := fun _ => (0 : Y → ℝ)) continuous_const
  refine ht.congr (fun n => .of_forall fun ω => ?_) .rfl
  ext y
  change 0 = √(N n) * (p y - p y)
  simp

variable {α : Type*} [MeasurableSpace α] {R : Measure α} [IsProbabilityMeasure R]
  {Z : α → Y → ℝ} [MeasurableSpace Y] [MeasurableSingletonClass Y]

def curve (p : ProbDist Y ℝ) (Q : Measure Ω') (V : Ω' → Y → ℝ)
    (R : Measure α) (Z : α → Y → ℝ) (t : ℝ) :=
  ∫ x, min (t * mixture p Q V (Z x)) (1-t) ∂R

/-- A single integral for every prior probability of the empirical
alternative. The convergence is uniform by `RiskLimit.uniform`. -/
theorem LocalLaw.curve_limit (h : LocalLaw D p N Q V) (g : Null p R Z) :
    Channel.TwoState.RiskLimit (against D p N) atTop (curve p Q V R Z) := by
  have hw := risks (P := fun _ => P) (M := fun _ => Q)
    (D := versus D p) (A := alternative V) g h.versus_law false true
  intro t ht
  have he : riskCurve p (fun _ => Q) (alternative V) R Z false true t = curve p Q V R Z t := by
    unfold riskCurve evaluate densities curve
    refine integral_congr_ae (.of_forall fun x => ?_)
    have h₀ : mixture p Q (alternative V true) (Z x) = 1 := by
      simp [mixture, alternative, gaussian, limitCell]
    change min (mixture p Q V (Z x) * t) (mixture p Q (alternative V true) (Z x) * (1-t)) = _
    rw [h₀, one_mul, mul_comm]
  rw [← he]
  refine (hw t ht).congr fun n => ?_
  have hh : binary (P := fun _ => P) (versus D p) N false true n = against D p N n := by
    ext i w
    cases i <;> rfl
  rw [hh]

/-- Strictly between full disclosure and no information for any
nonzero signal law, including a mixture with an atom at zero. -/
theorem LocalLaw.interior (h : LocalLaw D p N Q V) (g : Null p R Z)
    (hv : ¬ V =ᵐ[Q] 0) :
    (∫ x, min (mixture p Q V (Z x)) 1 ∂R) ∈ Ioo (0 : ℝ) 1 := by
  have hp (x) := lt_min (mixture_pos p h.limit.aemeasurable_limit (Z x)) zero_lt_one
  have hi : Integrable (fun x => min (mixture p Q V (Z x)) 1) R :=
    (h.integrable g).inf (integrable_const (1 : ℝ))
  refine ⟨(integral_nonneg fun x => (hp x).le).lt_of_ne ?_, ?_⟩
  · intro he
    obtain ⟨x, hx⟩ := ((integral_eq_zero_iff_of_nonneg_ae (.of_forall fun x => (hp x).le)
      hi).mp he.symm).exists
    exact (hp x).ne' hx
  have ht := overlap g h
  have hu := integral_mono hi (integrable_const (1 : ℝ)) (fun _ => min_le_right _ _)
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hu
  refine hu.lt_of_ne fun he => hv ?_
  rw [he] at ht
  have hz := ht.const_sub 1
  simp only [sub_sub_cancel, sub_self] at hz
  have hm : Q.map V = Q.map (fun _ => (0 : Y → ℝ)) :=
    (identifies (P := fun _ => P) (M := fun _ => Q)
      (D := versus D p) (A := alternative V) h.versus_law false true).mp hz
  have hc : Q.map V {0}ᶜ = 0 := by
    rw [hm, Measure.map_apply measurable_const (measurableSet_singleton _).compl]
    simp
  rw [Measure.map_apply_of_aemeasurable h.limit.aemeasurable_limit
    (measurableSet_singleton _).compl] at hc
  exact hc

end Panel.Local

namespace Basin.Balanced

variable {I X : Type*} [Fintype I] [Nonempty I] [MeasurableSpace X]
  {q : Measure X} [IsProbabilityMeasure q] {D : I → Basin q} {Xs : ℕ → Ω → X}
  {b : ℕ × Ω → ℝ} {a : I → ℝ} {A : ∀ i, (D i).Atlas}
  {μ : Measure (ChartSpace A)} [IsProbabilityMeasure μ] {k : ℕ}
  (E : Balanced D Xs P b a) (K : Channel I Y ℝ)

omit [IsProbabilityMeasure q] in
/-- At every finite horizon, every exponential weight is positive. -/
theorem same (n : ℕ) (ω : Ω) : Same (baseline a K) ((E.report K n).row ω) :=
  fun y => (zero_iff K y).trans (zero_iff (a := E.cost (n, ω)) K y).symm

/-- Stochastic signal from the chart field. Use order two only
after cancellation of all first-order sensor contrasts. -/
def signal (A : ∀ i, (D i).Atlas) (a : I → ℝ) (K : Channel I Y ℝ) (k : ℕ)
    (z : ChartSpace A) (y : Y) :=
  if k = 1 then 2 * first A a K y z else second A a K y z z

theorem signal_continuous (A : ∀ i, (D i).Atlas) (a : I → ℝ) (k : ℕ) :
    Continuous (signal A a K k) := by
  refine continuous_pi fun y => ?_
  unfold signal
  by_cases h : k = 1
  · simp only [h, ite_true]
    exact (first A a K y).continuous.const_mul _
  simp only [ite_eq_right h]
  exact ChartLaw.quadratic_continuous _

variable (H : ChartLaw A Xs P μ) (hiid : IsIIDSample q Xs P)
  (hb : ResponseWindow (inProbability P) b)
  (hm : ∀ n, AEMeasurable (fun ω => b (n, ω)) P)

include H hiid

theorem nonzero_signal (hv : Visible A a K k) : ∀ᵐ z ∂μ, signal A a K k z ≠ 0 := by
  have hp : ∀ᵐ z ∂μ, 0 < information (baseline a K) (signal A a K k z) := by
    rcases hv with ⟨rfl, y, hy⟩ | ⟨rfl, _, y, hy⟩
    · exact linear_detected K H hy
    exact quadratic_detected K H hiid hy
  filter_upwards [hp] with z hz he
  simp [he, information] at hz

include hb hm

/-- A local asymptotic experiment with a possibly random budget
evaluated on the same field as the empirical free energy. -/
theorem adaptive (hv : Visible A a K k) (hN : Tendsto N atTop atTop)
    {d : ChartSpace A → ℝ} (hc : Continuous d)
    (hd : Tendsto (fun x => (N x.1 : ℝ) * b x ^ k - d (fields A Xs x.1 x.2))
      (inProbability P) (𝓝 0)) :
    LocalLaw (E.report K) (baseline a K) N μ (fun z => √(d z) • signal A a K k z) := by
  have hs : ∀ᶠ n in atTop, ∀ᵐ ω ∂P, Same (baseline a K) ((E.report K n).row ω) :=
    .of_forall fun n => .of_forall (E.same K n)
  have hl := signal_continuous K A a k
  rcases hv with ⟨rfl, _⟩ | ⟨rfl, he, _⟩
  · obtain ⟨hr, hu⟩ := E.linear_coupling K H hiid hb hm
    refine of_field hN hs H.limit hr hl hc hu ?_
    exact hd.congr' (hb.pos.mono fun x hx => by simp only [sq_sqrt hx.le, pow_one])
  obtain ⟨hr, hu⟩ := E.quadratic_coupling K H hiid hb hm he
  exact of_field hN hs H.limit hr hl hc hu hd

/-- A deterministic limiting budget does not require a deterministic
temperature or an independent training sample. -/
theorem critical (hv : Visible A a K k) (hN : Tendsto N atTop atTop)
    {d : ℝ} (hd : Tendsto (fun x => (N x.1 : ℝ) * b x ^ k) (inProbability P) (𝓝 d)) :
    LocalLaw (E.report K) (baseline a K) N μ (fun z => √d • signal A a K k z) := by
  have he := hd.sub_const d
  rw [sub_self] at he
  exact E.adaptive K H hiid hb hm hv hN (d := fun _ => d) continuous_const he

variable {α : Type*} [MeasurableSpace α] {R : Measure α} [IsProbabilityMeasure R]
  {Z : α → Y → ℝ} [MeasurableSpace Y] [MeasurableSingletonClass Y]

/-- The equal-prior overlap is twice the optimal error. This gives
its exact limit strictly inside the two detection thresholds. -/
theorem critical_error (hv : Visible A a K k) (hN : Tendsto N atTop atTop)
    {d : ℝ} (hd : Tendsto (fun x => (N x.1 : ℝ) * b x ^ k) (inProbability P) (𝓝 d))
    (hp : 0 < d) (g : Null (baseline a K) R Z) :
    let V := fun z => √d • signal A a K k z
    let e := ∫ x, min (mixture (baseline a K) μ V (Z x)) 1 ∂R
    Tendsto (fun n => 1 - tvDist (observations (E.report K) N n)
      (observations (fixed P (fun _ => baseline a K)) N n)) atTop (𝓝 e) ∧
      e ∈ Ioo (0 : ℝ) 1 := by
  have hl := E.critical K H hiid hb hm hv hN hd
  refine ⟨overlap g hl, hl.interior g fun he => ?_⟩
  obtain ⟨z, hz, he'⟩ := ((nonzero_signal K H hiid hv).and he).exists
  exact (smul_ne_zero (sqrt_pos.mpr hp).ne' hz) he'

/-- Estimated versus fixed-selection readers converge to this
risk profile. Apply `RiskLimit.deficiency` to any two readers. -/
theorem adaptive_risks (hv : Visible A a K k) (hN : Tendsto N atTop atTop)
    {d : ChartSpace A → ℝ} (hc : Continuous d)
    (hd : Tendsto (fun x => (N x.1 : ℝ) * b x ^ k - d (fields A Xs x.1 x.2))
      (inProbability P) (𝓝 0)) (g : Null (baseline a K) R Z) :
    Channel.TwoState.RiskLimit (against (E.report K) (baseline a K) N) atTop
      (Local.curve (baseline a K) μ (fun z => √(d z) • signal A a K k z) R Z) :=
  (E.adaptive K H hiid hb hm hv hN hc hd).curve_limit g

end Basin.Balanced
end Rati.SLT.Phase

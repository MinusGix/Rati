/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.ParameterLaw
import RatiSLT.Analytic.Selection

/-!
# Within-basin posteriors through a random phase selection

The Gaussian field controls both the phase that wins and the
distribution of parameters in it. Retaining the field through
successive maximizers is necessary even for the conditional laws
in two perfectly tied basins. No assumption on observation
cardinality, nonsingularity or independent fluctuations is made.
-/

noncomputable section
namespace Rati.SLT.Phase.Basin

open MeasureTheory ProbabilityTheory Filter Topology Real Set SingularLearningTheory Function

open Gibbs
attribute [local instance] WeakLaws.weakMetric WeakLaws.secondCountable WeakLaws.borelSpace

variable {I X Ω Ω' : Type*} [MeasurableSpace X] [MeasurableSpace Ω] [MeasurableSpace Ω']
  {q : Measure X} [IsProbabilityMeasure q] {P : Measure Ω} [IsProbabilityMeasure P]
  {Q : Measure Ω'} [IsProbabilityMeasure Q] {Xs : ℕ → Ω → X}
  {β : ℝ} {b : ℕ × Ω → ℝ} (D : I → Basin q) (a : I)
  (A : ∀ i, (D i).Atlas)

section Fields
variable {J : Type*} [Finite I] [Finite J] (g : J → X → ℝ)
  (c : I → ℕ × Ω → ℝ) (hiid : IsIIDSample q Xs P)
  (hg : ∀ j, Measurable (g j)) (h₂ : ∀ j, MemLp (g j) 2 q)
  {d : I → ℝ} (hd : ∀ i, 0 < d i) (hm : ∀ i n, AEMeasurable (fun ω => c i (n, ω)) P)
  (hc : ∀ i, Tendsto (c i) (inProbability P) (𝓝 (d i)))

/-- Read the signed chart coordinates of the common empirical
process. The extra observation blocks contain the reference scores. -/
def signedFields :
    let R := responses D g c A hiid hg h₂ hd hm hc
    C(LocalField.Domain (fun k => (R k).block), ℝ) → ChartSpace A :=
  fun z i => -((A i).R.toChartFunctions (LocalField.restrict
    (fun k => (responses D g c A hiid hg h₂ hd hm hc k).block) (.inr i) z))

omit [Finite I] [Finite J] in
theorem signedFields_continuous : Continuous (signedFields D A g c hiid hg h₂ hd hm hc) :=
  continuous_pi fun i => ((A i).R.toResolutionAtlas.continuous_toChartFunctions.comp
    (LocalField.continuous_restrict
      (fun k => (responses D g c A hiid hg h₂ hd hm hc k).block) (.inr i))).neg

/-- A common field couples the reference statistics, the order-one
free energy corrections and the locations inside every basin. -/
theorem coupled_fields :
    let R := responses D g c A hiid hg h₂ hd hm hc
    let F := fun k => (R k).block
    ∃ (Q : Measure C(LocalField.Domain F, ℝ)) (_ : IsProbabilityMeasure Q)
      (E : EmpiricalProcessLimit q (LocalField.observations F) Xs P Q),
        TendstoInDistribution (fun n ω => (fluctuations D g c Xs n ω, fields A Xs n ω))
          atTop (fun ω => (Response.evaluate R (E.Ψlim ω),
            signedFields D A g c hiid hg h₂ hd hm hc (E.Ψlim ω))) (fun _ => P) Q := by
  let R := responses D g c A hiid hg h₂ hd hm hc
  let F := fun k => (R k).block
  obtain ⟨Q,hQ,E,h⟩ := Response.joint_input R hiid
  let H := signedFields D A g c hiid hg h₂ hd hm hc
  have hH : Continuous H := signedFields_continuous D A g c hiid hg h₂ hd hm hc
  have hf (n : ℕ) : ∀ᵐ ω ∂P, H (E.Ψ n ω) = fields A Xs n ω := by
    filter_upwards [E.Ψ_ae_eq n] with ω hw
    funext i
    exact ((A i).lift_field (U := LocalField.restrict F (.inr i) (E.Ψ n ω))
      (fun u => hw ⟨.inr i, u⟩)).symm
  have ht := h.continuous_comp (continuous_fst.prodMk (hH.comp continuous_snd))
  refine ⟨Q,hQ,E,ht.congr (fun n => ?_) .rfl⟩
  filter_upwards [hf n] with ω hω
  exact Prod.ext rfl hω

omit [Finite I] [Finite J] in
/-- The same signed field that is used in a location kernel supplies
the order-one random correction to the free energy. -/
theorem signedFields_terminal :
    let R := responses D g c A hiid hg h₂ hd hm hc
    ∀ (z : C(LocalField.Domain (fun k => (R k).block), ℝ)) (i : I),
      Response.evaluate R z (.inr i) =
        (A i).terminal (d i) (signedFields D A g c hiid hg h₂ hd hm hc z i) := by
  intros
  rfl

end Fields

variable [Fintype I] [Nonempty I]

namespace TiltProfile

variable (u : TiltProfile I)

private theorem effective (hp : 0 < β) (hb : Tendsto b (inProbability P) (𝓝 β)) :
    Tendsto (fun x => x.1 * b x) (inProbability P) atTop :=
  (tendsto_natCast_atTop_atTop.comp horizon).atTop_mul_pos hp hb

/-- Select the full law of basin weights, centered total energy,
and the conditional parameter distributions, carrying the same
dependent chart field through all ties. -/
theorem select_locations
    (hiid : IsIIDSample q Xs P) (hint : ∀ i, Integrable (D i).reference q)
    (h₂ : ∀ i, MemLp ((D i).contrast (D a)) 2 q) (hβ : 0 < β)
    (hm : ∀ n, AEMeasurable (fun ω => b (n, ω)) P) (hb : Tendsto b (inProbability P) (𝓝 β))
    {Z : Ω' → I ⊕ I → ℝ} {W : Ω' → ChartSpace A}
    (h : TendstoInDistribution (fun n ω => (readings D a b Xs n ω, fields A Xs n ω))
      atTop (fun ω => (Z ω, W ω)) (fun _ => P) Q) :
    TendstoInDistribution
      (fun n ω => (u.result D b Xs n ω, locations D (fun _ => b) Xs n ω))
      atTop (fun ω => (u.law D β (Z ω), kernels A (fun _ => β) (W ω)))
      (fun _ => P) Q := by
  have h' := h.prodMk_of_tendstoInMeasure_const _ _ _ (tendsto_inProbability_iff.mp hb) hm
  let f (x : ((I ⊕ I → ℝ) × ChartSpace A) × ℝ) := ((x.1.1, x.2), x.1.2)
  have hf : Continuous f := (continuous_fst.fst.prodMk continuous_snd).prodMk continuous_fst.snd
  have hr : Continuous u.terminal :=
    continuous_pi fun _ => continuous_const.sub ((continuous_apply _).comp continuous_fst)
  have h'' := h'.continuous_comp hf
  have hZ := h.continuous_comp continuous_fst
  have hs := Layer.selection_joint
    (Y := fun n ω => (readings D a b Xs n ω, b (n, ω))) (Z := fun y => (Z y, β))
    (U := fields A Xs) (V := W) h'' (u.separated D) hr
    (u.exact_ties D a hiid hint h₂ (Z := Z) (b := b) hZ hβ)
  have hw := hs.congr (Y := fun n ω => (u.result D b Xs n ω, fields A Xs n ω))
    (T := fun ω => (u.law D β (Z ω), W ω))
    (fun n => ae_of_all P fun ω => congrArg (fun v => (v, fields A Xs n ω))
      (u.result_eq D a hint b Xs n ω)) .rfl
  have hk := hw.continuous_comp
    (continuous_fst.prodMk ((continuous_kernels A (fun _ => β)).comp continuous_snd))
  refine WeakLaws.close_law hk (fun n => (hw.forall_aemeasurable n).fst.prodMk
    (measurable_locations hiid (fun _ => hm) n)) ?_
  simpa only [comp_apply, Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
    using! locations_error A hiid (fun _ => hb) (fun _ => effective hβ hb)

/-- The terminal joint probability is intrinsic. The resolution, the
anchor for the contrast scores, and the space carrying the Gaussian
limit may all be changed at once. The centered energy is the same
sample statistic for both choices. -/
theorem spatial_unique {Ω'' : Type*} [MeasurableSpace Ω''] {Q' : Measure Ω''}
    [IsProbabilityMeasure Q'] (a' : I) (A' : ∀ i, (D i).Atlas)
    (hiid : IsIIDSample q Xs P) (hint : ∀ i, Integrable (D i).reference q)
    (h₂ : ∀ i, MemLp ((D i).contrast (D a)) 2 q)
    (h₂' : ∀ i, MemLp ((D i).contrast (D a')) 2 q) (hβ : 0 < β)
    (hm : ∀ n, AEMeasurable (fun ω => b (n, ω)) P) (hb : Tendsto b (inProbability P) (𝓝 β))
    {Z : Ω' → I ⊕ I → ℝ} {W : Ω' → ChartSpace A}
    {Z' : Ω'' → I ⊕ I → ℝ} {W' : Ω'' → ChartSpace A'}
    (h : TendstoInDistribution (fun n ω => (readings D a b Xs n ω, fields A Xs n ω))
      atTop (fun ω => (Z ω, W ω)) (fun _ => P) Q)
    (h' : TendstoInDistribution (fun n ω => (readings D a' b Xs n ω, fields A' Xs n ω))
      atTop (fun ω => (Z' ω, W' ω)) (fun _ => P) Q') :
    Q.map (fun ω => (u.law D β (Z ω), kernels A (fun _ => β) (W ω))) =
      Q'.map (fun ω => (u.law D β (Z' ω), kernels A' (fun _ => β) (W' ω))) :=
  tendstoInDistribution_unique _
    (u.select_locations D a A hiid hint h₂ hβ hm hb h)
    (u.select_locations D a' A' hiid hint h₂' hβ hm hb h')

end TiltProfile

/-- A complete spatial version of the competing-singularity law.
One common empirical process produces the scalar scores and all the
signed fields, simultaneously for every prior profile. The hypotheses
on the reference likelihoods allow different optimal distributions. -/
theorem full_parameter_limit (hiid : IsIIDSample q Xs P)
    (hint : ∀ i, Integrable (D i).reference q) (h₂ : ∀ i, MemLp ((D i).contrast (D a)) 2 q)
    (hβ : 0 < β) (hm : ∀ n, AEMeasurable (fun ω => b (n, ω)) P)
    (hb : Tendsto b (inProbability P) (𝓝 β)) :
    let g := fun i => (D i).contrast (D a)
    let hg := fun i => (D i).measurable_reference.sub (D a).measurable_reference
    let R := responses D g (fun _ => b) A hiid hg h₂ (fun _ => hβ) (fun _ => hm) (fun _ => hb)
    let F := fun k => (R k).block
    ∃ (Q : Measure C(LocalField.Domain F, ℝ)) (_ : IsProbabilityMeasure Q)
      (E : EmpiricalProcessLimit q (LocalField.observations F) Xs P Q),
      let Z := Response.evaluate R ∘ E.Ψlim
      let W := signedFields D A g (fun _ => b) hiid hg h₂
        (fun _ => hβ) (fun _ => hm) (fun _ => hb) ∘ E.Ψlim
      TendstoInDistribution (fun n ω => (readings D a b Xs n ω, fields A Xs n ω))
        atTop (fun ω => (Z ω, W ω)) (fun _ => P) Q ∧
      ∀ u : TiltProfile I, TendstoInDistribution
        (fun n ω => (u.result D b Xs n ω, locations D (fun _ => b) Xs n ω)) atTop
        (fun ω => (u.law D β (Z ω), kernels A (fun _ => β) (W ω))) (fun _ => P) Q := by
  obtain ⟨Q,hQ,E,h⟩ := coupled_fields D A (fun i => (D i).contrast (D a))
    (fun _ => b) hiid (fun i => (D i).measurable_reference.sub (D a).measurable_reference)
    h₂ (fun _ => hβ) (fun _ => hm) (fun _ => hb)
  exact ⟨Q,hQ,E,h,fun u => u.select_locations D a A hiid hint h₂ hβ hm hb h⟩

section Cooling

omit [Fintype I] [Nonempty I] in
/-- An arbitrary weak limit can retain every conditional law under
cooling. The weights may still genuinely fluctuate. -/
theorem cooling_joint [Finite I] {F : Type*} [MetricSpace F] [MeasurableSpace F] [BorelSpace F]
    [SecondCountableTopology F] {Y : ℕ → Ω → F} {Z : Ω' → F}
    {c : I → ℕ × Ω → ℝ} (hiid : IsIIDSample q Xs P)
    (hm : ∀ i n, AEMeasurable (fun ω => c i (n, ω)) P)
    (hb : ∀ i, Tendsto (c i) (inProbability P) (𝓝 0))
    (ht : ∀ i, Tendsto (fun x => x.1 * c i x) (inProbability P) atTop)
    (h : TendstoInDistribution Y atTop Z (fun _ => P) Q) :
    TendstoInDistribution (fun n ω => (Y n ω, locations D c Xs n ω)) atTop
      (fun ω => (Z ω, fun i => (A i).kernel 0)) (fun _ => P) Q := by
  let := Fintype.ofFinite I
  let k : Locations D := fun i => (A i).kernel 0
  have hk : Tendsto (fun x : ℕ × Ω => locations D c Xs x.1 x.2) (inProbability P) (𝓝 k) :=
    tendsto_pi_nhds.mpr fun i => (A i).parameter_cooling hiid (hb i) (ht i)
  have hg := h.continuous_comp (continuous_id.prodMk (continuous_const (y := k)))
  refine WeakLaws.close_law hg (fun n => (h.forall_aemeasurable n).prodMk
    (measurable_locations hiid hm n)) ?_
  simpa only [comp_apply, id_eq, Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_comm k]
    using! (tendsto_iff_dist_tendsto_zero.mp hk)

omit [Fintype I] [Nonempty I] in
theorem root_band {m M : ℝ} (hm : 0 < m)
    (h : ∀ᶠ x in inProbability P, b x * √x.1 ∈ Icc m M) :
    Tendsto b (inProbability P) (𝓝 0) ∧
      Tendsto (fun x => x.1 * b x) (inProbability P) atTop := by
  have hn : Tendsto (fun x => √(x.1 : ℝ)) (inProbability P) atTop :=
    tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp horizon)
  constructor
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      ((tendsto_const_nhds (x := m)).div_atTop hn)
      ((tendsto_const_nhds (x := M)).div_atTop hn) ?_ ?_
    · filter_upwards [h, hn.eventually_gt_atTop 0] with x hx hp
      exact (div_le_iff₀ hp).mpr hx.1
    · filter_upwards [h, hn.eventually_gt_atTop 0] with x hx hp
      exact (le_div_iff₀ hp).mpr hx.2
  · refine tendsto_atTop_mono' _ ?_ (hn.const_mul_atTop hm)
    filter_upwards [h] with x hx
    refine (mul_le_mul_of_nonneg_right hx.1 (sqrt_nonneg _)).trans_eq ?_
    rw [mul_assoc, mul_self_sqrt (Nat.cast_nonneg _), mul_comm]

open Frequencies

variable [Fintype X] [Nonempty X] [MeasurableSingletonClass X]
  {Z : Ω' → X → ℝ} {u : ℕ → Ω → ℝ} {r : (X → ℝ) → ℝ}

/-- At the feedback-controlled square-root transition, the random
weights on champion basins coexist with deterministic conditional
location laws. -/
theorem controlled_parameters (hiid : IsIIDSample q Xs P) (h : Bridge q Xs P Z Q)
    (ha : TemperatureRule r) (hu : ∀ n, AEMeasurable (u n) P)
    (he : TendstoInMeasure P (fun n ω => u n ω * √n - r (Frequencies.fluctuation q Xs n ω))
      atTop (fun _ => 0)) (v : I → ℝ) :
    TendstoInDistribution (fun n ω => (trajectory D Xs ω (fun k => u k ω) v n,
      locations D (fun _ x => u x.1 x.2) Xs n ω)) atTop
        (fun ω => (criticalMass D v (r (Z ω) • Z ω), fun i => (A i).kernel 0)) (fun _ => P) Q := by
  obtain ⟨m,hm,M,-,ε,hε,hb⟩ := ha.bounds
  have ht := ((tendsto_inProbability_iff (f := fun x =>
    u x.1 x.2 * √x.1 - r (Frequencies.fluctuation q Xs x.1 x.2))).mpr he).abs
  rw [abs_zero] at ht
  obtain ⟨hc,hs⟩ := root_band (P := P) (b := uncurry u) hm
    ((ht.eventually_lt_const hε).mono fun _ hx => hb _ _ hx)
  exact cooling_joint D A (c := fun _ => uncurry u) hiid (fun _ => hu)
    (fun _ => hc) (fun _ => hs) (controlled_weak D hiid h ha hu he v)

end Cooling

end Rati.SLT.Phase.Basin

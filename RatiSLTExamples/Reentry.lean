/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.Interpolation
import RatiSLTExamples.SignalParity

/-!
# Repeated and synchronized singular switches

Two normal crossings can have unequal losses, learning coefficients
and multiplicities, yet exhibit any prescribed finite pattern of
crossovers and tangencies. All the priors are fixed before sampling.
An independent choice of sign in each component keeps the population
geometry but makes the empirical switches move together. At *every*
positive population tie, including multiple contacts, the sample
majority decides the ordering exactly at each sample size.

The reference likelihood on the support of the data is constant in
each component. Randomness here is due to the singular regions.
-/

noncomputable section
namespace Rati.SLT

open Phase Basin Signal Filter MeasureTheory ProbabilityTheory Real Set Topology
open SingularLearningTheory
open scoped ENNReal

namespace Signal

/-- Reverse the conditional preference. The optimal loss and the
entire population excess loss are unchanged. -/
def Model.reverse (M : Model) : Model where
  d := M.d
  u := -M.u
  W := M.W
  w₀ := M.w₀
  φ := M.φ
  lam := M.lam
  m := M.m
  geometry := {
    analytic := fun w hw => (M.geometry.analytic w hw).neg
    nontrivial := by
      obtain ⟨v, hv⟩ := M.geometry.nontrivial
      exact ⟨v, neg_ne_zero.mpr hv⟩
    bounded := fun w hw => by simpa only [Pi.neg_apply, abs_neg] using M.geometry.bounded w hw
    compact := M.geometry.compact
    semi := M.geometry.semi
    mem := M.geometry.mem
    zero := by simp [M.geometry.zero] }
  prior := M.prior
  germ := M.germ
  scaling := by simpa only [Pi.neg_apply, neg_sq] using M.scaling

namespace Reentry

variable {B C : Basin q} {b : Bool} {n : ℕ} {t : ℝ}

/-- Sign of a vote in favor of b. -/
def vote (b : Bool) (x : Observation) : ℝ := if x.2 = b then 1 else -1

def balance (b : Bool) (n : ℕ) (ω : ℕ → Bool) :=
  ∑ i ∈ Finset.range n, vote b (sample i ω)

theorem balance_flip (b : Bool) (n : ℕ) (ω : ℕ → Bool) :
    balance (!b) n ω = -balance b n ω := by
  rw [balance, balance, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  unfold vote
  cases b <;> cases (sample i ω).2 <;> norm_num

theorem vote_mean (b : Bool) : ∫ x, vote b x ∂q = 0 := by
  rw [integral_q]
  cases b <;> norm_num [vote]

theorem vote_clt (b : Bool) :
    TendstoInDistribution (fun (n : ℕ) ω => (√n)⁻¹ * balance b n ω) atTop id (fun _ => P)
      (gaussianReal 0 1) := by
  have hv : Var[vote b; q] = 1 := by
    rw [variance_of_integral_eq_zero (measurable_of_countable _).aemeasurable
      (vote_mean b), integral_q]
    cases b <;> norm_num [vote]
  simpa only [vote_mean, hv, mul_zero, sub_zero, toNNReal_one, balance] using
    centered_clt (measurable_of_countable _) (Signal.memLp (vote b) 2) iid

theorem majority_half (b : Bool) :
    Tendsto (fun n => P.real {ω | 0 < balance b n ω}) atTop (𝓝 (1/2)) := by
  refine (probability_positive one_ne_zero (vote_clt b)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  refine congrArg P.real (Set.ext fun ω => ?_)
  exact mul_pos_iff_of_pos_left (by positivity : 0 < (√(n:ℝ))⁻¹)

/-- The reference is flat, and the whole model assigns at least its
reference likelihood to the favored outcome. -/
structure Favors (B : Basin q) (b : Bool) : Prop where
  flat : ∀ a, B.reference (true, a) = -B.loss
  sign : ∀ w ∈ B.W, logDensityRatio B.p B.w₀ (true, b) w ≤ 0

variable (B) in
theorem valid (n : ℕ) (ω : ℕ → Bool) : B.Valid sample (n, ω) :=
  ⟨fun i _ => at_support B.standing.pos (ω i),
    (continuousOn_finsetSum _ (fun i _ => at_support B.standing.continuousOn
      (ω i))).div_const _⟩

local notation "K" => excessLoss q B.p B.w₀
local notation "μ" => priorMeasure B.φ B.W

variable (B) in
private theorem positive_excess : ∃ᵐ w ∂μ, 0 < K w := by
  by_contra hh
  rw [not_frequently] at hh
  have he : K =ᵐ[μ] 0 := by
    filter_upwards [hh, B.prior_mem] with w hw h
    exact le_antisymm (le_of_not_gt hw) (B.standing.rfv.excessLoss_nonneg _ h)
  have ht := B.population_moment.eventually (lt_mem_nhds
    (mul_pos B.positive_type.1 B.amplitude_pos))
  obtain ⟨t, ht⟩ := ht.exists
  have hz : (∫ w, K w * exp (-(t * K w)) ∂μ) = 0 :=
    integral_eq_zero_of_ae (he.mono fun w hw => by simp [hw])
  rw [hz, mul_zero] at ht
  exact lt_irrefl _ ht

namespace Favors

variable (h : Favors B b)

theorem shift {f : ℝ → ℝ} (h : Favors B b) (hf : Interpolation.Bump B.loss f) :
    Favors (B.shift hf) b := ⟨h.flat, h.sign⟩

theorem signed {M : Model} (c : ℝ)
    (hu : ∀ w ∈ M.W, 0 ≤ if b then M.u w else -M.u w) :
    Favors (M.basin c) b := by
  constructor
  · intro a
    rw [Model.loss]
    change log (p M.u c M.w₀ (true, a)) = _
    rw [reference M.geometry.zero, log_div (exp_ne_zero _) two_ne_zero, log_exp]
    ring
  intro w hw
  change logDensityRatio (p M.u c) M.w₀ (true, b) w ≤ 0
  erw [ratio M.geometry.zero, neg_nonpos]
  exact log_nonneg (le_add_of_nonneg_right (by
    have hv := hu w hw
    cases b <;> simp at hv ⊢ <;> linarith))

include h

theorem fit (hn : 0 < n) (ω : ℕ → Bool) : B.fit sample (n, ω) = B.loss := by
  have he (i) : log (B.p B.w₀ (sample i ω)) = -B.loss := h.flat (ω i)
  simp only [Basin.fit, empiricalNegativeLogLikelihood, he, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul]
  field_simp

theorem positive (w : Fin B.d → ℝ) (hw : w ∈ B.W) :
    K w ≤ B.centeredLog (true, b) w := by
  unfold centeredLog
  linarith [h.sign w hw]

omit h in
theorem vote_eq (b : Bool) (a : Bool) (w : Fin B.d → ℝ) :
    B.centeredLog (true, a) w = vote b (true, a) * B.centeredLog (true, b) w := by
  have he : K w = logDensityRatio B.p B.w₀ (true, true) w / 2 +
      logDensityRatio B.p B.w₀ (true, false) w / 2 := integral_q _
  cases a <;> cases b <;> simp only [centeredLog, he, vote, Bool.false_eq_true,
    Bool.true_eq_false, ite_false, ite_true] <;> ring

omit h in
variable (B) in
theorem sample_eq (b : Bool) (hn : 0 < n) (ω : ℕ → Bool)
    (w : Fin B.d → ℝ) :
    empiricalExcessLoss B.p B.w₀ sample n ω w =
      K w - (balance b n ω / n) * B.centeredLog (true, b) w := by
  rw [eq_sub_iff_add_eq, empiricalExcessLoss, div_mul_eq_mul_div, ← add_div,
    div_eq_iff (by positivity : (n:ℝ) ≠ 0), balance, Finset.sum_mul, ← Finset.sum_add_distrib]
  have he (i : ℕ) : logDensityRatio B.p B.w₀ (sample i ω) w +
      vote b (sample i ω) * B.centeredLog (true, b) w = K w := by
    rw [sample, ← vote_eq b (ω i) w, centeredLog]
    ring
  simp only [he, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

theorem reading_pos (t : ℝ) : 0 < B.reading t (true, b) := by
  rw [reading, equilibrium, integral_expMeasure_eq_ratio _ (B.excess_measurable.const_mul _)]
  refine div_pos ?_ (integral_prior_pos (B := B) B.standing.conditionI.continuousOn_K _)
  have hc := B.standing.conditionI.continuousOn_K
  have hi : Integrable (fun w => B.centeredLog (true, b) w * exp (-(t * K w))) μ :=
    B.integrable_prior ((hc.sub (at_support B.standing.continuousOn b)).mul
      (continuous_exp.comp_continuousOn (continuousOn_const.mul hc).neg))
  refine (integral_pos_iff_support_of_nonneg_ae ?_ hi).mpr ?_
  · filter_upwards [B.prior_mem] with w hw
    exact mul_nonneg ((B.standing.rfv.excessLoss_nonneg _ hw).trans (h.positive w hw))
      (exp_pos _).le
  · refine lt_of_le_of_ne bot_le (Ne.symm (frequently_ae_iff.mp ?_))
    exact ((positive_excess B).and_eventually B.prior_mem).mono fun w hw =>
      (mul_pos (hw.1.trans_le (h.positive w hw.2)) (exp_pos _)).ne'

/-- Energy as a function of the empirical excess vote fraction. -/
def sweep (B : Basin q) (b : Bool) (t u : ℝ) :=
  B.curve (fun w => excessLoss q B.p B.w₀ w - u * B.centeredLog (true, b) w) B.loss t

omit h in
theorem sweep_zero (B : Basin q) (b : Bool) (t : ℝ) :
    sweep B b t 0 = B.profileEnergy t := by simp [sweep, profileEnergy]

theorem empirical (hn : 0 < n) (ω : ℕ → Bool) (t : ℝ) :
    B.sampleEnergy sample (n, ω) t = sweep B b t (balance b n ω / n) := by
  rw [(valid B n ω).sampleEnergy_eq hn, h.fit hn, sweep]
  exact congrArg (fun k => B.curve k B.loss t) (funext (sample_eq B b hn ω))

/-- Strictness comes from positive excess loss on a set of positive
prior measure. Neither the zero locus nor vanishing prior densities
can make the order weak. -/
theorem strict (ht : 0 < t) : StrictAnti (sweep B b t) := by
  let k u w := K w - u * B.centeredLog (true, b) w
  let g u w := exp (-(t * k u w))
  have hc (u) : ContinuousOn (k u) B.W :=
    B.standing.conditionI.continuousOn_K.sub (continuousOn_const.mul
      (B.standing.conditionI.continuousOn_K.sub (at_support B.standing.continuousOn b)))
  have hi (u) : Integrable (g u) μ := integral_prior_exp (B := B) (hc u) t
  intro u v huv
  have he : 0 < ∫ w, g v w - g u w ∂μ := by
    refine (integral_pos_iff_support_of_nonneg_ae ?_ ((hi v).sub (hi u))).mpr ?_
    · filter_upwards [B.prior_mem] with w hw
      apply sub_nonneg.mpr
      exact exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left
        (sub_le_sub_left (mul_le_mul_of_nonneg_right huv.le
          ((B.standing.rfv.excessLoss_nonneg _ hw).trans (h.positive w hw))) _) ht.le))
    refine lt_of_le_of_ne bot_le (Ne.symm (frequently_ae_iff.mp ?_))
    refine ((positive_excess B).and_eventually B.prior_mem).mono fun w hw => ?_
    exact (sub_pos.mpr (exp_lt_exp.mpr (neg_lt_neg (mul_lt_mul_of_pos_left
      (sub_lt_sub_left (mul_lt_mul_of_pos_right huv
        (hw.1.trans_le (h.positive w hw.2))) _) ht)))).ne'
  rw [integral_sub (hi v) (hi u)] at he
  exact sub_lt_sub_left (log_lt_log
    (integral_prior_pos (B := B) (hc u) t) (sub_pos.mp he)) _

variable (g : Favors C (!b))

include g

/-- Exact majority law on every sample. It holds simultaneously at
all positive powers, with no regularity assumption on the tie. -/
theorem majority (ht : 0 < t) (hn : 0 < n) (ω : ℕ → Bool) :
    (B.sampleDiagram C sample (n, ω) t < B.diagram C t ↔ 0 < balance b n ω) ∧
    (B.sampleDiagram C sample (n, ω) t = B.diagram C t ↔ balance b n ω = 0) ∧
    (B.diagram C t < B.sampleDiagram C sample (n, ω) t ↔ balance b n ω < 0) := by
  let G u := sweep B b t u - sweep C (!b) t (-u)
  have ha : StrictAnti G := fun _ _ hu =>
    sub_lt_sub (h.strict ht hu) (g.strict ht (neg_lt_neg hu))
  have he : B.sampleDiagram C sample (n, ω) t = G (balance b n ω / n) := by
    rw [sampleDiagram, Pi.sub_apply, h.empirical hn, g.empirical hn, balance_flip, neg_div]
  have hz : B.diagram C t = G 0 := by simp [G, sweep_zero, diagram]
  have hp : 0 < (n:ℝ) := by positivity
  rw [he, hz, ha.lt_iff_gt, ha.injective.eq_iff, ha.lt_iff_gt, lt_div_iff₀ hp,
    div_eq_iff hp.ne', div_lt_iff₀ hp, zero_mul]
  exact ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩

/-- One vote determines all the listed posterior rankings jointly.
In particular, even arbitrarily many ties are resolved the same way
with limiting probability one half. -/
theorem ties_half {J : Type*} [Nonempty J] {t : J → ℝ}
    (ht : ∀ j, 0 < t j) (he : ∀ j, B.diagram C (t j) = 0) :
    Tendsto (fun n => P.real {ω | ∀ j, B.sampleEnergy sample (n, ω) (t j) <
      C.sampleEnergy sample (n, ω) (t j)}) atTop (𝓝 (1/2)) := by
  refine (majority_half b).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  refine congrArg P.real (Set.ext fun ω => ?_)
  have hh (j) := (h.majority g (ht j) hn ω).1
  simp only [he, sampleDiagram, Pi.sub_apply, sub_neg] at hh
  exact ⟨fun hb j => (hh j).mpr hb, fun hw => (hh (Classical.arbitrary J)).mp (hw _)⟩

omit g in
theorem opposite (t : ℝ) : B.reading t (true, !b) = -B.reading t (true, b) := by
  have he := B.mean_reading t
  rw [integral_q] at he
  cases b <;> simp only [Bool.not_false, Bool.not_true] <;> linarith

/-- Every crossing has a nondegenerate sampling fluctuation, even
when the two reference log likelihoods have zero variance. -/
theorem variance_pos (t : ℝ) : 0 < Var[B.equilibriumContrast C t; q] := by
  refine lt_of_le_of_ne (variance_nonneg _ _) ?_
  intro he
  have ha := ae_eq_integral_of_variance_eq_zero
    (Signal.memLp (B.equilibriumContrast C t) 2) he.symm
  have hv := at_support ha b
  change B.contrast C (true, b) + (B.reading t (true, b) - C.reading t (true, b)) =
    ∫ x, B.equilibriumContrast C t x ∂q at hv
  have hc := g.opposite t
  rw [Bool.not_not] at hc
  rw [contrast, Pi.sub_apply, h.flat, g.flat, hc,
    equilibrium_mean Integrable.of_finite Integrable.of_finite] at hv
  linarith [h.reading_pos t, g.reading_pos t]

end Favors
end Reentry
end Signal

namespace NormalCrossing.Monomial
open Signal.Reentry

variable {d e : ℕ} (k r : Fin (d + 2) → ℕ) (l s : Fin (e + 2) → ℕ)

/-- Both signs have the same full support in loss space. -/
def orientation (b : Bool) := if b then model k r else (model k r).reverse

def width := -log (3/4) / 2

theorem width_pos : 0 < width := by
  exact half_pos (neg_pos.mpr (log_neg (by norm_num) (by norm_num)))

private theorem range_of_path {M : Model} (c : ℝ) (u : ℝ → Fin M.d → ℝ)
    (hc : Continuous u) (hm : MapsTo u (Icc 0 1) M.W)
    (h₀ : M.u (u 0) = 0) (h₁ : M.u (u 1) ^ 2 = 1)
    (hw : ∀ x ∈ Ioo (0 : ℝ) 1, M.W ∈ 𝓝 (u x))
    (hp : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < M.φ (u x)) :
    Ioo (log 2 + c) (log 2 + c + width) ⊆ (M.basin c).lossLaw.support := by
  let L := (M.basin c).totalLoss
  have hh : ContinuousOn (L ∘ u) (Icc 0 1) :=
    (M.basin c).totalLoss_continuous.comp hc.continuousOn hm
  have he (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
      (L ∘ u) x = log 2 + c + -log (1 - (M.u (u x) / 2)^2) / 2 := by
    exact congrArg₂ (· + ·) (M.loss c)
      (Signal.excess M.geometry.zero (M.geometry.subset (hm hx)) c)
  have h0 : (L ∘ u) 0 = log 2 + c := by
    simp [he 0 (left_mem_Icc.mpr zero_le_one), h₀]
  have h1 : (L ∘ u) 1 = log 2 + c + width := by
    rw [he 1 (right_mem_Icc.mpr zero_le_one), div_pow, h₁, width]
    norm_num
  intro y hy
  rw [← h1, ← h0] at hy
  obtain ⟨x, hx, rfl⟩ := intermediate_value_Ioo zero_le_one hh hy
  exact density_support (hw x hx) (M.prior.continuousOn.continuousAt (hw x hx))
    (hp x hx) (M.basin c).totalLoss_measurable
    ((M.basin c).totalLoss_continuous.continuousAt (hw x hx))

theorem support_range (c : ℝ) (b : Bool) :
    Ioo (log 2 + c) (log 2 + c + width) ⊆
      ((orientation k r b).basin c).lossLaw.support := by
  let u (x : ℝ) : Fin (d+2) → ℝ := fun _ => x
  have hc : Continuous u := continuous_pi fun _ => continuous_id
  have hm : MapsTo u (Icc 0 1) (NormalCrossing.cube d) :=
    fun _ hx _ _ => ⟨(by norm_num : (-1:ℝ) ≤ 0).trans hx.1, hx.2⟩
  have hw (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : NormalCrossing.cube d ∈ 𝓝 (u x) := by
    have ho : IsOpen (univ.pi fun _ : Fin (d+2) => Ioo (0 : ℝ) 1) :=
      isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo
    refine mem_of_superset (ho.mem_nhds (show u x ∈ _ from fun _ _ => hx)) fun w h i hi =>
      ⟨(by norm_num : (-1:ℝ) ≤ 0).trans (h i hi).1.le, (h i hi).2.le⟩
  have hp (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : 0 < density r (u x) :=
    Finset.prod_pos fun _ _ => pow_pos (pow_pos hx.1 2) _
  have hz : signal k (u 0) = 0 := (signal_geometry k).zero
  have he : signal k (u 1) = 1 := by simp [signal, u]
  cases b
  · exact range_of_path (M := (model k r).reverse) c u hc hm
      (show -signal k (u 0) = 0 by rw [hz, neg_zero])
      (show (-signal k (u 1))^2 = 1 by rw [he]; norm_num) hw hp
  exact range_of_path (M := model k r) c u hc hm hz
    (show signal k (u 1)^2 = 1 by rw [he, one_pow]) hw hp

/-- Normalized and strictly misspecified even after the smooth change
of prior. The singularity type of the original crossing is retained. -/
theorem shifted_model (M : Model) {c : ℝ} (hc : 0 < c) {f : ℝ → ℝ}
    (hf : Interpolation.Bump (M.basin c).loss f) :
    let B := (M.basin c).shift hf
    (∀ w ∈ B.W, (∀ x, 0 ≤ B.p w x) ∧ ∑ x, B.p w x = 1 ∧
      ¬ ∀ x, ENNReal.ofReal (B.p w x) = q {x}) ∧
    IsSingularityType (excessLoss q B.p B.w₀) B.φ B.W M.lam M.m := by
  intro B
  exact ⟨fun w hw => ⟨Signal.nonneg hc.le (M.geometry.bounded w hw), normalized _ _ _,
    misspecified hc M.u w⟩, B.singularityType⟩

/-- The first component has higher loss and favors true. The second
has lower loss and favors false. -/
def pair (c a : ℝ) (b : Bool) : Basin q :=
  if b then (model k r).basin c else (model l s).reverse.basin a

variable {a c : ℝ} {J : Type*} [Finite J] {T : J → ℝ}

/-- Arbitrary finite signed jets on a pair of genuine singularities,
with a positive permanent loss gap and common prior masses. -/
theorem reentry (hk : ∀ j, Even (k j + 1)) (hl : ∀ j, Even (l j + 1))
    (ha : 0 < a) (hc : a < c) (hg : c - a < width)
    (ht : ∀ j, 0 < T j) (hi : Function.Injective T) (z : Bool → J → ℕ → ℝ) (m : ℕ) :
    let D := pair k r l s c a
    ∃ f : Bool → ℝ → ℝ, ∃ hf : ∀ b, Interpolation.Bump (D b).loss (f b),
      let E := fun b => (D b).shift (hf b)
      Prescribed E T z m ∧ Favors (E true) true ∧ Favors (E false) false ∧
      (E false).loss < (E true).loss ∧ (E true).lam = lam k r ∧ (E false).lam = lam l s ∧
      (∀ b, ∀ w ∈ (E b).W, (∀ x, 0 ≤ (E b).p w x) ∧ ∑ x, (E b).p w x = 1 ∧
        ¬ ∀ x, ENNReal.ofReal ((E b).p w x) = q {x}) ∧
      ∀ t, 0 < Var[(E true).equilibriumContrast (E false) t; q] := by
  intro D
  let S := Ioo (log 2 + c) (log 2 + a + width)
  have hs : ∃ᶠ y in 𝓝[≠] (log 2 + c), y ∈ S := by
    apply Frequently.filter_mono _ (nhdsGT_le_nhdsNE _)
    exact (show ∀ᶠ y in 𝓝[>] (log 2 + c), y ∈ S from Ioo_mem_nhdsGT (by linarith)).frequently
  have hS : ∀ b, S ⊆ (D b).lossLaw.support := by
    intro b
    cases b
    · exact Subset.trans (Ioo_subset_Ioo (by linarith : log 2 + a ≤ log 2 + c) le_rfl)
        (support_range l s a false)
    exact Subset.trans (Ioo_subset_Ioo le_rfl (by linarith :
      log 2 + a + width ≤ log 2 + c + width)) (support_range k r c true)
  have he : (D true).loss = log 2 + c := Model.loss _ _
  have hd : (D false).loss = log 2 + a := Model.loss _ _
  have hn (b : Bool) : (D b).loss ∉ S := by
    intro h
    have hh := h.1
    cases b <;> linarith
  obtain ⟨f, hf, hp⟩ := prescribe D hs hS hn ht hi z m
  have hB : Favors (D true) true :=
    Favors.signed (M := model k r) c fun w _ => nonnegative_signal k hk w
  have hC : Favors (D false) false := by
    apply Favors.signed (M := (model l s).reverse) a
    intro w _
    change 0 ≤ - -signal l w
    rw [neg_neg]
    exact nonnegative_signal l hl w
  refine ⟨f, hf, hp, hB.shift (hf _), hC.shift (hf _), ?_, rfl, rfl, ?_,
    (hB.shift (hf _)).variance_pos (hC.shift (hf _))⟩
  · change (D false).loss < (D true).loss
    linarith
  intro b
  cases b
  · exact (shifted_model (model l s).reverse ha (hf false)).1
  exact (shifted_model (model k r) (ha.trans hc) (hf true)).1

end NormalCrossing.Monomial
end Rati.SLT

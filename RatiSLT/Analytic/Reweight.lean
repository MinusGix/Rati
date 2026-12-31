/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.IteratedLog
import RatiSLT.Phase.Margins
import RatiSLT.Phase.Observable

/-!
# Comparing empirical evidence under nonsmooth priors

The original Watanabe deviation field controls every integrable
density supported by the original prior up to null sets. Give the
new density a two-sided sublevel law, with real exponents, and we
obtain simultaneous empirical bounds for all temperatures and all
comparable scales above two. The constants depend on the density
and comparison interval. The random error is shared.

In particular the log evidence has tight remainder even for
adaptive bounded powers and nonsmooth prior changes. No distributional
limit of that remainder is inferred from two-sided bounds.
-/

noncomputable section
namespace Rati.SLT.Phase.Basin

open MeasureTheory ProbabilityTheory Filter Topology Real Set SingularLearningTheory Function

open scoped ENNReal

variable {X Ω : Type*} [MeasurableSpace X] {q : Measure X}
  {B : Basin q} {Xs : ℕ → Ω → X}

/-- An integrable prior modification. The support condition is
absolute continuity on the parameter region. No positivity at a
minimizer or smoothness of the modified density is required. -/
structure Modification (B : Basin q) where
  density : (Fin B.d → ℝ) → ℝ
  integrable : IntegrableOn density B.W
  nonneg : ∀ᵐ w ∂volume.restrict B.W, 0 ≤ density w
  support : ∀ᵐ w ∂volume.restrict B.W, B.φ w = 0 → density w = 0
  lam : ℝ
  mult : ℝ
  law : HasLLCExponentsOn (priorMeasure density univ) B.W B.excess lam mult

namespace Modification

/-- Use the original density for comparison. -/
def original (B : Basin q) : B.Modification where
  density := B.φ
  integrable := B.prior_integrable
  nonneg := (ae_restrict_mem B.standing.compact.measurableSet).mono fun _ h => B.prior.nonneg h
  support := ae_of_all _ fun _ h => h
  lam := B.lam
  mult := B.m
  law := B.exponents

variable (M N : B.Modification)

/-- The evidence of the modified basin on the same sample. -/
def value (β : ℝ) (Xs : ℕ → Ω → X) (x : ℕ × Ω) :=
  evidence B.p B.W M.density β Xs x.1 x.2

def energy (β : ℝ) (Xs : ℕ → Ω → X) (x : ℕ × Ω) :=
  freeEnergy B.p B.W M.density β Xs x.1 x.2

def normalized (β : ℝ) (Xs : ℕ → Ω → X) (x : ℕ × Ω) :=
  normalizedEvidence B.p B.w₀ B.W M.density β Xs x.1 x.2

def penalty (t : ℝ) := M.lam * log t - (M.mult - 1) * log (log t)

def error (β t : ℝ) (Xs : ℕ → Ω → X) (x : ℕ × Ω) :=
  M.energy β Xs x - (x.1 * β * B.fit Xs x + M.penalty t)

theorem integrable_exp {f : (Fin B.d → ℝ) → ℝ} (hf : ContinuousOn f B.W) (t : ℝ) :
    IntegrableOn (fun w => exp (-(t * f w)) * M.density w) B.W :=
  IntegrableOn.continuousOn_mul (continuous_exp.comp_continuousOn (continuousOn_const.mul hf).neg)
    M.integrable B.standing.compact

def population (k t : ℝ) :=
  ∫ w in B.W, exp (-(t * (k * B.excess w))) * M.density w

variable [IsProbabilityMeasure q]

theorem population_bounds {k : ℝ} (hk : 0 < k) :
    ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∀ t ≥ (2 : ℝ),
      a * laplaceScale M.lam M.mult t ≤ M.population k t ∧
      M.population k t ≤ b * laplaceScale M.lam M.mult t := by
  have hw := B.standing.compact.measurableSet
  have hd := M.law.mul_unit (u := fun _ => k) B.standing.rfv.excessLoss_nonneg hk hk
    (fun _ _ => ⟨le_rfl,le_rfl⟩)
  have he (t : ℝ) : Rati.SLT.laplaceIntegral (priorMeasure M.density univ) B.W
      (fun w => k * B.excess w) t = M.population k t := by
    rw [Rati.SLT.laplaceIntegral,priorMeasure,Measure.restrict_univ,restrict_withDensity hw,
      integral_withDensity_eq_integral_toReal_smul₀ M.integrable.aemeasurable.ennreal_ofReal
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae ?_
    filter_upwards [M.nonneg] with w hp
    rw [smul_eq_mul,ENNReal.toReal_ofReal hp,mul_comm]
  simpa only [he] using uniform_laplace_bounds hd hw (priorMeasure_ne_top hw M.integrable)
    (measurable_const.mul B.excess_measurable)
    (fun w h => mul_nonneg hk.le (B.standing.rfv.excessLoss_nonneg w h))

/-- The volume law ensures a nonzero prior. All empirical evidences
are positive at every valid sample, including at time zero. -/
theorem value_pos {x : ℕ × Ω} (hv : B.Valid Xs x) (β : ℝ) : 0 < M.value β Xs x := by
  rw [value,evidence_eq_exp_mul_normalizedEvidence B.standing.compact.measurableSet
    hv.pos B.standing.mem]
  refine mul_pos (exp_pos _) ?_
  let f := empiricalExcessLoss B.p B.w₀ Xs x.1 x.2
  let G w := exp (-(x.1 * β * f w)) * M.density w
  have hn : 0 ≤ᵐ[volume.restrict B.W] G := M.nonneg.mono fun w hw =>
    mul_nonneg (exp_pos _).le hw
  change 0 < ∫ w in B.W, G w
  refine lt_of_le_of_ne (integral_nonneg_of_ae hn) fun he => ?_
  have hh := (integral_eq_zero_iff_of_nonneg_ae hn
    (M.integrable_exp hv.cont (x.1 * β))).mp he.symm
  obtain ⟨a,ha,_,_,hb⟩ := M.population_bounds one_pos
  have hp := (mul_pos ha (laplaceScale_pos (lam := M.lam) (theta := M.mult)
    (by norm_num : (1 : ℝ) < 2))).trans_le (hb 2 le_rfl).1
  exact hp.ne' (show M.population 1 2 = 0 from (integral_congr_ae (g := fun _ => 0) (by
    filter_upwards [hh] with w hw
    have hz : M.density w = 0 := (mul_eq_zero.mp hw).resolve_left (exp_pos _).ne'
    simp [hz])).trans (integral_zero _ _))

/-- Uniform nonasymptotic sandwich. Both the time and the powers
in the conclusion may depend on the observations. -/
theorem sandwich {l u : ℝ} (hl : 0 < l) (hu : 0 < u) :
    ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∀ (x : ℕ × Ω) (β D t : ℝ),
      B.Valid Xs x → B.Deviation Xs x D → 0 ≤ D → 0 < β →
      2 ≤ t → t * l ≤ x.1 * β → x.1 * β ≤ t * u →
      exp (-(D * β / 2)) * (a * laplaceScale M.lam M.mult t) ≤ M.normalized β Xs x ∧
      M.normalized β Xs x ≤ exp (D * β / 2) * (b * laplaceScale M.lam M.mult t) := by
  obtain ⟨a,ha,_,_,hlo⟩ := M.population_bounds (k := 2 * u) (by positivity)
  obtain ⟨_,_,b,hb,hhi⟩ := M.population_bounds (k := l / 2) (by positivity)
  refine ⟨a,ha,b,hb,fun x β D t hv hd hp hβ ht h₁ h₂ => ?_⟩
  have he := hd.with_slack B hp hβ (by norm_num : (0 : ℝ) < 1/2)
    (z := D * β / 2) (by apply le_of_eq; ring)
  have hi (k : ℝ) := M.integrable_exp (f := fun w => k * B.excess w)
    (continuousOn_const.mul B.standing.conditionI.continuousOn_K) t
  have hf := M.integrable_exp hv.cont (x.1 * β)
  let z := D * β / 2
  let f := empiricalExcessLoss B.p B.w₀ Xs x.1 x.2
  have H : ∀ᵐ w ∂volume.restrict B.W,
      exp (-z) * (exp (-(t * (2 * u * B.excess w))) * M.density w) ≤
        exp (-(x.1 * β * f w)) * M.density w ∧
      exp (-(x.1 * β * f w)) * M.density w ≤
        exp z * (exp (-(t * (l / 2 * B.excess w))) * M.density w) := by
    filter_upwards [he,M.nonneg,M.support,ae_restrict_mem B.standing.compact.measurableSet]
      with w hw hn hs hw'
    by_cases hz : B.φ w = 0
    · simp [hs hz]
    have hk : 0 ≤ B.excess w := B.standing.rfv.excessLoss_nonneg w hw'
    have hd' : |x.1 * β * (f w - B.excess w)| ≤ 1/2 * (x.1 * β) * B.excess w + z := hw hz
    rw [← mul_assoc (exp (-z)),← exp_add,← mul_assoc (exp z),← exp_add]
    have h₃ := mul_le_mul_of_nonneg_right h₁ hk
    have h₄ := mul_le_mul_of_nonneg_right h₂ hk
    have h₅ := mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) x.1) hβ.le) hk
    constructor <;> apply mul_le_mul_of_nonneg_right _ hn <;>
      rw [exp_le_exp] <;> linarith [(abs_le.mp hd').1,(abs_le.mp hd').2]
  refine ⟨(mul_le_mul_of_nonneg_left (hlo _ ht).1 (exp_pos _).le).trans ?_,
    le_trans ?_ (mul_le_mul_of_nonneg_left (hhi _ ht).2 (exp_pos _).le)⟩
  · rw [population,← integral_const_mul]
    exact integral_mono_ae ((hi _).const_mul _) hf (H.mono fun _ h => h.1)
  · rw [population,← integral_const_mul]
    exact integral_mono_ae hf ((hi _).const_mul _) (H.mono fun _ h => h.2)

omit [IsProbabilityMeasure q] in
theorem log_scale {t : ℝ} (ht : 1 < t) :
    log (laplaceScale M.lam M.mult t) = -M.penalty t := by
  rw [laplaceScale,log_mul (Real.rpow_pos_of_pos (one_pos.trans ht) _).ne'
    (Real.rpow_pos_of_pos (log_pos ht) _).ne',log_rpow (one_pos.trans ht),
    log_rpow (log_pos ht),penalty]
  ring

/-- A single constant for all samples, powers and dates in the
specified interval. The deviation field is that of the original
analytic datum. The error is measured against the empirical fit. -/
theorem bound {l u : ℝ} (hl : 0 < l) (hu : 0 < u) :
    ∃ C : ℝ, ∀ (x : ℕ × Ω) (β D t : ℝ), B.Valid Xs x → B.Deviation Xs x D →
      0 ≤ D → 0 < β → 2 ≤ t → t * l ≤ x.1 * β → x.1 * β ≤ t * u →
      0 < M.value β Xs x ∧ |M.error β t Xs x| ≤ C + D * β / 2 := by
  obtain ⟨a,ha,b,hb,H⟩ := M.sandwich (Xs := Xs) hl hu
  refine ⟨max (-log a) (log b),fun x β D t hv hd hp hβ ht h₁ h₂ => ?_⟩
  obtain ⟨hlo,hhi⟩ := H x β D t hv hd hp hβ ht h₁ h₂
  have ht' := lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) ht
  have hs := laplaceScale_pos (lam := M.lam) (theta := M.mult) ht'
  have hu' := mul_pos (exp_pos (-(D * β / 2))) (mul_pos ha hs)
  have hz := hu'.trans_le hlo
  have ha' := log_le_log hu' hlo
  have hb' := log_le_log hz hhi
  rw [log_mul (exp_pos _).ne' (mul_pos ha hs).ne',log_exp,log_mul ha.ne' hs.ne',
    M.log_scale ht'] at ha'
  rw [log_mul (exp_pos _).ne' (mul_pos hb hs).ne',log_exp,log_mul hb.ne' hs.ne',
    M.log_scale ht'] at hb'
  constructor
  · rw [value,evidence_eq_exp_mul_normalizedEvidence B.standing.compact.measurableSet
      hv.pos B.standing.mem]
    exact mul_pos (exp_pos _) hz
  rw [error,energy,freeEnergy_eq_add_neg_log_normalizedEvidence
    B.standing.compact.measurableSet hv.pos B.standing.mem _ _ hz,fit,abs_le]
  unfold normalized at ha' hb'
  constructor <;> linarith [le_max_left (-log a) (log b),le_max_right (-log a) (log b)]

variable [MeasurableSpace Ω] {P : Measure Ω}

/-- A single full-measure event simultaneously controls **all**
prior changes with a volume law. There is no uncountable intersection
of prior-dependent probability-one events. -/
theorem simultaneous (B : Basin q) (hiid : IsIIDSample q Xs P) :
    ∃ K > (0 : ℝ), ∀ᵐ ω ∂P, ∀ M : B.Modification, ∀ l u : ℝ, 0 < l → 0 < u →
      ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ β t : ℝ, 0 < β → 2 ≤ t → t * l ≤ n * β → n * β ≤ t * u →
        0 < M.value β Xs (n,ω) ∧
        |M.error β t Xs (n,ω)| ≤ C + K * log (log n) * β / 2 := by
  obtain ⟨K,hK,h⟩ := B.deviation_lil hiid
  refine ⟨K,hK,?_⟩
  filter_upwards [h,B.ae_valid hiid] with ω hw hv M l u hl hu
  obtain ⟨C,hC⟩ := M.bound (Xs := Xs) hl hu
  refine ⟨C,?_⟩
  filter_upwards [hw,(tendsto_log_atTop.comp Profile.log_top).eventually_gt_atTop 0]
    with n hd hn β t hb ht h₁ h₂
  exact hC (n,ω) β _ t (hv n) hd (mul_nonneg hK.le hn.le) hb ht h₁ h₂

variable [IsProbabilityMeasure P] {b t : ℕ × Ω → ℝ}

/-- An effective scale comparable to nβ. The scale can be
data-dependent. Tightness of the inverse temperature allows
temperatures without a deterministic upper bound. -/
structure Window (P : Measure Ω) [IsProbabilityMeasure P] (b t : ℕ × Ω → ℝ) : Prop where
  tight : Tight P b
  control : ∃ l > (0 : ℝ), ∃ u > (0 : ℝ), ∀ᶠ x in inProbability P,
    0 < b x ∧ 2 ≤ t x ∧ t x * l ≤ x.1 * b x ∧ x.1 * b x ≤ t x * u

theorem Window.effective (hb : Tight P b)
    (h : ∀ᶠ x in inProbability P, 0 < b x ∧ 2 ≤ x.1 * b x) :
    Window P b (fun x => x.1 * b x) :=
  ⟨hb,1,one_pos,1,one_pos,h.mono fun _ hx =>
    ⟨hx.1,hx.2,(mul_one _).le,(mul_one _).symm.le⟩⟩

theorem Window.bounded {l u : ℝ} (hl : 0 < l) (hu : 0 < u)
    (h : ∀ᶠ x in inProbability P, b x ∈ Icc l u) :
    Window P b (fun x => (x.1 : ℝ)) := by
  refine ⟨Tight.bounded (K := u) (h.mono fun x hx => ?_),l,hl,u,hu,?_⟩
  · rw [abs_of_pos (hl.trans_le hx.1)]
    exact hx.2
  filter_upwards [h,horizon.eventually_ge_atTop 2] with x hx hn
  exact ⟨hl.trans_le hx.1,by exact_mod_cast hn,mul_le_mul_of_nonneg_left hx.1 (Nat.cast_nonneg _),
    mul_le_mul_of_nonneg_left hx.2 (Nat.cast_nonneg _)⟩

theorem Window.const {β : ℝ} (hb : 0 < β) : Window P (fun _ => β) (fun x => (x.1 : ℝ)) :=
  .bounded hb hb (Eventually.of_forall fun _ => ⟨le_rfl,le_rfl⟩)

/-- A tight empirical free-energy remainder on an adaptive window. -/
theorem expansion (hiid : IsIIDSample q Xs P) (hw : Window P b t) :
    (∀ᶠ x in inProbability P, 0 < M.value (b x) Xs x) ∧
      Tight P (fun x => M.error (b x) (t x) Xs x) := by
  obtain ⟨D,hd,hp,he⟩ := B.deviation_tight hiid
  obtain ⟨l,hl,u,hu,h⟩ := hw.control
  obtain ⟨C,hC⟩ := M.bound (Xs := Xs) hl hu
  have ha : ∀ᶠ x in inProbability P, 0 < M.value (b x) Xs x ∧
      |M.error (b x) (t x) Xs x| ≤ C + D x * b x / 2 := by
    have hv : ∀ᶠ x in inProbability P, B.Valid Xs x ∧ B.Deviation Xs x (D x) := by
      apply eventually_of_ae
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
      filter_upwards [B.ae_valid hiid,he] with ω hv hω using ⟨hv n,hω n hn⟩
    filter_upwards [hv,h] with x hx hh using
      hC x _ _ _ hx.1 hx.2 (hp x) hh.1 hh.2.1 hh.2.2.1 hh.2.2.2
  have hc : Tight P (fun _ => C) := .bounded (Eventually.of_forall fun _ => le_rfl)
  exact ⟨ha.mono fun _ h => h.1,(hc.add ((hd.mul hw.tight).div_const
    (by norm_num : (0 : ℝ) < 2))).dominate (ha.mono fun _ h => h.2)⟩

variable {s β : ℕ → ℝ}

theorem Window.calendar (ht : Tendsto (fun n : ℕ => n * β n) atTop atTop)
    {u : ℝ} (hu : ∀ᶠ n in atTop, β n ≤ u) :
    Window P (fun x => β x.1) (fun x => x.1 * β x.1) := by
  have hp : ∀ᶠ x in inProbability P, 0 < β x.1 ∧ 2 ≤ x.1 * β x.1 := by
    filter_upwards [(ht.comp horizon).eventually_ge_atTop 2] with x hx
    exact ⟨pos_of_mul_pos_right (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) hx)
      (Nat.cast_nonneg _),hx⟩
  refine .effective (.bounded (K := u) ?_) hp
  filter_upwards [hp,horizon.eventually hu] with x hx hu'
  exact (abs_of_pos hx.1).trans_le hu'

/-- Evidence ratios within a common likelihood. Normalizing by the
same extensive empirical fit is exact. Both powers and scales may
vary and the powers may depend on the data. -/
theorem ratio_rate (hiid : IsIIDSample q Xs P) (hw : Window P b (fun x => s x.1)) :
    HasRateInProbability P
      (fun n ω => M.value (b (n,ω)) Xs (n,ω) / N.value (b (n,ω)) Xs (n,ω))
      (fun n => exp (N.penalty (s n) - M.penalty (s n))) := by
  obtain ⟨hm,hm'⟩ := M.expansion hiid hw
  obtain ⟨hn,hn'⟩ := N.expansion hiid hw
  let L (x : ℕ × Ω) := N.energy (b x) Xs x - M.energy (b x) Xs x
  have hg : Tight P (fun x => L x - (N.penalty (s x.1) - M.penalty (s x.1))) :=
    (hn'.sub hm').congr (Eventually.of_forall fun x => by unfold L error; ring)
  refine (rate_congr (Y := fun n ω => exp (L (n,ω))) ?_).mp
    ((tight_iff_exp_rate (u := fun n => N.penalty (s n) - M.penalty (s n))).mp hg)
  filter_upwards [hm,hn] with x hx hy
  change exp (-log (N.value _ Xs x) - -log (M.value _ Xs x)) = _
  rw [neg_sub_neg,exp_sub,exp_log hx,exp_log hy]

/-- A population score for competing priors on different models. -/
def score (t : ℝ) := t * B.loss + M.penalty t

/-- The log evidence ratio normalized by the actual scale of
reference fluctuations. A positive offset disfavors M. -/
def margin {C : Basin q} (N : C.Modification) (β d : ℕ → ℝ) (n : ℕ) :=
  (d n + M.score (n * β n) - N.score (n * β n)) / B.uncertainty C (β n) n

/-- Exact pairwise selection, including misspecification, changing
log prior odds and incompatible references. Only the contrast needs
a second moment. -/
theorem gap_iff {C : Basin q} (N : C.Modification) (hiid : IsIIDSample q Xs P)
    (hB : Integrable B.reference q) (hC : Integrable C.reference q)
    (h₂ : MemLp (B.contrast C) 2 q) (ht : Tendsto (fun n : ℕ => n * β n) atTop atTop)
    {u : ℝ} (hu : ∀ᶠ n in atTop, β n ≤ u) (d : ℕ → ℝ) :
    Tendsto (fun x => d x.1 + M.energy (β x.1) Xs x - N.energy (β x.1) Xs x)
      (inProbability P) atTop ↔ Tendsto (M.margin N β d) atTop atTop := by
  let e (n : ℕ) :=
    d n + M.score (n * β n) - N.score (n * β n) -
      (B.profile 1).realScore (n * β n) + (C.profile 1).realScore (n * β n)
  have hm : M.margin N β d = B.margin C β e := by
    funext n
    rw [margin,Basin.margin]
    unfold e
    ring
  have hw := Window.calendar (P := P) ht hu
  have h := (M.expansion hiid hw).2.sub (N.expansion hiid hw).2
  rw [hm,← B.approximation_iff C hiid hB hC h₂ ht e,iff_comm,← h.perturb]
  refine tendsto_congr' ?_
  filter_upwards [(ht.comp horizon).eventually_gt_atTop 1] with x hx
  change 1 < x.1 * β x.1 at hx
  simp only [error,approximation,e,score,B.log_scale hx,C.log_scale hx]
  ring

variable {I : Type*} [Fintype I] [Nonempty I]
  {D : I → Basin q} (H : ∀ i, (D i).Modification)

/-- Competing empirical energies, with arbitrary time-dependent
negative log weights. The individual priors may live in different
dimensions and need not be analytic. -/
def energies (β : ℕ → ℝ) (v : ℕ → I → ℝ) (Xs : ℕ → Ω → X) (x : ℕ × Ω) (i : I) :=
  v x.1 i + (H i).energy (β x.1) Xs x

theorem select_iff (hiid : IsIIDSample q Xs P) (i : I)
    (h : ∀ j, Integrable (D j).reference q) (h₂ : ∀ j, MemLp ((D j).contrast (D i)) 2 q)
    (ht : Tendsto (fun n : ℕ => n * β n) atTop atTop) {u : ℝ} (hu : ∀ᶠ n in atTop, β n ≤ u)
    (v : ℕ → I → ℝ) :
    Tendsto (fun x => posterior (energies H β v Xs x) i) (inProbability P) (𝓝 1) ↔
      ∀ j, j ≠ i → Tendsto ((H j).margin (H i) β (fun n => v n j - v n i)) atTop atTop := by
  rw [posterior_tendsto_one_iff]
  refine forall_congr' fun j => forall_congr' fun _ => ?_
  rw [← (H j).gap_iff (H i) hiid (h j) (h i) (h₂ j) ht hu]
  exact tendsto_congr' (Eventually.of_forall fun x => by unfold energies; ring)

end Modification

end Rati.SLT.Phase.Basin

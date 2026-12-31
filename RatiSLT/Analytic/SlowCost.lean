/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.LocalPosterior
import RatiSLT.LogWeight

/-!
# Comparing posterior costs beyond powers and log powers

The base free energy and the two analytic loss insertions control
the first two moments of scaled loss. A deterministic estimate
then treats any continuous nonnegative monotone mark comparable
to its value on squared loss near zero. This includes nested
inverse logarithms invisible to the two classical exponents.

The effective scale and inverse temperature can be chosen from
the data. All likelihoods and reference losses below are empirical.
-/

noncomputable section
namespace Rati.SLT.Phase.Basin.Modification

open MeasureTheory ProbabilityTheory Filter Topology Real Set SingularLearningTheory Function

open scoped ENNReal

variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  {q : Measure X} [IsProbabilityMeasure q] {P : Measure Ω} [IsProbabilityMeasure P]
  {B : Basin q} (M : B.Modification)
  {Xs : ℕ → Ω → X} {b t : ℕ × Ω → ℝ}

/-- Localize on an arbitrarily large bounded interval for a tight
statistic. Constants may deteriorate with the size of the interval. -/
private theorem localize {R Y : ℕ × Ω → ℝ} {p : ℕ × Ω → Prop} (hr : Tight P R)
    (h : ∀ K : ℝ, ∃ C, ∀ᶠ x in inProbability P, |R x| ≤ K → p x ∧ |Y x| ≤ C) :
    (∀ᶠ x in inProbability P, p x) ∧ Tight P Y := by
  have ha (ε : ℝ) (hε : 0 < ε) :
      ∃ C, ∀ᶠ n in atTop, P.real {ω | ¬ (p (n,ω) ∧ |Y (n,ω)| ≤ C)} ≤ ε := by
    obtain ⟨K,hK⟩ := hr _ (half_pos hε)
    obtain ⟨C,hC⟩ := h K
    refine ⟨C,?_⟩
    filter_upwards [hK,eventually_inProbability.mp hC _ (half_pos hε)] with n h₁ h₂
    refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans
      ((add_le_add h₁ h₂).trans_eq (add_halves ε)))
    exact fun ω hω => or_iff_not_imp_left.mpr fun hk h' => hω (h' (not_lt.mp hk))
  constructor
  · refine eventually_inProbability.mpr fun ε hε => ?_
    obtain ⟨_,h'⟩ := ha ε hε
    filter_upwards [h'] with n hn
    refine (measureReal_mono ?_).trans hn
    exact fun _ hp h => hp h.1
  intro ε hε
  obtain ⟨C,h'⟩ := ha ε hε
  refine ⟨C,h'.mono fun _ hn => (measureReal_mono ?_).trans hn⟩
  exact fun _ hp h => (not_le.mpr hp) h.2

variable (hl : 0 < M.lam)

/-- Multiplication by the square of the population excess loss. -/
def twice := (M.byLoss hl).byLoss (add_pos hl one_pos)

omit [MeasurableSpace Ω] in
/-- Exact scaled posterior moments, expressed using only remainders
from ordinary two-exponent energy laws. -/
theorem moments {x : ℕ × Ω} (hv : B.Valid Xs x) (ht : 0 < t x)
    (h₀ : 0 < M.value (b x) Xs x) (h₁ : 0 < (M.byLoss hl).value (b x) Xs x)
    (h₂ : 0 < (M.twice hl).value (b x) Xs x) :
    let z w := t x * B.excess w
    let e (N : B.Modification) := N.error (b x) (t x) Xs x
    (∫ w, z w ∂M.post b Xs x) = exp (e M - e (M.byLoss hl)) ∧
      (∫ w, z w ^ 2 ∂M.post b Xs x) = exp (e M - e (M.twice hl)) := by
  have ha (N : B.Modification) (hp : 0 < N.value (b x) Xs x) :
      exp (M.error (b x) (t x) Xs x - N.error (b x) (t x) Xs x) =
        exp (N.penalty (t x) - M.penalty (t x)) * (N.value (b x) Xs x / M.value (b x) Xs x) := by
    rw [error,error,show M.energy (b x) Xs x = -log (M.value (b x) Xs x) from rfl,
      show N.energy (b x) Xs x = -log (N.value (b x) Xs x) from rfl,
      ← exp_log (div_pos hp h₀),← exp_add,log_div hp.ne' h₀.ne']
    congr 1
    ring
  constructor
  · rw [integral_const_mul,← M.test_integral hv h₀,ha _ h₁,
      show (M.byLoss hl).penalty (t x) - M.penalty (t x) = log (t x) by
        simp only [penalty,byLoss]; ring, exp_log ht]
    rfl
  simp_rw [mul_pow]
  rw [integral_const_mul,← M.test_integral hv h₀,ha _ h₂,
    show (M.twice hl).penalty (t x) - M.penalty (t x) = 2 * log (t x) by
      simp only [penalty,twice,byLoss]; ring,two_mul,exp_add,exp_log ht,sq]
  have he : (fun w => B.excess w ^ 2) * M.density = (M.twice hl).density := by
    funext w
    simp only [twice,byLoss,Pi.mul_apply]
    ring
  rw [test,temperedCost,he]
  rfl

/-- Uniform stochastic moment bounds for normalized excess loss.
The common tight variable is a sum of two absolute energy gaps. -/
theorem loss_moments (hiid : IsIIDSample q Xs P) (hw : Window P b t)
    (ht : Tendsto t (inProbability P) atTop) (h : 0 < M.lam) :
    ∃ R, Tight P R ∧ ∀ᶠ x in inProbability P,
      let z w := t x * B.excess w
      exp (-R x) ≤ (∫ w, z w ∂M.post b Xs x) ∧
        (∫ w, z w ∂M.post b Xs x) ≤ exp (R x) ∧
        (∫ w, z w ^ 2 ∂M.post b Xs x) ≤ exp (R x) := by
  let e (N : B.Modification) (x : ℕ × Ω) := N.error (b x) (t x) Xs x
  let L := M.byLoss h
  let Q := M.twice h
  obtain ⟨h₀,he⟩ := M.expansion hiid hw
  obtain ⟨h₁,he'⟩ := L.expansion hiid hw
  obtain ⟨h₂,hf⟩ := Q.expansion hiid hw
  have hv : ∀ᶠ x in inProbability P, B.Valid Xs x :=
    eventually_of_ae (Eventually.of_forall fun n => (B.ae_valid hiid).mono fun _ h => h n)
  refine ⟨fun x => |e M x - e L x| + |e M x - e Q x|,(he.sub he').abs.add (he.sub hf).abs,?_⟩
  filter_upwards [hv,h₀,h₁,h₂,ht.eventually_gt_atTop 0] with x hx ha hb hc hd
  obtain ⟨h₁,h₂⟩ := M.moments h hx hd ha hb hc
  dsimp only
  rw [h₁,h₂,exp_le_exp,exp_le_exp,exp_le_exp]
  change -(|e M x - e L x| + |e M x - e Q x|) ≤ e M x - e L x ∧
    e M x - e L x ≤ _ ∧ e M x - e Q x ≤ _
  exact ⟨(neg_le_neg (le_add_of_nonneg_right (abs_nonneg _))).trans (neg_abs_le _),
    (le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _)),
    (le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _))⟩

variable {f : ℝ → ℝ}

/-- Both sides of the tight estimate hold at adaptive scales.
The logarithm of the posterior cost differs from the logarithm
of the profile at reciprocal effective size by a tight error. -/
theorem slow_log (hiid : IsIIDSample q Xs P) (hw : Window P b t)
    (ht : Tendsto t (inProbability P) atTop) (h : 0 < M.lam)
    (hf : LogWeight.Slow f) (hc : Continuous f) (h₀ : 0 ≤ f 0) :
    (∀ᶠ x in inProbability P, 0 < M.test (f ∘ B.excess) b Xs x) ∧
    Tight P (fun x => log (M.test (f ∘ B.excess) b Xs x) - log (f ((t x)⁻¹))) := by
  obtain ⟨R,hr,hR⟩ := M.loss_moments hiid hw ht h
  have hK : ContinuousOn B.excess B.W := B.standing.conditionI.continuousOn_K
  obtain ⟨L,hL⟩ := B.standing.compact.exists_bound_of_continuousOn hK
  have hL' : 0 < max L 1 := lt_max_of_lt_right one_pos
  have ht' : Tendsto (fun x => (t x)⁻¹) (inProbability P) (𝓝[>] (0 : ℝ)) :=
    tendsto_inv_atTop_nhdsGT_zero.comp ht
  refine localize hr fun H => ?_
  obtain ⟨c,hc',C,hC,hb⟩ := hf.mean (X := Fin B.d → ℝ)
    h₀ hL' (exp_pos (-H)) (exp_pos H)
  refine ⟨max (-log c) (log C),?_⟩
  filter_upwards [hR,M.posterior_event hiid hw,ht.eventually_gt_atTop 0,ht'.eventually hb]
    with x hx he hp hd h'
  let := he.1
  let z w := t x * B.excess w
  have h₁ : ContinuousOn z B.W := continuousOn_const.mul hK
  have hz (w) : (t x)⁻¹ * z w = B.excess w := inv_mul_cancel_left₀ hp.ne' _
  have h₂ : ∀ᵐ w ∂M.post b Xs x, 0 ≤ z w ∧ (t x)⁻¹ * z w ≤ max L 1 := by
    filter_upwards [M.post_ae b Xs x] with w hw
    rw [hz w]
    exact ⟨mul_nonneg hp.le (B.standing.rfv.excessLoss_nonneg w hw),
      ((le_abs_self _).trans (hL w hw)).trans (le_max_left _ _)⟩
  have hi : Integrable (fun w => f ((t x)⁻¹ * z w)) (M.post b Xs x) := by
    simp_rw [hz]
    exact M.integrable_test (hc.comp_continuousOn hK) x
  have hh := (le_abs_self _).trans h'
  obtain ⟨hlo,hhi⟩ := hd (M.post b Xs x) z h₂ (M.integrable_test h₁ x)
    (M.integrable_test (h₁.pow 2) x) hi ((exp_le_exp.mpr (neg_le_neg hh)).trans hx.1)
    (hx.2.1.trans (exp_le_exp.mpr hh)) (hx.2.2.trans (exp_le_exp.mpr hh))
  simp_rw [hz] at hlo hhi
  rw [he.2.1]
  have hfp := hf.positive _ (inv_pos.mpr hp)
  have hm := mul_pos hc' hfp
  have hn := hm.trans_le hlo
  have hlog := log_le_log hm hlo
  have hlog' := log_le_log hn hhi
  rw [log_mul hc'.ne' hfp.ne'] at hlog
  rw [log_mul hC.ne' hfp.ne'] at hlog'
  refine ⟨hn,abs_le.mpr ?_⟩
  simp only [Function.comp_apply]
  constructor <;> linarith [le_max_left (-log c) (log C),le_max_right (-log c) (log C)]

/-- The deterministic-scale form, for the ordinary two-sided rate
API. Neither a limiting temperature nor a limiting density ratio
is assumed. -/
theorem slow_rate (hiid : IsIIDSample q Xs P) {s : ℕ → ℝ} (hw : Window P b (fun x => s x.1))
    (ht : Tendsto s atTop atTop) (h : 0 < M.lam)
    (hf : LogWeight.Slow f) (hc : Continuous f) (h₀ : 0 ≤ f 0) :
    HasRateInProbability P (fun n ω => M.test (f ∘ B.excess) b Xs (n,ω))
      (fun n => f ((s n)⁻¹)) := by
  obtain ⟨hp,he⟩ := M.slow_log hiid hw (ht.comp horizon) h hf hc h₀
  have hh := (tight_iff_exp_rate (u := fun n => log (f ((s n)⁻¹)))).mp he
  refine (rate_congr (Y := fun n ω => exp (log (M.test (f ∘ B.excess) b Xs (n,ω))))
    (hp.mono fun _ h => exp_log h)).mp (hh.of_comparable one_pos one_pos ?_)
  filter_upwards [ht.eventually_gt_atTop 0] with n hn
  rw [one_mul,exp_log (hf.positive _ (inv_pos.mpr hn))]
  exact ⟨le_rfl,le_rfl⟩

/-- A nondecreasing cost continuous up to the optimum and comparable
under squaring the loss. This packages the data used for each member
of a heterogeneous family. -/
structure Weight where
  apply : ℝ → ℝ
  slow : LogWeight.Slow apply
  continuous : Continuous apply
  nonneg : 0 ≤ apply 0

instance : CoeFun Weight (fun _ => ℝ → ℝ) := ⟨Weight.apply⟩

/-- Include unmodified priors in a family. -/
def Weight.unit : Weight where
  apply _ := 1
  slow := ⟨fun _ _ => one_pos,fun _ _ _ _ _ => le_rfl,
    1,one_pos,Eventually.of_forall fun _ => (one_mul _).le⟩
  continuous := continuous_const
  nonneg := zero_le_one

/-- Logarithmic and iterated logarithmic suppression. -/
def Weight.logs {p r : ℝ} (hp : 0 ≤ p) (hr : 0 ≤ r) : Weight := by
  by_cases h : 0 < p ∨ 0 < r
  · exact ⟨LogWeight.decay p r,LogWeight.slow hp hr,LogWeight.isContinuous hp hr h,
      LogWeight.decay_nonneg _ _ _⟩
  exact Weight.unit

/-- Cost contribution to negative log evidence at scale s. -/
def Weight.price (w : Weight) (s : ℝ) := -log (w (s⁻¹))

/-- Actual negative log evidence for the new prior. -/
def marked (w : Weight) (b : ℕ × Ω → ℝ) (Xs : ℕ → Ω → X) (x : ℕ × Ω) :=
  freeEnergy B.p B.W ((w ∘ B.excess) * M.density) (b x) Xs x.1 x.2

def increment (w : Weight) (b t : ℕ × Ω → ℝ) (Xs : ℕ → Ω → X) (x : ℕ × Ω) :=
  M.marked w b Xs x - (M.energy (b x) Xs x + w.price (t x))

/-- There is a genuine positive evidence on the good event. The
price is an additive correction to empirical free energy. -/
theorem increment_tight (w : Weight) (hiid : IsIIDSample q Xs P)
    (hw : Window P b t) (ht : Tendsto t (inProbability P) atTop) (h : 0 < M.lam) :
    (∀ᶠ x in inProbability P, 0 < evidence B.p B.W ((w ∘ B.excess) * M.density)
      (b x) Xs x.1 x.2) ∧ Tight P (M.increment w b t Xs) := by
  obtain ⟨hp,he⟩ := M.slow_log hiid hw ht h w.slow w.continuous w.nonneg
  have hz := (M.expansion hiid hw).1
  have ha : ∀ᶠ x in inProbability P, 0 < evidence B.p B.W
      ((w ∘ B.excess) * M.density) (b x) Xs x.1 x.2 := by
    filter_upwards [hp,hz] with x hx h'
    exact (div_pos_iff_of_pos_right h').mp hx
  refine ⟨ha,he.neg.congr ?_⟩
  filter_upwards [ha,hz] with x hx h'
  unfold test temperedCost increment marked energy freeEnergy Weight.price
  rw [log_div hx.ne' (show evidence _ _ _ _ _ _ _ ≠ 0 from h'.ne')]
  ring

/-- The corrected energy expansion at an adaptive effective scale. -/
theorem slow_expansion (w : Weight) (hiid : IsIIDSample q Xs P)
    (hw : Window P b t) (ht : Tendsto t (inProbability P) atTop) (h : 0 < M.lam) :
    Tight P (fun x => M.marked w b Xs x -
      (x.1 * b x * B.fit Xs x + M.penalty (t x) + w.price (t x))) := by
  refine ((M.increment_tight w hiid hw ht h).2.add (M.expansion hiid hw).2).congr ?_
  exact Eventually.of_forall fun x => by unfold increment error; ring

/-- The extra price can contribute to the second order and, after
a tie there, give a divergent **third** logarithm. -/
theorem Weight.logs_price {p r : ℝ} (hp : 0 ≤ p) (hr : 0 ≤ r) :
    ∀ᶠ s : ℝ in atTop, (Weight.logs hp hr).price s =
      p * log (log s) + r * log (log (log s)) := by
  filter_upwards [eventually_gt_atTop 0,tendsto_log_atTop.eventually_ge_atTop 1,
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually_ge_atTop 1] with s hs ht hu
  by_cases h : 0 < p ∨ 0 < r
  · have he : (Weight.logs hp hr).apply = LogWeight.decay p r := by
      simp [Weight.logs,h]
    have h₁ : 0 < log s := zero_lt_one.trans_le ht
    have h₂ : 0 < log (log s) := zero_lt_one.trans_le hu
    rw [Weight.price,he,LogWeight.decay,ite_eq_right (inv_pos.mpr hs).ne',
      LogWeight.clock,log_inv,neg_neg,max_eq_right ht,
      max_eq_right (show 1 ≤ log (log s) from hu),log_mul
        (rpow_pos_of_pos h₁ _).ne' (rpow_pos_of_pos h₂ _).ne',log_rpow h₁,log_rpow h₂]
    ring
  push Not at h
  have hz := le_antisymm h.1 hp
  have hz' := le_antisymm h.2 hr
  subst p r
  simp [Weight.price,Weight.logs,Weight.unit]

/-- The third-order correction for the actual empirical integral. -/
theorem triple_log (hiid : IsIIDSample q Xs P) (hw : Window P b t)
    (ht : Tendsto t (inProbability P) atTop) (h : 0 < M.lam)
    {p r : ℝ} (hp : 0 ≤ p) (hr : 0 ≤ r) :
    Tight P (fun x => M.marked (Weight.logs hp hr) b Xs x -
      (x.1 * b x * B.fit Xs x + M.lam * log (t x) -
        (M.mult - 1 - p) * log (log (t x)) + r * log (log (log (t x))))) := by
  refine (M.slow_expansion (Weight.logs hp hr) hiid hw ht h).congr ?_
  filter_upwards [ht.eventually (Weight.logs_price hp hr)] with x hx
  rw [hx,penalty]
  ring

/-- Even with common empirical fit, power and log terms, a third
logarithm can select one basin with probability tending to one. -/
theorem third_order (hiid : IsIIDSample q Xs P) (hw : Window P b t)
    (ht : Tendsto t (inProbability P) atTop) (h : 0 < M.lam)
    {p r u : ℝ} (hp : 0 ≤ p) (hr : 0 ≤ r) (hu : 0 ≤ u) (hru : r < u) :
    Tendsto (fun x => M.marked (Weight.logs hp hu) b Xs x -
      M.marked (Weight.logs hp hr) b Xs x) (inProbability P) atTop := by
  have he := (M.triple_log hiid hw ht h hp hu).sub (M.triple_log hiid hw ht h hp hr)
  have hl : Tendsto (fun x => (u-r) * log (log (log (t x)))) (inProbability P) atTop :=
    (tendsto_log_atTop.comp (tendsto_log_atTop.comp (tendsto_log_atTop.comp ht))).const_mul_atTop
      (sub_pos.mpr hru)
  exact ((he.perturb _).mpr hl).congr fun _ => by ring

variable {I : Type*} [Fintype I] [Nonempty I] {D : I → Basin q}
  (H : ∀ i, (D i).Modification) (w : I → Weight) {β : ℕ → ℝ}

/-- Per-component negative log prior offsets, including the cost
of suppressing parameters near the optimum. -/
def offset (β : ℕ → ℝ) (v : ℕ → I → ℝ) (n : ℕ) (i : I) :=
  v n i + (w i).price (n * β n)

/-- A finite heterogeneous ensemble on one common sample. -/
def markedEnergies (β : ℕ → ℝ) (v : ℕ → I → ℝ) (Xs : ℕ → Ω → X) (x : ℕ × Ω) (i : I) :=
  v x.1 i + (H i).marked (w i) (fun y => β y.1) Xs x

/-- Slow changes in *parameter* priors act just like the displayed
deterministic time-dependent changes of prior odds for the purpose
of the exact selection test, even with incompatible references. -/
theorem marked_selection (hiid : IsIIDSample q Xs P) (i : I)
    (hl : ∀ j, 0 < (H j).lam) (h : ∀ j, Integrable (D j).reference q)
    (h₂ : ∀ j, MemLp ((D j).contrast (D i)) 2 q)
    (ht : Tendsto (fun n : ℕ => n * β n) atTop atTop) {u : ℝ} (hu : ∀ᶠ n in atTop, β n ≤ u)
    (v : ℕ → I → ℝ) :
    Tendsto (fun x => posterior (markedEnergies H w β v Xs x) i) (inProbability P) (𝓝 1) ↔
      ∀ j, j ≠ i → Tendsto ((H j).margin (H i) β
        (fun n => offset w β v n j - offset w β v n i)) atTop atTop := by
  have hw := Window.calendar (P := P) ht hu
  have he j := ((H j).increment_tight (w j) hiid hw (ht.comp horizon) (hl j)).2
  rw [← select_iff H hiid i h h₂ ht hu,posterior_tendsto_one_iff,posterior_tendsto_one_iff]
  refine forall_congr' fun j => forall_congr' fun _ => ?_
  rw [← ((he j).sub (he i)).perturb
    (fun x => energies H β (offset w β v) Xs x j - energies H β (offset w β v) Xs x i)]
  refine tendsto_congr' (Eventually.of_forall fun x => ?_)
  unfold energies markedEnergies increment offset
  ring

end Rati.SLT.Phase.Basin.Modification

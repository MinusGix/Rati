/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.Tracking

/-!
# Mean error in posterior turnover

An empirical leader plays a predictable strategy at zero expected
advantage relative to any tied anchor. Its regret has bounded second
moment after division by √n, even with randomized tie-breaking.

The normalized posterior KL has the same limiting mean. The negative
part of the difference is controlled by the regret alone. This gives
mean absolute tracking without imposing higher moments on the
singular-model remainder or postulating uniform integrability of KL.
-/

noncomputable section
namespace Rati.SLT.Phase.Basin.Ensemble

open MeasureTheory ProbabilityTheory Filter Topology Real Set SingularLearningTheory Function

open Sequential LogAverage Learning
open scoped ProbabilityTheory

variable {I X Ω : Type*} [Fintype I] [mx : MeasurableSpace X]
  [m : MeasurableSpace Ω] {q : Measure X} [IsProbabilityMeasure q]
  {P : Measure Ω} [IsProbabilityMeasure P] {Xs : ℕ → Ω → X} {β : ℝ}
  {D : I → Basin q} {a : I} {hiid : IsIIDSample q Xs P} {b : ℕ → Ω → ProbDist I ℝ}

/-- A common second moment bound, including the origin. -/
def Second (P : Measure Ω) (Y : ℕ → Ω → ℝ) :=
  ∃ C : ℝ, ∀ n, MemLp (Y n) 2 P ∧ (∫ ω, Y n ω ^ 2 ∂P) ≤ C

namespace Second

variable {Y Z : ℕ → Ω → ℝ}

omit [IsProbabilityMeasure P]

theorem tails (h : Second P Y) : AsympUnifIntegrable P Y := by
  obtain ⟨C,hC⟩ := h
  refine asympUnifIntegrable_of_lintegral_sq_le (C := ENNReal.ofReal C)
    ENNReal.ofReal_ne_top (.of_forall fun n => ?_)
  simp only [Real.eNorm_eq_ofReal_abs,← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  rw [← ofReal_integral_eq_lintegral_ofReal (hC n).1.integrable_sq
    (.of_forall fun ω => sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (hC n).2

theorem mono (h : Second P Y) (hm : ∀ n, AEStronglyMeasurable (Z n) P)
    (hle : ∀ n, ∀ᵐ ω ∂P, |Z n ω| ≤ |Y n ω|) : Second P Z := by
  obtain ⟨C,hC⟩ := h
  refine ⟨C,fun n => ?_⟩
  have ht := (hC n).1.mono (hm n) (by simpa only [Real.norm_eq_abs] using hle n)
  exact ⟨ht,(integral_mono_ae ht.integrable_sq (hC n).1.integrable_sq
    ((hle n).mono fun _ he => sq_le_sq.mpr he)).trans (hC n).2⟩

theorem sub (h : Second P Y) (k : Second P Z) :
    Second P (fun n ω => Y n ω - Z n ω) := by
  obtain ⟨C,hC⟩ := h
  obtain ⟨E,hE⟩ := k
  refine ⟨2*(C+E),fun n => ?_⟩
  have hs := (hC n).1.sub (hE n).1
  have hi := (hC n).1.integrable_sq
  have hj := (hE n).1.integrable_sq
  refine ⟨hs,(integral_mono hs.integrable_sq ((hi.add hj).const_mul 2) (fun ω => ?_)).trans ?_⟩
  · simp only [Pi.sub_apply, Pi.add_apply]
    nlinarith [sq_nonneg (Y n ω + Z n ω)]
  · rw [integral_const_mul,integral_add' hi hj]
    exact mul_le_mul_of_nonneg_left (add_le_add (hC n).2 (hE n).2) (by norm_num)

theorem sum {f : I → ℕ → Ω → ℝ} (h : ∀ i, Second P (f i)) :
    Second P (fun n ω => ∑ i, f i n ω) := by
  choose C hC using h
  refine ⟨Fintype.card I * ∑ i, C i, fun n => ?_⟩
  have hs : MemLp (fun ω => ∑ i, f i n ω) 2 P :=
    memLp_finsetSum _ fun i _ => (hC i n).1
  have hi : Integrable (fun ω => ∑ i, (f i n ω)^2) P :=
    integrable_finsetSum _ fun i _ => (hC i n).1.integrable_sq
  refine ⟨hs,(integral_mono hs.integrable_sq (hi.const_mul (Fintype.card I : ℝ))
    (fun ω => ?_)).trans ?_⟩
  · simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : I => (1 : ℝ))
      (fun i => f i n ω)
  · rw [integral_const_mul,integral_finsetSum _ fun i _ => (hC i n).1.integrable_sq]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => (hC i n).2)
      (Nat.cast_nonneg _)

theorem abs (h : Second P Y) : Second P (fun n ω => |Y n ω|) := by
  obtain ⟨C,hC⟩ := h
  refine ⟨C,fun n => ⟨?_,by simpa only [sq_abs] using (hC n).2⟩⟩
  simpa only [Real.norm_eq_abs] using (hC n).1.norm

end Second

def earnings (Xs : ℕ → Ω → X) (w : ℕ → Ω → ℝ) (g : X → ℝ) (n : ℕ) (ω : Ω) :=
  (∑ k ∈ Finset.range n, w k ω * g (Xs k ω)) / √n

theorem Stake.fair {w : ℕ → Ω → ℝ} {g : X → ℝ} (h : Stake hiid w)
    (hm : Measurable g) (h₂ : MemLp g 2 q) (h₀ : ∫ x, g x ∂q = 0) :
    Second P (earnings Xs w g) ∧ ∀ n, ∫ ω, earnings Xs w g n ω ∂P = 0 := by
  have hi (k) : Integrable (fun ω => g (Xs k ω)) P :=
    (hiid.measurePreserving k).integrable_comp_of_integrable
    (h₂.integrable (by norm_num))
  constructor
  · have hV : 0 ≤ ∫ x, g x ^ 2 ∂q := integral_nonneg fun _ => sq_nonneg _
    refine ⟨∫ x, g x ^ 2 ∂q, fun n => ?_⟩
    obtain ⟨hL,he⟩ := isometry hiid h.adapted h.abs hm h₂ h₀ n
    constructor
    · unfold earnings
      simp only [div_eq_mul_inv]
      exact hL.mul_const _
    · simp only [earnings,div_pow,sq_sqrt (Nat.cast_nonneg _)]
      rw [integral_div,he]
      rcases eq_or_ne n 0 with hn|hn
      · simpa [hn] using hV
      rw [div_le_iff₀ (by positivity),mul_comm _ (n:ℝ)]
      refine mul_le_mul_of_nonneg_right ?_ hV
      have hu (k) : (∫ ω, w k ω ^ 2 ∂P) ≤ 1 := by
        have hL' : MemLp (w k) 2 P := MemLp.of_bound (h.meas k) 1
          (.of_forall fun ω => by rw [Real.norm_eq_abs]; exact h.abs k ω)
        simpa using integral_mono hL'.integrable_sq (integrable_const (1:ℝ))
          (fun ω => pow_le_one₀ (h.bound k ω).1 (h.bound k ω).2)
      simpa using Finset.sum_le_sum (s := Finset.range n) fun k _ => hu k
  · intro n
    unfold earnings
    rw [integral_div,integral_finsetSum _ fun k _ => h.weighted (hi k) k]
    suffices (∑ k ∈ Finset.range n, ∫ ω, w k ω * g (Xs k ω) ∂P) = 0 by rw [this,zero_div]
    refine Finset.sum_eq_zero fun k _ => ?_
    have he := fresh_mean hiid k (f := fun _ => g) (hm.comp measurable_snd) (hi k)
    have hz := condExp_mul_of_aestronglyMeasurable_left (h.adapted k)
      (h.weighted (hi k) k) (hi k)
    rw [← integral_condExp ((past hiid).le k)]
    refine (integral_congr_ae (g := fun _ => 0) ?_).trans (integral_zero ..)
    filter_upwards [he,hz] with ω he' hz'
    exact hz'.trans (by rw [Pi.mul_apply,he',h₀,mul_zero])

open scoped Classical in
/-- Only outcomes on the loss-minimizing face are needed. -/
def payoff (D : I → Basin q) (a i : I) (x : X) :=
  if i ∈ tied D a then (D i).contrast (D a) x else 0

theorem payoff_fair (D : I → Basin q) (a : I) (hi : ∀ i, Integrable (D i).reference q)
    (h₂ : ∀ i, MemLp ((D i).contrast (D a)) 2 q) (i : I) :
    Measurable (payoff D a i) ∧ MemLp (payoff D a i) 2 q ∧
      (∫ x, payoff D a i x ∂q) = 0 := by
  by_cases ht : i ∈ tied D a
  · rw [show payoff D a i = (D i).contrast (D a) from funext fun _ => by simp [payoff,ht]]
    exact ⟨(D i).measurable_reference.sub (D a).measurable_reference,h₂ i,
      by rw [contrast_mean _ _ (hi i) (hi a),(mem_tied D a i).mp ht, sub_self]⟩
  · rw [show payoff D a i = fun _ => 0 from funext fun _ => by simp [payoff,ht]]
    exact ⟨measurable_const,memLp_const _,integral_zero ..⟩

theorem stake_payoff {w : ℕ → Ω → ℝ} (D : I → Basin q) (a : I) (h : Stake hiid w)
    (hi : ∀ i, Integrable (D i).reference q)
    (h₂ : ∀ i, MemLp ((D i).contrast (D a)) 2 q) (i : I) :
    Second P (earnings Xs w (payoff D a i)) ∧
      ∀ n, ∫ ω, earnings Xs w (payoff D a i) n ω ∂P = 0 := by
  obtain ⟨hm,hs,he⟩ := payoff_fair D a hi h₂ i
  exact h.fair hm hs he

/-- Normalized hindsight advantage relative to the anchor. -/
def bestGain (D : I → Basin q) (a : I) (Xs : ℕ → Ω → X) (n : ℕ) (ω : Ω) :=
  (bestLog D a Xs n ω - fitLog D Xs n ω a) / √n

/-- Normalized regret. The definition is independent of temperature. -/
def regretScale (D : I → Basin q) (a : I) (Xs : ℕ → Ω → X)
    (b : ℕ → Ω → ProbDist I ℝ) (n : ℕ) (ω : Ω) :=
  switchingCost D a Xs b n ω / √n

theorem bestGain_second (D : I → Basin q) (a : I) (hiid : IsIIDSample q Xs P)
    (hi : ∀ i, Integrable (D i).reference q)
    (h₂ : ∀ i, MemLp ((D i).contrast (D a)) 2 q) :
    Second P (bestGain D a Xs) := by
  have hw : Stake hiid (fun _ _ => 1) :=
    ⟨fun _ => aestronglyMeasurable_const, fun _ _ => ⟨zero_le_one,le_rfl⟩⟩
  let f (i : I) := earnings Xs (fun _ _ => 1) (payoff D a i)
  have hs (i) : Second P (f i) := (stake_payoff D a hw hi h₂ i).1
  refine (Second.sum (fun i => (hs i).abs)).mono (fun n => ?_) (fun n => .of_forall fun ω => ?_)
  · have ht := (bestLog_past D a hiid n).sub (fitLog_past D hiid n a)
    exact ((ht.mono ((past hiid).le n) le_rfl).div_const _).aestronglyMeasurable
  · obtain ⟨i,ht,he⟩ := bestLog_attained D a Xs n ω
    have hf : bestGain D a Xs n ω = f i n ω := by
      simp only [bestGain,← he,f,earnings,payoff,ht,↓reduceIte,one_mul,contrast_fitLog]
    rw [hf]
    exact (Finset.single_le_sum (f := fun j => |f j n ω|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ i)).trans (le_abs_self _)

omit [IsProbabilityMeasure q] [IsProbabilityMeasure P] in
theorem Follows.hindsight (h : Follows D a hiid b) (n : ℕ) :
    regretScale D a Xs b n =ᵐ[P] fun ω => bestGain D a Xs n ω -
      ∑ i, earnings Xs (fun k ω => b k ω i) (payoff D a i) n ω := by
  filter_upwards [h.support] with ω hω
  have hh (k) : (∑ i, b k ω i * payoff D a i (Xs k ω)) =
      (∑ i, b k ω i * (D i).reference (Xs k ω)) - (D a).reference (Xs k ω) := by
    trans ∑ i, b k ω i * ((D i).reference (Xs k ω) - (D a).reference (Xs k ω))
    · refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : b k ω i = 0
      · simp [hi]
      simp [payoff,(hω k i hi).1,contrast]
    · simp only [mul_sub,Finset.sum_sub_distrib]
      rw [← Finset.sum_mul,ProbDist.sum_eq_one, one_mul]
  simp only [regretScale,switchingCost,bestGain,fitLog,earnings,← Finset.sum_div]
  rw [Finset.sum_comm (s := Finset.univ)]
  simp only [hh,Finset.sum_sub_distrib]
  ring

theorem Follows.budget (h : Follows D a hiid b)
    (hi : ∀ i, Integrable (D i).reference q)
    (h₂ : ∀ i, MemLp ((D i).contrast (D a)) 2 q) :
    Second P (regretScale D a Xs b) ∧
      ∀ n, (∫ ω, regretScale D a Xs b n ω ∂P) = ∫ ω, bestGain D a Xs n ω ∂P := by
  let f i := earnings Xs (fun k ω => b k ω i) (payoff D a i)
  have hf (i) := stake_payoff D a (h.past i) hi h₂ i
  have hs := Second.sum (fun i => (hf i).1)
  have hu := bestGain_second D a hiid hi h₂
  constructor
  · refine (hu.sub hs).mono (fun n =>
      ((cost_integrable D a hiid hi h.past n).div_const _).aestronglyMeasurable) ?_
    exact fun n => (h.hindsight n).mono fun _ he => (congrArg (|·|) he).le
  · intro n
    have hl {Y : ℕ → Ω → ℝ} (hy : Second P Y) : Integrable (Y n) P :=
      (hy.choose_spec n).1.integrable (by norm_num)
    have hx (i) : Integrable (f i n) P := hl (hf i).1
    rw [integral_congr_ae (h.hindsight n),integral_sub (hl hu) (hl hs),
      integral_finsetSum _ fun i _ => hx i]
    simp only [f,fun i => (hf i).2 n,Finset.sum_const_zero,sub_zero]

theorem Second.integrable {Y : ℕ → Ω → ℝ} (hy : Second P Y) (n) :
    Integrable (Y n) P := (hy.choose_spec n).1.integrable (by norm_num)

/-- One-sided control suffices to upgrade an approximation to mean
absolute convergence. The process being approximated may have no
second moment. -/
theorem Second.upgrade {Y Z : ℕ → Ω → ℝ} {c : ℝ}
    (hy : Second P Y) (hz : ∀ n, Integrable (Z n) P)
    (hp : ∀ n, ∀ᵐ ω ∂P, 0 ≤ Z n ω)
    (hY : Tendsto (fun n => ∫ ω, Y n ω ∂P) atTop (𝓝 c))
    (hZ : Tendsto (fun n => ∫ ω, Z n ω ∂P) atTop (𝓝 c))
    (ht : Tendsto (fun x => Z x.1 x.2 - Y x.1 x.2) (inProbability P) (𝓝 0)) :
    Tendsto (fun n => ∫ ω, |Z n ω - Y n ω| ∂P) atTop (𝓝 0) := by
  let R n ω := max (-(Z n ω - Y n ω)) 0
  have hR : Second P R := by
    refine hy.mono (fun n => ?_) (fun n => ?_)
    · exact (((hz n).sub (hy.integrable n)).neg.sup (integrable_const (0:ℝ))).aestronglyMeasurable
    · filter_upwards [hp n] with ω hω
      unfold R
      rw [abs_of_nonneg (le_max_right _ _)]
      exact max_le (by linarith [le_abs_self (Y n ω)]) (abs_nonneg _)
  have h₀ : Tendsto (uncurry R) (inProbability P) (𝓝 0) := by
    have hh := ht.neg.max (tendsto_const_nhds (x := (0:ℝ)))
    simp only [neg_zero, max_self] at hh
    exact hh
  have hv := hR.tails.tendsto_integral ((tendsto_inProbability_iff.mp h₀).tendstoInDistribution
    (fun i => (hR.integrable i).aemeasurable))
  have hh := (hZ.sub hY).add (hv.const_mul 2)
  simp only [integral_zero,sub_self,mul_zero,add_zero] at hh
  refine hh.congr fun n => ?_
  rw [← integral_sub' (hz n) (hy.integrable n),← integral_const_mul,
    ← integral_add ((hz n).sub (hy.integrable n)) ((hR.integrable n).const_mul 2)]
  refine integral_congr_ae (.of_forall fun ω => ?_)
  simp only [R,Pi.sub_apply]
  rw [abs_eq_max_neg]
  grind

variable [Nonempty I]

def turnover (D : I → Basin q) (β : ℝ) (Xs : ℕ → Ω → X) (n : ℕ) (ω : Ω) :=
  movement D β Xs n ω / (β * √n)

theorem turnover_integrable (D : I → Basin q) (hiid : IsIIDSample q Xs P)
    (hi : ∀ i, Integrable (D i).reference q) (β : ℝ) (n) :
    Integrable (turnover D β Xs n) P :=
  (movement_integrable D hiid hi β n).div_const _

omit [IsProbabilityMeasure q] [IsProbabilityMeasure P] m in
theorem turnover_nonneg (D : I → Basin q) (Xs : ℕ → Ω → X) (hβ : 0 < β) (n ω) :
    0 ≤ turnover D β Xs n ω :=
  div_nonneg (Finset.sum_nonneg fun _ _ => change_nonneg ..) (by positivity)

section Limit
variable {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'} [IsProbabilityMeasure Q]
  {Z : Ω' → I → ℝ}

theorem bestGain_limit (h : Joint D a β Xs P Z Q) (hiid : IsIIDSample q Xs P)
    (hi : ∀ i, Integrable (D i).reference q) (hβ : 0 < β)
    (ha : ∀ i, (D a).loss ≤ (D i).loss)
    (h₂ : ∀ i, MemLp ((D i).contrast (D a)) 2 q) :
    TendstoInDistribution (bestGain D a Xs) atTop
      (fun ω => (tied D a).sup' ⟨a,tied_self D a⟩ (Z ω)) (fun _ => P) Q := by
  have ht := h.total_limit hβ hiid hi (fun i => (D i).residual_tight hβ hiid) ha
  have hm (n) := ((bestGain_second D a hiid hi h₂).integrable n).aemeasurable
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ ht
    (tendstoInMeasure_of_tendsto_ae (fun n =>
      ((hm n).sub (ht.forall_aemeasurable n)).aestronglyMeasurable) ?_) hm
  filter_upwards [endpoint D a hiid ha hi hβ] with ω he
  have hh := he.div_const β
  rw [zero_div] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hf : (n:ℝ) * (D a).fit Xs (n,ω) = -fitLog D Xs n ω a :=
    mul_div_cancel₀ _ (by positivity)
  simp only [Pi.sub_apply,bestGain,improvement,hf,pooled]
  field_simp
  ring

theorem turnover_mean (h : Joint D a β Xs P Z Q) (hiid : IsIIDSample q Xs P)
    (hi : ∀ i, Integrable (D i).reference q) (hβ : 0 < β)
    (ha : ∀ i, (D a).loss ≤ (D i).loss)
    (h₂ : ∀ i, MemLp ((D i).contrast (D a)) 2 q) :
    Tendsto (fun n => ∫ ω, turnover D β Xs n ω ∂P) atTop (𝓝 (gain D a Z Q)) := by
  refine (h.change_limit hiid hi hβ ha h₂).congr fun n => ?_
  unfold turnover movement
  rw [integral_div,integral_finsetSum _ fun i _ => change_integrable D hiid hi β i]

end Limit

theorem Follows.approximation (h : Follows D a hiid b)
    (ha : ∀ i, (D a).loss ≤ (D i).loss) (hi : ∀ i, Integrable (D i).reference q)
    (h₂ : ∀ i, MemLp ((D i).contrast (D a)) 2 q) (hβ : 0 < β) :
    TendstoInMeasure P (turnover D β Xs - regretScale D a Xs b) atTop 0 := by
  refine (tendsto_inProbability_iff (a := (0:ℝ))
    (f := fun x => turnover D β Xs x.1 x.2 - regretScale D a Xs b x.1 x.2)).mp ?_
  simpa only [sub_div,div_div,turnover,regretScale] using h.tracking ha hi h₂ hβ

/-- Tracking in mean absolute error. Same data, no coupling of limits,
no conditions on the Gaussian rank, no uniqueness of the minimizer. -/
theorem Follows.mean_tracking (h : Follows D a hiid b)
    (ha : ∀ i, (D a).loss ≤ (D i).loss) (hi : ∀ i, Integrable (D i).reference q)
    (h₂ : ∀ i, MemLp ((D i).contrast (D a)) 2 q) (hβ : 0 < β) :
    Tendsto (fun n => ∫ ω, |turnover D β Xs n ω - regretScale D a Xs b n ω| ∂P)
      atTop (𝓝 0) := by
  obtain ⟨_,_,_,_,_,hJ⟩ := joint D a hβ hiid hi h₂
  obtain ⟨hs,he⟩ := h.budget hi h₂
  refine hs.upgrade (turnover_integrable D hiid hi β)
    (fun n => .of_forall fun ω => turnover_nonneg D Xs hβ n ω) ?_
    (turnover_mean hJ hiid hi hβ ha h₂)
    (tendsto_inProbability_iff.mpr (h.approximation ha hi h₂ hβ))
  exact ((bestGain_second D a hiid hi h₂).tails.tendsto_integral
    (bestGain_limit hJ hiid hi hβ ha h₂)).congr (fun n => (he n).symm)

/-- After division by inverse temperature, different posteriors
incur asymptotically the same cumulative switching cost on the
same history, in mean absolute error on the √n scale. -/
theorem temperatures (D : I → Basin q) (a : I) (hiid : IsIIDSample q Xs P)
    (ha : ∀ i, (D a).loss ≤ (D i).loss) (hi : ∀ i, Integrable (D i).reference q)
    (h₂ : ∀ i, MemLp ((D i).contrast (D a)) 2 q)
    {γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) :
    Tendsto (fun n => ∫ ω, |turnover D β Xs n ω - turnover D γ Xs n ω| ∂P)
      atTop (𝓝 0) := by
  have h := follows_leaders D a hiid
  have hh := (h.mean_tracking ha hi h₂ hβ).add (h.mean_tracking ha hi h₂ hγ)
  rw [add_zero] at hh
  refine squeeze_zero (fun n => integral_nonneg fun _ => abs_nonneg _) (fun n => ?_) hh
  have hi' := (h.budget hi h₂).1.integrable n
  have h₁ := turnover_integrable D hiid hi β n
  have h₂' := turnover_integrable D hiid hi γ n
  refine le_trans ?_ (integral_add (h₁.sub hi').abs (h₂'.sub hi').abs).le
  exact integral_mono (h₁.sub h₂').abs ((h₁.sub hi').abs.add (h₂'.sub hi').abs)
    fun ω => by
      simp only [Pi.sub_apply]
      rw [abs_sub_comm (turnover D γ Xs n ω) (regretScale D a Xs (leaders D a Xs) n ω)]
      exact abs_sub_le ..

end Rati.SLT.Phase.Basin.Ensemble

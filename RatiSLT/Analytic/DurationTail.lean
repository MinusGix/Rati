/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.SmallCost
import RatiSLT.Analytic.RevisionPath

/-!
# A linear small-ball bound at conflicting references

Up to the first overspend, a fair account relative to two different
tied experts bounds their separation in terms of hindsight regret.
Stopping and controlling the overshoot in mean bounds the probability
of widely separated scores on histories that have spent very little.

Split at the midpoint. If the two reference scores are close at both
dates, their difference in a fresh block has to be small. Independence
and the central limit theorem yield a contraction for the limiting
distribution function. This gives an inverse square root tail bound
for the limiting time to exhaust a posterior revision budget.
-/

noncomputable section
namespace Rati.SLT.Phase.Basin.Ensemble

open MeasureTheory ProbabilityTheory Filter Topology Real Set SingularLearningTheory Function

open Learning Sequential Grid Sequential.Reflection

variable {I X Ω : Type*} [Fintype I] [Nonempty I]
  [mx : MeasurableSpace X] [m : MeasurableSpace Ω]
  {q : Measure X} [IsProbabilityMeasure q] {P : Measure Ω} [IsProbabilityMeasure P]
  {Xs : ℕ → Ω → X} {hiid : IsIIDSample q Xs P}
  {G : X → I → ℝ} {b : ℕ → Ω → ProbDist I ℝ}
  {ν : ProbabilityMeasure (State I)}

namespace SlowChange

variable {n : ℕ} {z : ℝ}

section Envelope
omit [Nonempty I] [Fintype I]

/-- Largest draw, normalized by the square root of the horizon. -/
def jump (g : X → ℝ) (Xs : ℕ → Ω → X) (n : ℕ) (ω : Ω) :=
  Reflection.peak (fun k => |g (Xs k ω)|) n / √n

variable {g : X → ℝ}

omit [IsProbabilityMeasure q] in
theorem jumps (hiid : IsIIDSample q Xs P) (hg : Measurable g) (h₂ : MemLp g 2 q) :
    Second P (jump g Xs) ∧ Tendsto (fun n => ∫ ω, jump g Xs n ω ∂P) atTop (𝓝 0) := by
  let U k ω := (g (Xs k ω))^2
  let V n ω := (∑ k ∈ Finset.range (n+1), U k ω) / (n:ℝ)
  let W := ∫ x, g x ^ 2 ∂q
  have hw : 0 ≤ W := integral_nonneg fun _ => sq_nonneg _
  have hm (n) : Measurable (jump g Xs n) := (peak_meas
    (n := n) (Y := fun k ω => |g (Xs k ω)|)
      (fun k _ => (hg.comp (hiid.measurePreserving k).measurable).abs)).div_const _
  have hi (k) : Integrable (U k) P :=
    (hiid.measurePreserving k).integrable_comp_of_integrable h₂.integrable_sq
  have he (k) : ∫ ω, U k ω ∂P = W := by
    have h := hiid.measurePreserving k
    unfold W
    rw [← h.map_eq,integral_map h.measurable.aemeasurable
      (hg.pow_const _).aestronglyMeasurable]
  have hv (n : ℕ) : Integrable (V n) P :=
    (integrable_finsetSum _ fun k _ => hi k).div_const _
  have hl (n : ℕ) ω : jump g Xs n ω ^ 2 ≤ V n ω := by
    rw [jump,div_pow,sq_sqrt (Nat.cast_nonneg _)]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    let S := ∑ k ∈ Finset.range (n+1), U k ω
    have hs : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hp : 0 ≤ Reflection.peak (fun k => |g (Xs k ω)|) n :=
      (abs_nonneg _).trans (Reflection.le_peak _ le_rfl)
    rw [← Real.le_sqrt hp hs]
    apply Reflection.peak_le
    intro k hk
    rw [Real.le_sqrt (abs_nonneg _) hs,sq_abs]
    exact Finset.single_le_sum (f := fun k => U k ω) (fun _ _ => sq_nonneg _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  have hL : Second P (jump g Xs) := by
    refine ⟨2*W,fun n => ?_⟩
    have hu : Integrable (fun ω => jump g Xs n ω ^ 2) P :=
      (hv n).mono' ((hm n).pow_const _).aestronglyMeasurable
        (.of_forall fun ω => by
          rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
          exact hl n ω)
    refine ⟨(memLp_two_iff_integrable_sq (hm n).aestronglyMeasurable).mpr hu,
      (integral_mono hu (hv n) (hl n)).trans ?_⟩
    unfold V
    rw [integral_div,integral_finsetSum _ fun k _ => hi k]
    simp only [he,Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    rcases eq_or_ne n 0 with hn|hn
    · rw [hn,Nat.cast_zero,div_zero]
      positivity
    rw [div_le_iff₀ (by positivity)]
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    nlinarith
  have ht : TendstoInMeasure P (jump g Xs) atTop (fun _ => 0) :=
    tendstoInMeasure_of_tendsto_ae (fun n => (hm n).aestronglyMeasurable)
      ((increment_small hiid hg h₂).mono fun _ hw => peak_small hw)
  refine ⟨hL,?_⟩
  simpa using hL.tails.tendsto_integral (ht.tendstoInDistribution fun n => (hm n).aemeasurable)

end Envelope

def stopped (R f : ℕ → ℝ) (z : ℝ) (n : ℕ) :=
  ∑ k ∈ Finset.range n, if R k ≤ z then f k else 0

theorem stop {R f : ℕ → ℝ} {L : ℝ} (hR : Monotone R) (hz : 0 ≤ z)
    (hy : ∀ k, -(2 * R k) ≤ ∑ l ∈ Finset.range k, f l)
    (hl : ∀ k < n, -L ≤ f k) (hL : 0 ≤ L) :
    -(2*z) - L ≤ stopped R f z n ∧
    (R n ≤ z → stopped R f z n = ∑ k ∈ Finset.range n, f k) := by
  induction n with
  | zero => simp [stopped]; linarith
  | succ n ih =>
    obtain ⟨hh,he⟩ := ih fun k hk => hl k (Nat.lt_succ_of_lt hk)
    rw [stopped,Finset.sum_range_succ,← stopped]
    by_cases hn : R n ≤ z
    · rw [ite_eq_left hn,he hn]
      exact ⟨by linarith only [hy n,hn,hl n (Nat.lt_succ_self n)],
        fun _ => (Finset.sum_range_succ ..).symm⟩
    rw [ite_eq_right hn,add_zero]
    exact ⟨hh,fun h => (hn ((hR (Nat.le_succ n)).trans h)).elim⟩

variable {D : I → Basin q} {a i j : I}

section
omit [Nonempty I]

omit [IsProbabilityMeasure q] [IsProbabilityMeasure P] in
theorem known (h : Follows D a hiid b) (k : ℕ) (z : ℝ) :
    ∃ A : Set Ω, MeasurableSet[past hiid k] A ∧
      A =ᵐ[P] {ω | switchingCost D a Xs b k ω ≤ z} := by
  have hm := h.regret_past k
  refine ⟨{ω | hm.mk _ ω * √k ≤ z},
    measurableSet_le (hm.stronglyMeasurable_mk.measurable.mul_const _) measurable_const,?_⟩
  filter_upwards [hm.ae_eq_mk] with ω hω
  simp only [← hω,regretScale]
  rcases eq_or_ne k 0 with rfl|hk
  · obtain ⟨_,_,he⟩ := bestLog_attained D a Xs 0 ω
    simp [switchingCost,← he,fitLog]
  rw [div_mul_cancel₀ _ (by positivity)]

def gate (R : ℕ → Ω → ℝ) (z : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  if R n ω ≤ z then 1 else 0

omit [IsProbabilityMeasure q] [IsProbabilityMeasure P] in
theorem predictable (h : Follows D a hiid b) (z : ℝ) :
    Stake hiid (gate (switchingCost D a Xs b) z) := by
  constructor
  · intro k
    obtain ⟨A,ha,he⟩ := known h k z
    have hm : Measurable[past hiid k] (A.indicator (1 : Ω → ℝ)) :=
      measurable_const.indicator ha
    refine hm.aestronglyMeasurable.congr ?_
    filter_upwards [he] with ω hω
    change ω ∈ A ↔ switchingCost D a Xs b k ω ≤ z at hω
    simp [gate,Set.indicator,hω]
  intro k ω
  unfold gate
  split <;> simp

def step (g : I → X → ℝ) (Xs : ℕ → Ω → X) (b : ℕ → Ω → ProbDist I ℝ)
    (k : ℕ) (ω : Ω) := ∑ l, b k ω l * g l (Xs k ω)

def balance (g : I → X → ℝ) (Xs : ℕ → Ω → X) (b : ℕ → Ω → ProbDist I ℝ)
    (R : ℕ → Ω → ℝ) (z : ℝ) (n : ℕ) (ω : Ω) :=
  stopped (fun k => R k ω) (fun k => step g Xs b k ω) z n / √n

theorem fair (h : Follows D a hiid b) {g : I → X → ℝ}
    (hg : ∀ l, Measurable (g l) ∧ MemLp (g l) 2 q ∧ (∫ x, g l x ∂q) = 0)
    (z : ℝ) (n : ℕ) :
    let W := balance g Xs b (switchingCost D a Xs b) z n
    Integrable W P ∧ ∫ ω, W ω ∂P = 0 := by
  let R := switchingCost D a Xs b
  let W l := earnings Xs (fun k ω => gate R z k ω * b k ω l) (g l) n
  have hu (l) : Integrable (W l) P ∧ ∫ ω, W l ω ∂P = 0 := by
    obtain ⟨ht,h₀⟩ := ((predictable h z).mul (h.past l)).fair
      (hg l).1 (hg l).2.1 (hg l).2.2
    exact ⟨ht.integrable n,h₀ n⟩
  have he : balance g Xs b R z n = fun ω => ∑ l, W l ω := by
    funext ω
    simp only [balance,stopped,W,earnings,← Finset.sum_div]
    rw [Finset.sum_comm (s := Finset.univ)]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : R k ω ≤ z <;> simp [gate,hk,step]
  change Integrable (balance g Xs b R z n) P ∧ _
  simp only [show switchingCost D a Xs b = R from rfl,he]
  refine ⟨integrable_finsetSum _ (fun l _ => (hu l).1),?_⟩
  rw [integral_finsetSum _ (fun l _ => (hu l).1)]
  exact Finset.sum_eq_zero fun l _ => (hu l).2

def against (G : X → I → ℝ) (i j l : I) (x : X) :=
  (G x l - G x i) + (G x l - G x j)

def cap (g : I → X → ℝ) (x : X) := ∑ l, |g l x|

omit m mx in
theorem above (G : X → I → ℝ) (Xs : ℕ → Ω → X) (b : ℕ → Ω → ProbDist I ℝ)
    (i j : I) (k : ℕ) (ω : Ω) :
    |step (against G i j) Xs b k ω| ≤ cap (against G i j) (Xs k ω) := by
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun l _ => ?_)
  rw [abs_mul,abs_of_nonneg ((b k ω).nonneg l)]
  exact mul_le_of_le_one_left (abs_nonneg _) ((b k ω).le_one l)

omit [Fintype I] in
theorem against_fair (hf : FairScores q G) (i j l : I) :
    Measurable (against G i j l) ∧ MemLp (against G i j l) 2 q ∧
      (∫ x, against G i j l x ∂q) = 0 := by
  obtain ⟨h₁,h₂,h₃⟩ := hf.diff l i
  obtain ⟨h₄,h₅,h₆⟩ := hf.diff l j
  refine ⟨h₁.add h₄,h₂.add h₅,?_⟩
  unfold against
  rw [integral_add (h₂.integrable (by norm_num)) (h₅.integrable (by norm_num)),h₃,h₆,add_zero]

omit m mx in
theorem payoff_sum (G : X → I → ℝ) (Xs : ℕ → Ω → X) (b : ℕ → Ω → ProbDist I ℝ)
    (i j : I) (n : ℕ) (ω : Ω) :
    (∑ k ∈ Finset.range n, step (against G i j) Xs b k ω) =
      (earned G Xs b n ω - scores G Xs n ω i) +
        (earned G Xs b n ω - scores G Xs n ω j) := by
  simp only [step,against,earned,scores,Finset.sum_apply,mul_add,mul_sub,
    Finset.sum_add_distrib,Finset.sum_sub_distrib]
  simp only [← Finset.sum_mul,ProbDist.sum_eq_one,one_mul]

end

omit mx m in
theorem coverage (G : X → I → ℝ) (Xs : ℕ → Ω → X) (b : ℕ → Ω → ProbDist I ℝ)
    (i j : I) (n : ℕ) (ω : Ω) {R : ℝ} (hr : 0 ≤ R)
    (h : R / √n = shortfall (state G Xs b n ω)) :
    |scores G Xs n ω i - scores G Xs n ω j| ≤
      2*R + ∑ k ∈ Finset.range n, step (against G i j) Xs b k ω := by
  rcases eq_or_ne n 0 with rfl|hn
  · simp [scores,hr]
  have he (l) : scores G Xs n ω l ≤ R + earned G Xs b n ω := by
    have hl : (state G Xs b n ω).1 l ≤ R / √n + (state G Xs b n ω).2 :=
      (Finset.le_sup' _ (Finset.mem_univ l)).trans_eq (by rw [h,shortfall,sub_add_cancel])
    simp only [state,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,
      ← div_eq_inv_mul,← add_div] at hl
    exact (div_le_div_iff_of_pos_right (by positivity)).mp hl
  rw [payoff_sum,abs_le]
  constructor <;> linarith only [he i,he j]

omit mx m in
theorem collateral (G : X → I → ℝ) (Xs : ℕ → Ω → X) (b : ℕ → Ω → ProbDist I ℝ)
    (i j : I) (n : ℕ) (ω : Ω) {R : ℕ → ℝ} (hr : ∀ k, 0 ≤ R k)
    (hm : Monotone R) (hs : ∀ k, R k / √k = shortfall (state G Xs b k ω)) (hz : 0 ≤ z) :
    let g := against G i j
    let f k := step g Xs b k ω
    let L := Reflection.peak (fun k => |cap g (Xs k ω)|) n
    0 ≤ 2*z + L + stopped R f z n ∧
      (R n ≤ z → |scores G Xs n ω i - scores G Xs n ω j| ≤ 2*z + L + stopped R f z n) := by
  intro g f L
  have he k := coverage G Xs b i j k ω (hr k) (hs k)
  have hl (k) (hk : k ≤ n) : |f k| ≤ L := (above G Xs b i j k ω).trans
    ((le_abs_self _).trans (Reflection.le_peak _ hk))
  have hL := (abs_nonneg _).trans (hl n le_rfl)
  have hy (k) : -(2*R k) ≤ ∑ l ∈ Finset.range k, f l := by
    have hw := (abs_nonneg _).trans (he k)
    exact neg_le_iff_add_nonneg'.mpr hw
  obtain ⟨hu,hv⟩ := stop hm hz hy (fun k hk => (abs_le.mp (hl k hk.le)).1) hL
  refine ⟨by linarith,fun h => ?_⟩
  rw [hv h]
  exact (he n).trans (add_le_add (by linarith) le_rfl)

def gap (G : X → I → ℝ) (Xs : ℕ → Ω → X) (i j : I) (n : ℕ) (ω : Ω) :=
  |scores G Xs n ω i - scores G Xs n ω j| / √n

/-- Even with unbounded one-step scores the expected overshoot
vanishes. The factor three can be replaced by any number above two. -/
theorem apart (h : Follows D a hiid b) (hf : FairScores q (optimalScores D a))
    (i j : I) {x d : ℝ} (hx : 0 < x) (hd : 0 < d) :
    ∀ᶠ n in atTop, P.real {ω | regretScale D a Xs b n ω ≤ x ∧
      d ≤ gap (optimalScores D a) Xs i j n ω} ≤ 3*x/d := by
  let G := optimalScores D a
  let g := against G i j
  let R := switchingCost D a Xs b
  have hg := against_fair hf i j
  have hM : Measurable (cap g) := Finset.measurable_fun_sum _ fun l _ => (hg l).1.abs
  have hL : MemLp (cap g) 2 q :=
    memLp_finsetSum Finset.univ (f := fun l x => |g l x|) fun l _ => (hg l).2.1.abs
  obtain ⟨hj,ht⟩ := jumps hiid hM hL
  filter_upwards [ht.eventually_le_const hx,eventually_gt_atTop 0] with n hn hn'
  let z := x * √n
  let U := balance g Xs b R z n
  let V ω := 2*x + jump (cap g) Xs n ω + U ω
  obtain ⟨hi,he⟩ := fair h hg z n
  have hv : Integrable V P :=
    ((integrable_const _).add (hj.integrable n)).add hi
  have hc : ∀ᵐ ω ∂P, 0 ≤ V ω ∧ (regretScale D a Xs b n ω ≤ x →
      gap G Xs i j n ω ≤ V ω) := by
    filter_upwards [h.monotone,h.nonneg,ae_all_iff.mpr h.shortfall] with ω hm hr hs
    have hh := collateral G Xs b i j n ω hr hm hs (z := z) (by unfold z; positivity)
    have hh' : 2*x = 2*z / √n := by unfold z; field_simp
    unfold V jump U balance
    rw [hh',← add_div,← add_div]
    exact ⟨div_nonneg hh.1 (by positivity),fun hu => div_le_div_of_nonneg_right
      (hh.2 ((div_le_iff₀ (by positivity)).mp hu)) (by positivity)⟩
  have hsub : {ω | regretScale D a Xs b n ω ≤ x ∧ d ≤ gap G Xs i j n ω} ≤ᵐ[P]
      {ω | d ≤ V ω} := by
    filter_upwards [hc] with ω hω h₀
    exact h₀.2.trans (hω.2 h₀.1)
  refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)).trans ?_
  rw [le_div_iff₀ hd,mul_comm]
  refine (mul_meas_ge_le_integral_of_nonneg (hc.mono fun _ hh => hh.1) hv d).trans ?_
  unfold V U R
  rw [integral_add ((integrable_const _).fun_add (hj.integrable n)) hi,
    integral_add (integrable_const _) (hj.integrable n),he,integral_const,probReal_univ,
    one_smul]
  linarith

omit [Fintype I] [Nonempty I] [IsProbabilityMeasure q] [IsProbabilityMeasure P] in
theorem gap_measurable (hiid : IsIIDSample q Xs P) (hf : FairScores q G)
    (i j : I) (n : ℕ) : Measurable (gap G Xs i j n) := by
  have hm := (scores_past hiid hf.meas n).mono ((past hiid).le n) le_rfl
  exact (((measurable_pi_apply i).comp hm).sub
    ((measurable_pi_apply j).comp hm)).abs.div_const _

/-- Distinct scores are separated on a fresh half of the data
with probability at least three quarters. -/
theorem fresh (hν : Limit q G ν) (hf : FairScores q G)
    (hne : ¬ (fun x => G x i) =ᵐ[q] fun x => G x j) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ n in atTop,
      (Stream.law q).real {z | gap G Stream.obs i j n z ≤ d} ≤ 1 / 4 := by
  classical
  obtain ⟨_,_,hb⟩ := pure_leader (Stream.iid q) hf.meas
  have ht := hb.of_limit hf hν
  let Q := (ν : Measure (State I))
  let v (z : State I) := |z.1 i - z.1 j|
  have hc : Continuous v := by unfold v; fun_prop
  have hp : ∀ᵐ z ∂Q, 0 < v z :=
    (hν.separated hf (Stream.iid q) hne).mono fun _ he => abs_pos.mpr (sub_ne_zero.mpr he)
  have ht' : Tendsto (fun k : ℕ => ∫ z, ({z | v z ≤ 1/(k+1)} : Set (State I)).indicator
      (fun _ => (1:ℝ)) z ∂Q) atTop (𝓝 0) := by
    rw [← integral_zero (State I) ℝ (μ := Q)]
    refine tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
      (fun k => (measurable_const.indicator
        (measurableSet_le hc.measurable measurable_const)).aestronglyMeasurable)
      (integrable_const _) (fun k => .of_forall fun z => ?_) ?_
    · simp only [Real.norm_eq_abs,indicator]
      split <;> norm_num
    filter_upwards [hp] with z hz
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hz] with k hk
    exact (indicator_of_notMem hk.not_ge _).symm
  obtain ⟨k,hk⟩ := (ht'.eventually_lt_const (by norm_num : (0:ℝ) < 1/4)).exists
  let d := 1 / ((k:ℝ)+1)
  have hu : IsClosed {z | v z ≤ d} := isClosed_le hc continuous_const
  rw [integral_indicator hu.measurableSet,setIntegral_const,smul_eq_mul,mul_one] at hk
  refine ⟨d,by unfold d; positivity,?_⟩
  filter_upwards [Dilation.closed_upper ht hu hk] with n hn
  simpa only [v,preimage,mem_ofPred_eq,state,Prod.smul_fst,Pi.smul_apply,smul_eq_mul,
    ← mul_sub,abs_mul,abs_inv,abs_of_nonneg (sqrt_nonneg _),gap,div_eq_inv_mul] using hn.le

omit [Fintype I] [Nonempty I] m mx in
theorem narrow {d : ℝ} {ω : Ω} (hn : 0 < n)
    (h₁ : gap G Xs i j n ω < d / 4) (h₂ : gap G Xs i j (2 * n) ω < d / 4) :
    gap G Stream.obs i j n (Blocks.data Xs n ω) ≤ d := by
  have hx : 0 < √(n:ℝ) := by positivity
  have hp : 0 < d := by
    have hz : 0 ≤ gap G Xs i j n ω := by unfold gap; positivity
    linarith
  have hs : √(↑(2 * n) : ℝ) ≤ 2*√n := by
    rw [← sq_le_sq₀ (by positivity) (by positivity),sq_sqrt (by positivity),mul_pow,
      sq_sqrt (by positivity)]
    push_cast
    linarith
  unfold gap at h₁ h₂ ⊢
  have he := ((div_lt_iff₀ (by positivity)).mp h₂).trans_le
    (mul_le_mul_of_nonneg_left hs (by positivity))
  rw [two_mul,split_scores,split_scores G Xs n n ω j] at he
  rw [div_le_iff₀ hx,abs_le]
  rw [div_lt_iff₀ hx] at h₁
  have hu := abs_lt.mp he
  have hv := abs_lt.mp h₁
  constructor <;> linarith only [hu.1,hu.2,hv.1,hv.2,mul_pos hp hx]

omit [Fintype I] [Nonempty I] [IsProbabilityMeasure q] [IsProbabilityMeasure P] in
theorem split (hiid : IsIIDSample q Xs P) {A : Set Ω} {B : Set (ℕ → X)}
    (ha : MeasurableSet[past hiid n] A) (hb : MeasurableSet B) :
    P.real (A ∩ Blocks.data Xs n ⁻¹' B) = P.real A * (Stream.law q).real B := by
  have he := SmallCost.fresh_block hiid ha (measurable_const.indicator hb
    (f := fun _ => (1:ℝ)))
  simp_rw [← indicator_comp_right (Blocks.data Xs n)] at he
  change (∫ ω in A, (Blocks.data Xs n ⁻¹' B).indicator (fun _ => (1:ℝ)) ω ∂P) = _ at he
  rw [setIntegral_indicator ((Blocks.preserves hiid n).measurable hb),integral_indicator hb,
    setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul,mul_one,mul_one] at he
  exact he

theorem two_dates (h : Follows D a hiid b) (hf : FairScores q (optimalScores D a))
    {x d : ℝ} (hx : 0 < x) (hd : 0 < d)
    (ht : ∀ᶠ n in atTop, (Stream.law q).real
      {z | gap (optimalScores D a) Stream.obs i j n z ≤ d} ≤ 1 / 4) :
    ∀ᶠ n in atTop, P.real {ω | regretScale D a Xs b (2 * n) ω ≤ x} ≤
      P.real {ω | regretScale D a Xs b n ω ≤ 2*x} * (1/4) + 36/d*x := by
  let G := optimalScores D a
  let R := switchingCost D a Xs b
  let H := regretScale D a Xs b
  let E (n : ℕ) (y : ℝ) := {ω | H n ω ≤ y ∧ d / 4 ≤ gap G Xs i j n ω}
  have hu := apart h hf i j (mul_pos two_pos hx) (show 0 < d / 4 by positivity)
  have hv := NoMotion.twice.eventually (apart h hf i j hx (show 0 < d / 4 by positivity))
  filter_upwards [ht,hu,hv,eventually_gt_atTop 0] with n hn h₁ h₂ hp
  obtain ⟨A,hA,ha⟩ := known h n (2*x*√n)
  have he : A =ᵐ[P] {ω | H n ω ≤ 2*x} := by
    filter_upwards [ha] with ω hω
    exact hω.trans (div_le_iff₀ (show 0 < √(n:ℝ) by positivity)).symm
  let B := {z | gap G Stream.obs i j n z ≤ d}
  have hB : MeasurableSet B :=
    measurableSet_le (gap_measurable (Stream.iid q) hf i j n) measurable_const
  have hs : {ω | H (2 * n) ω ≤ x} ≤ᵐ[P]
      ((A ∩ Blocks.data Xs n ⁻¹' B) ∪ E n (2*x)) ∪ E (2 * n) x := by
    filter_upwards [he,h.monotone] with ω hω hm h₂'
    have hl : H n ω ≤ 2*x := by
      have hw : √(↑(2 * n) : ℝ) ≤ 2*√n := by
        rw [← sq_le_sq₀ (by positivity) (by positivity),sq_sqrt (by positivity),mul_pow,
          sq_sqrt (by positivity)]
        push_cast
        linarith
      rw [show H n ω = R n ω / √n from rfl,div_le_iff₀ (by positivity)]
      exact (hm (show n ≤ 2*n by omega)).trans
        (((div_le_iff₀ (by positivity : 0 < √(↑(2 * n):ℝ))).mp h₂').trans
          ((mul_le_mul_of_nonneg_left hw hx.le).trans_eq (by ring)))
    by_cases hz : d / 4 ≤ gap G Xs i j (2 * n) ω
    · exact .inr ⟨h₂',hz⟩
    by_cases hy : d / 4 ≤ gap G Xs i j n ω
    · exact .inl (.inr ⟨hl,hy⟩)
    exact .inl (.inl ⟨hω.mpr hl,narrow hp (lt_of_not_ge hy) (lt_of_not_ge hz)⟩)
  refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hs)).trans
    ((measureReal_union_le _ _).trans ?_)
  refine (add_le_add (measureReal_union_le _ _) h₂).trans ?_
  rw [split hiid hA hB,measureReal_congr he]
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hn measureReal_nonneg) h₁)
    le_rfl).trans_eq ?_
  unfold H
  ring

/-- Iterating the half-sample comparison absorbs the initial term. -/
theorem linear {F : ℝ → ℝ} {K : ℝ} (hk : 0 < K)
    (h : ∀ x, 0 < x → F x ≤ F (2 * x) * (1 / 4) + K * x)
    (hb : ∀ x, F x ≤ 1) {x : ℝ} (hx : 0 < x) : F x ≤ 2*K*x := by
  have hu (n : ℕ) (y : ℝ) (hy : 0 < y) : F y ≤ 2*K*y + (1/4)^n := by
    induction n generalizing y with
    | zero =>
      rw [pow_zero]
      exact (hb y).trans (le_add_of_nonneg_left (by positivity))
    | succ n ih =>
      rw [pow_succ]
      linarith only [h y hy,ih (2*y) (by positivity)]
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)).const_add (2*K*x)
  rw [add_zero] at ht
  exact ge_of_tendsto' ht fun n => hu n x hx

end SlowChange

variable {D : I → Basin q} {a : I}

open SlowChange

/-- Linear upper bound on the CDF at zero for a general competing
face. No nonsingularity assumption on the score covariance. -/
theorem shortfall_linear (hν : Limit q (optimalScores D a) ν)
    (hi : ∀ i, Integrable (D i).reference q)
    (h₂ : ∀ i, MemLp ((D i).contrast (D a)) 2 q)
    (hc : ∃ i, (D i).loss = (D a).loss ∧ ¬ (D i).reference =ᵐ[q] (D a).reference) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 < x →
      (ν : Measure (State I)).real {z | shortfall z ≤ x} ≤ C*x := by
  have hf := fair_optimal D a hi h₂
  have h := follows_leaders D a (Stream.iid q)
  have hp := turnover_positive_density hν hi h₂ hc
  have ht (x : ℝ) := Straddle.cdf (h.regret_limit hν hi h₂) hp x
  obtain ⟨i,hg,hne⟩ := hc
  have hn : ¬ (fun x => optimalScores D a x i) =ᵐ[q] fun x => optimalScores D a x a := by
    intro he
    apply hne
    filter_upwards [he] with z hz
    simp only [optimalScores,payoff,tied_self,(mem_tied D a i).mpr hg,↓reduceIte] at hz
    change (D i).reference z - (D a).reference z =
      (D a).reference z - (D a).reference z at hz
    exact sub_left_inj.mp hz
  obtain ⟨d,hd,ht'⟩ := SlowChange.fresh hν hf hn
  let Q := (ν : Measure (State I)).map shortfall
  have he : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff
    continuous_shortfall.measurable.aemeasurable).mpr inferInstance
  have hu (x : ℝ) (hx : 0 < x) : Q.real (Iic x) ≤ Q.real (Iic (2*x)) * (1/4) + 36/d*x :=
    le_of_tendsto_of_tendsto ((ht x).comp NoMotion.twice)
      (((ht (2*x)).mul_const (1/4)).add_const (36/d*x)) (two_dates h hf hx hd ht')
  refine ⟨2*(36/d),by positivity,fun x hx => ?_⟩
  have hb := linear (F := fun y => Q.real (Iic y)) (by positivity) hu
    (fun _ => measureReal_le_one) hx
  rw [measureReal_def,Measure.map_apply continuous_shortfall.measurable measurableSet_Iic] at hb
  exact hb

/-- Uniform in positive budget multiples d and positive times t.
The limiting duration is measured in units of squared budget scale. -/
theorem duration_tail (hν : Limit q (optimalScores D a) ν)
    (hi : ∀ i, Integrable (D i).reference q)
    (h₂ : ∀ i, MemLp ((D i).contrast (D a)) 2 q)
    (hc : ∃ i, (D i).loss = (D a).loss ∧ ¬ (D i).reference =ᵐ[q] (D a).reference) :
    ∃ C : ℝ, 0 < C ∧ ∀ d t : ℝ, 0 < d → 0 < t →
      (ν : Measure (State I)).real {z | t ≤ (d / shortfall z)^2} ≤ C*d/√t := by
  obtain ⟨C,hC,hu⟩ := shortfall_linear hν hi h₂ hc
  refine ⟨C,hC,fun d t hd ht => ?_⟩
  rw [mul_div_assoc]
  refine (measureReal_mono ?_).trans (hu (d/√t) (by positivity))
  intro z hz
  change shortfall z ≤ _
  by_cases hp : 0 < shortfall z
  · have hh := Real.sqrt_le_sqrt (show t ≤ (d/shortfall z)^2 from hz)
    rw [sqrt_sq (by positivity)] at hh
    exact (le_div_iff₀ (by positivity)).mpr
      ((mul_comm _ _).trans_le ((le_div_iff₀ hp).mp hh))
  exact le_trans (le_of_not_gt hp) (by positivity)

end Rati.SLT.Phase.Basin.Ensemble

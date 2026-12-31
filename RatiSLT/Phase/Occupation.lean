/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Phase.Reflection
import RatiSLT.Phase.LogAverage

/-!
# How much time can tied scores spend near one another?

An L² centered walk visits a translated interval of radius R at
most O((R+1)√n) times in expectation through time n. The center
and radius can be chosen afresh for each horizon. The proof uses
a clipped quadratic potential with an explicit one-step lower
bound and makes no lattice or density assumptions.

On logarithmically growing strips this gives an almost sure
quarter-power estimate for predictable martingale transforms. It
is designed for the disagreement between an empirical reference
leader and an allocation based on singular marginal likelihoods.
-/

noncomputable section
namespace Rati.SLT.Phase.Sequential

open MeasureTheory ProbabilityTheory Filter Topology Real Set SingularLearningTheory Function

open Reflection LogAverage

namespace Occupation

/-- Maximizer of 2ux − u² subject to |u| ≤ K. -/
def clip (K x : ℝ) := max (-K) (min x K)

def potential (K x : ℝ) := 2 * clip K x * x - clip K x ^ 2

def gain (x : ℝ) := clip 1 x ^ 2

variable {x y u K : ℝ}

theorem bounded (hK : 0 ≤ K) (x : ℝ) : |clip K x| ≤ K :=
  abs_le.mpr ⟨le_max_left ..,max_le (by linarith) (min_le_right ..)⟩

theorem center (h : |x| ≤ K) : clip K x = x := by
  obtain ⟨hl,hu⟩ := abs_le.mp h
  rw [clip,min_eq_left hu,max_eq_right hl]

theorem maximizes (x : ℝ) (h : |u| ≤ K) : 2*u*x-u^2 ≤ potential K x := by
  obtain ⟨hl,hu⟩ := abs_le.mp h
  have hp := (abs_nonneg u).trans h
  unfold potential
  rcases le_total x (-K) with he|he
  · rw [clip,min_eq_left (by linarith),max_eq_left he]
    nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr he),sq_nonneg (u+K)]
  rcases le_total K x with hx|hx
  · rw [clip,min_eq_right hx,max_eq_right (by linarith)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hx),sq_nonneg (u-K)]
  rw [center (abs_le.mpr ⟨he,hx⟩)]
  nlinarith [sq_nonneg (x-u)]

theorem shift_le (hK : 0 ≤ K) (x y : ℝ) :
    potential K x - potential K y ≤ 2*K*|x-y| := by
  have hh := maximizes y (bounded hK x)
  have hu := (le_abs_self (clip K x * (x-y))).trans
    ((abs_mul ..).trans_le (mul_le_mul_of_nonneg_right (bounded hK x) (abs_nonneg _)))
  rw [potential]
  linarith

theorem growth (hK : 0 ≤ K) (x z : ℝ) :
    |potential K (x-z) - potential K (-z)| ≤ 2*K*|x| := by
  have hl := shift_le hK (-z) (x-z)
  rw [abs_sub_comm,sub_neg_eq_add,sub_add_cancel] at hl
  have hr := shift_le hK (x-z) (-z)
  rw [sub_neg_eq_add,sub_add_cancel] at hr
  exact abs_le.mpr ⟨by linarith,hr⟩

theorem gain_pos (x) : 0 ≤ gain x := sq_nonneg _

theorem gain_le (x) : gain x ≤ 1 := by
  simpa [gain] using sq_le_sq.mpr ((bounded zero_le_one x).trans (le_abs_self _))

theorem gain_zero {x} (h : gain x = 0) : x = 0 := by
  have hx : max (-1 : ℝ) (min x 1) = 0 := sq_eq_zero_iff.mp h
  cases le_total x 1 with
  | inl hl =>
    rw [min_eq_left hl] at hx
    rcases le_total (-1) x with hh|hh
    · rwa [max_eq_right hh] at hx
    rw [max_eq_left hh] at hx
    norm_num at hx
  | inr hu =>
    rw [min_eq_right hu] at hx
    norm_num at hx

theorem clip_gain (y : ℝ) : gain y ≤ clip 1 y * y := by
  rcases le_total y (-1) with hl|hl
  · simp only [gain,clip,min_eq_left (show y ≤ 1 by linarith),max_eq_left hl]
    linarith
  rcases le_total 1 y with hu|hu
  · simp only [gain,clip,min_eq_right hu,max_eq_right (by norm_num : (-1:ℝ) ≤ 1)]
    linarith
  simp only [gain,center (abs_le.mpr ⟨hl,hu⟩),sq,le_refl]

/-- The improvement after a fresh observation dominates a bounded
positive gain whenever the old score is inside the interval. -/
theorem step (hK : 1 ≤ K) (x y : ℝ) :
    potential K x + 2 * clip K x * y +
      (if |x| ≤ K - 1 then gain y else 0) ≤ potential K (x+y) := by
  split
  next h =>
    have hb : |x + clip 1 y| ≤ K :=
      (abs_add_le ..).trans (by linarith [bounded zero_le_one y])
    have he := maximizes (x+y) hb
    rw [potential,center (h.trans (by linarith : K-1 ≤ K))]
    linarith only [he,clip_gain y,show gain y = clip 1 y ^ 2 from rfl]
  next =>
    have he := maximizes (x+y) (bounded (zero_le_one.trans hK) x)
    rw [potential]
    linarith

theorem continuous_clip (K : ℝ) : Continuous (clip K) :=
  continuous_const.max (continuous_id.min continuous_const)

theorem continuous_potential (K : ℝ) : Continuous (potential K) :=
  ((continuous_const.mul (continuous_clip K)).mul continuous_id).sub ((continuous_clip K).pow 2)

theorem measurable_gain : Measurable gain := (continuous_clip 1).measurable.pow_const _

variable {X Ω : Type*} [mx : MeasurableSpace X] [m : MeasurableSpace Ω]
  {q : Measure X} [IsProbabilityMeasure q] {P : Measure Ω} [IsProbabilityMeasure P]
  {Xs : ℕ → Ω → X} {g : X → ℝ} {n : ℕ}

omit [IsProbabilityMeasure P] [IsProbabilityMeasure q] in
/-- Centering the potential at the initial position makes the final
estimate uniform over translations. -/
theorem integrable_potential (hK : 0 ≤ K) {S : Ω → ℝ} (hi : Integrable S P) (z : ℝ) :
    Integrable (fun ω => potential K (S ω - z) - potential K (-z)) P := by
  refine (hi.abs.const_mul (2*K)).mono'
    (((continuous_potential K).comp_aestronglyMeasurable
      (hi.aestronglyMeasurable.sub aestronglyMeasurable_const)).sub
        aestronglyMeasurable_const) ?_
  exact .of_forall fun ω => by rw [Real.norm_eq_abs]; exact growth hK _ _

theorem integrable_gain (hg : Measurable g) : Integrable (fun x => gain (g x)) q :=
  (integrable_const (1:ℝ)).mono' (measurable_gain.comp hg).aestronglyMeasurable
    (.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (gain_pos _)]
      exact gain_le _)

theorem cost_pos (hg : Measurable g) (hn : ¬ g =ᵐ[q] 0) :
    0 < ∫ x, gain (g x) ∂q := by
  have hp (x) := gain_pos (g x)
  refine (integral_nonneg hp).lt_of_ne fun he => hn ?_
  have hz := (integral_eq_zero_iff_of_nonneg_ae
    (.of_forall hp) (integrable_gain hg)).mp he.symm
  exact hz.mono fun _ hx => gain_zero hx

theorem walk_two (hiid : IsIIDSample q Xs P) (hg : Measurable g)
    (h₂ : MemLp g 2 q) (he : ∫ x, g x ∂q = 0) (n) :
    MemLp (total g Xs n) 2 P ∧
      (∫ ω, total g Xs n ω ^ 2 ∂P) = n * ∫ x, g x ^ 2 ∂q := by
  unfold total
  simpa using isometry hiid (w := fun _ _ => 1)
    (fun _ => aestronglyMeasurable_const) (fun _ _ => by norm_num) hg h₂ he n

theorem walk_mean (hiid : IsIIDSample q Xs P) (hg : Measurable g)
    (h₂ : MemLp g 2 q) (he : ∫ x, g x ∂q = 0) (n) :
    (∫ ω, |total g Xs n ω| ∂P) ≤ √n * √(∫ x, g x ^ 2 ∂q) := by
  obtain ⟨hi,hv⟩ := walk_two hiid hg h₂ he n
  have hh := variance_nonneg (fun ω => |total g Xs n ω|) P
  rw [variance_eq_sub (show MemLp (fun ω => |total g Xs n ω|) 2 P from hi.abs)] at hh
  simp only [Pi.pow_apply,sq_abs,hv] at hh
  rw [← sqrt_mul (Nat.cast_nonneg _)]
  exact Real.le_sqrt_of_sq_le (sub_nonneg.mp hh)

omit [IsProbabilityMeasure P] [IsProbabilityMeasure q] in
theorem fresh_product (hiid : IsIIDSample q Xs P)
    {w : Ω → ℝ} (hm : Measurable[past hiid n] w) (hi : Integrable w P)
    (hg : Measurable g) (hf : Integrable g q) :
    Integrable (fun ω => w ω * g (Xs n ω)) P ∧
    (∫ ω, w ω * g (Xs n ω) ∂P) = (∫ ω, w ω ∂P) * ∫ x, g x ∂q := by
  have hh := new_factor hiid n hg hm
  have he := hiid.measurePreserving n
  have hu : Integrable (g ∘ Xs n) P := he.integrable_comp_of_integrable hf
  refine ⟨hh.integrable_mul hi hu,?_⟩
  refine (hh.integral_mul_eq_mul_integral hi.aestronglyMeasurable hu.aestronglyMeasurable).trans ?_
  rw [Function.comp_def,← integral_map he.measurable.aemeasurable hg.aestronglyMeasurable,
    he.map_eq]

/-- Integrating the potential inequality removes the linear term.
The positive term factors into the probability of occupying the
interval and the same strictly positive constant at all dates. -/
theorem visit (hiid : IsIIDSample q Xs P) (hg : Measurable g)
    (h₂ : MemLp g 2 q) (he : ∫ x, g x ∂q = 0) (hK : 1 ≤ K) (z : ℝ) (n : ℕ) :
    let A := {ω | |total g Xs n ω - z| ≤ K-1}
    let V (i) (ω) := potential K (total g Xs i ω - z) - potential K (-z)
    (∫ ω, V n ω ∂P) + P.real A * (∫ x, gain (g x) ∂q) ≤ ∫ ω, V (n+1) ω ∂P := by
  intro A V
  let L ω := 2 * clip K (total g Xs n ω - z)
  have hs := total_past hiid hg n
  have hm : Measurable[past hiid n] L := measurable_const.mul
    ((continuous_clip K).measurable.comp (hs.sub measurable_const))
  have h₀ := zero_le_one.trans hK
  have hi : Integrable L P :=
    (integrable_const (2*K)).mono' ((hm.mono ((past hiid).le n) le_rfl).aestronglyMeasurable)
      (.of_forall fun ω => by
        unfold L
        rw [Real.norm_eq_abs,abs_mul,abs_of_pos zero_lt_two]
        exact mul_le_mul_of_nonneg_left (bounded h₀ _) zero_le_two)
  have hA : MeasurableSet[past hiid n] A :=
    by
      let : MeasurableSpace Ω := past hiid n
      exact measurableSet_le (hs.sub measurable_const).abs measurable_const
  have hA' := (past hiid).le n _ hA
  obtain ⟨hl,hL⟩ := fresh_product hiid hm hi hg (h₂.integrable (by norm_num))
  rw [he,mul_zero] at hL
  obtain ⟨hd,hD⟩ := fresh_product hiid (w := A.indicator 1) (measurable_const.indicator hA)
    ((integrable_const _).indicator hA') (g := fun x => gain (g x))
    (measurable_gain.comp hg) (integrable_gain hg)
  rw [integral_indicator_one hA'] at hD
  have hv (k) : Integrable (V k) P :=
    integrable_potential h₀ ((walk_two hiid hg h₂ he k).1.integrable (by norm_num)) z
  have hu : (∫ ω, V n ω + L ω * g (Xs n ω) + A.indicator 1 ω * gain (g (Xs n ω)) ∂P)
      ≤ ∫ ω, V (n+1) ω ∂P := by
    refine integral_mono (((hv n).add hl).add hd) (hv _) fun ω => ?_
    have hv' : total g Xs (n+1) ω - z = total g Xs n ω - z + g (Xs n ω) := by
      rw [total,total,Finset.sum_range_succ]
      ring
    have hb := step hK (total g Xs n ω - z) (g (Xs n ω))
    simp only [V,L,hv',A,indicator,mem_ofPred_eq,Pi.one_apply,ite_mul,
      one_mul,zero_mul]
    linarith
  erw [integral_add ((hv n).add hl) hd,integral_add (hv n) hl,hL,add_zero,hD] at hu
  exact hu

/-- Uniform interval occupation estimate for centered iid walks.
The constant depends only on the law of one increment. -/
theorem occupation (hiid : IsIIDSample q Xs P) (hg : Measurable g)
    (h₂ : MemLp g 2 q) (he : ∫ x, g x ∂q = 0) (hn : ¬ g =ᵐ[q] 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (z R : ℝ), 0 ≤ R →
      ∑ k ∈ Finset.range n, P.real {ω | |total g Xs k ω - z| ≤ R} ≤ C * (R+1) * √n := by
  let c := ∫ x, gain (g x) ∂q
  have hc : 0 < c := cost_pos hg hn
  refine ⟨2 * √(∫ x, g x ^ 2 ∂q) / c,by positivity,?_⟩
  intro n z R hR
  let V (k) (ω) := potential (R+1) (total g Xs k ω - z) - potential (R+1) (-z)
  have hh (k : ℕ) : (∑ i ∈ Finset.range k, P.real {ω | |total g Xs i ω - z| ≤ R}) * c ≤
      ∫ ω, V k ω ∂P := by
    induction k with
    | zero => simp [V,total]
    | succ k ih =>
      rw [Finset.sum_range_succ,add_mul]
      refine le_trans (add_le_add ih le_rfl) ?_
      simpa only [add_sub_cancel_right] using visit hiid hg h₂ he
        (K := R+1) (by linarith) z k
  have hs := (walk_two hiid hg h₂ he n).1.integrable (by norm_num)
  have hi : Integrable (V n) P := integrable_potential (by positivity) hs z
  have hl := integral_mono hi (hs.abs.const_mul (2*(R+1))) (fun ω =>
    (le_abs_self (V n ω)).trans (growth (by positivity) _ _))
  rw [integral_const_mul] at hl
  apply le_of_mul_le_mul_right _ hc
  refine (hh n).trans (hl.trans ((mul_le_mul_of_nonneg_left
    (walk_mean hiid hg h₂ he n) (by positivity)).trans_eq ?_))
  field_simp

/-- Regularized at the two small sample sizes. -/
def rate (p : ℝ) (n : ℕ) := √√((n:ℝ)+2) * clock n ^ p

variable {p : ℝ}

theorem rate_pos (p : ℝ) (n) : 0 < rate p n := by
  unfold rate
  have := clock_pos n
  positivity

theorem rate_mono (hp : 0 < p) : Monotone (rate p) := by
  intro i j hij
  unfold rate
  have := clock_pos i
  gcongr
  exact clock_mono hij

theorem rate_top (hp : 0 < p) : Tendsto (rate p) atTop atTop :=
  (tendsto_sqrt_atTop.comp (tendsto_sqrt_atTop.comp
    (tendsto_atTop_add_const_right _ (2:ℝ) tendsto_natCast_atTop_atTop)))
    |>.atTop_mul_atTop₀ ((tendsto_rpow_atTop hp).comp clock_top)

theorem rate_log (p r : ℝ) :
    Tendsto (fun n => clock n ^ r / rate p n) atTop (𝓝 0) := by
  have ht := (isLittleO_log_rpow_rpow_atTop (r-p)
    (by norm_num : (0:ℝ) < 1/2 * (1/2))).tendsto_div_nhds_zero
  refine (ht.comp (tendsto_atTop_add_const_right _ (2:ℝ) tendsto_natCast_atTop_atTop)).congr
    fun n => ?_
  simp only [comp_apply,rate,rpow_mul (by positivity : (0:ℝ) ≤ n+2),← sqrt_eq_rpow]
  rw [rpow_sub (show 0 < log (n+2:ℝ) from clock_pos n)]
  unfold clock
  ring

theorem rate_small (p : ℝ) :
    Tendsto (fun n => rate p n / √n) atTop (𝓝 0) := by
  have ht : Tendsto (fun n => rate p n / √((n:ℝ)+2)) atTop (𝓝 0) := by
    have hh := (isLittleO_log_rpow_rpow_atTop p
      (by norm_num : (0:ℝ) < 1/2 * (1/2))).tendsto_div_nhds_zero
    refine (hh.comp (tendsto_atTop_add_const_right _ (2:ℝ) tendsto_natCast_atTop_atTop)).congr
      fun n => ?_
    simp only [comp_apply,rate,clock,rpow_mul (by positivity : (0:ℝ) ≤ n+2),← sqrt_eq_rpow]
    field_simp
    rw [sq_sqrt (by positivity)]
  refine squeeze_zero' (.of_forall fun n => div_nonneg (rate_pos _ _).le (sqrt_nonneg _)) ?_
    (show Tendsto (fun n => rate p n / √((n:ℝ)+2) * 2) atTop (𝓝 0) by simpa using ht.mul_const 2)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hs : √((n:ℝ)+2) ≤ √n * 2 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_sqrt (by positivity),mul_pow,sq_sqrt (by positivity)]
    linarith
  have hh := rate_pos p n
  field_simp
  linarith

open Finset in
/-- A dyadic summation criterion with no monotonicity requirement
on the individual summands. -/
theorem blocks {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n)
    (hs : Summable fun k : ℕ => ∑ n ∈ Finset.Ico (2^k) (2^(k+1)), f n) : Summable f := by
  let g (k : ℕ) := ∑ n ∈ Finset.Ico (2^k) (2^(k+1)), f n
  have h (k) : ∑ n ∈ Finset.range (2^k), f n = f 0 + ∑ j ∈ Finset.range k, g j := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← sum_range_add_sum_Ico _ (show (2:ℕ)^k ≤ 2^(k+1) by rw [pow_succ]; omega),
        ih,sum_range_succ,add_assoc]
  refine summable_of_sum_range_le (c := f 0 + ∑' j, g j) hf fun n => ?_
  refine le_trans (sum_le_sum_of_subset_of_nonneg
    (range_mono (Nat.lt_two_pow_self (n := n)).le) (fun i _ _ => hf i)) ?_
  rw [h]
  exact add_le_add le_rfl (hs.sum_le_tsum _ fun j _ => sum_nonneg fun i _ => hf i)

theorem dyadic_log {p : ℝ} (hp : 1 < p) :
    Summable fun k : ℕ => 1 / clock (2^k) ^ p := by
  have hl : 0 < log 2 := Real.log_pos (by norm_num)
  have he := ((Real.summable_one_div_nat_rpow.mpr hp).div_const ((log 2)^p))
  refine (summable_nat_add_iff 1).mp ?_
  refine Summable.of_nonneg_of_le (fun k => by
    have := clock_pos (2^(k+1))
    positivity) ?_ ((summable_nat_add_iff 1).mpr he)
  intro k
  have hc : ((k+1 : ℕ) : ℝ) * log 2 ≤ clock (2^(k+1)) := by
    unfold clock
    rw [Nat.cast_pow,Nat.cast_ofNat,← Real.log_pow]
    exact Real.log_le_log (by positivity) (by linarith)
  rw [div_div,← Real.mul_rpow (Nat.cast_nonneg _) hl.le]
  exact one_div_le_one_div_of_le (by positivity)
    (Real.rpow_le_rpow (by positivity) hc (zero_lt_one.trans hp).le)

theorem block_ratio {C : ℝ} (hC : 0 ≤ C) (n : ℕ) :
    C * clock (2*n) * √(↑(2*n) : ℝ) / rate p n ^ 2 ≤
      4 * C * (1 / clock n ^ (p+p-1)) := by
  have hc := clock_pos n
  have hl : clock (2*n) ≤ 2 * clock n := by
    unfold clock
    rw [← Nat.cast_ofNat (R := ℝ) (n := 2), ← Real.log_pow,Nat.cast_mul]
    apply Real.log_le_log (by positivity)
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hs : √(↑(2*n) : ℝ) ≤ 2 * √((n:ℝ)+2) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_sqrt (by positivity), mul_pow,sq_sqrt (by positivity),Nat.cast_mul]
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) n]
  refine le_trans (b := C * (2*clock n) * (2*√((n:ℝ)+2)) / rate p n ^ 2)
    (div_le_div_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_left hl hC) hs (sqrt_nonneg _) (by positivity))
      (sq_nonneg _)) ?_
  rw [rate,mul_pow,sq_sqrt (sqrt_nonneg _),rpow_sub hc,rpow_add hc,rpow_one]
  have := Real.rpow_pos_of_pos hc p
  field_simp
  linarith

/-- Cumulative quadratic variation of order √n log n suffices
for the stated strong rate. -/
theorem series {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i) (hp : 1 < p)
    {C : ℝ} (hC : 0 ≤ C)
    (hs : ∀ n : ℕ, ∑ i ∈ Finset.range n, f i ≤ C * clock n * √n) :
    Summable fun i => f i / (rate p i)^2 := by
  refine blocks (fun n => div_nonneg (hf _) (sq_nonneg _)) ?_
  refine Summable.of_nonneg_of_le (fun k => Finset.sum_nonneg fun _ _ =>
    div_nonneg (hf _) (sq_nonneg _)) ?_
    ((dyadic_log (show 1 < p+p-1 by linarith)).mul_left (4*C))
  intro k
  let n : ℕ := 2^k
  rw [pow_succ',show (2:ℕ)^k = n from rfl]
  refine le_trans (b := ∑ i ∈ Finset.Ico n (2*n), f i / rate p n ^ 2)
    (Finset.sum_le_sum fun i hi => div_le_div_of_nonneg_left (hf i) (sq_pos_of_pos (rate_pos ..))
      (pow_le_pow_left₀ (rate_pos _ _).le
        (rate_mono (zero_lt_one.trans hp) (Finset.mem_Ico.mp hi).1) _)) ?_
  rw [← Finset.sum_div]
  have hh := Finset.sum_le_sum_of_subset_of_nonneg
    (s := Finset.Ico n (2*n)) (t := Finset.range (2*n)) (fun _ hi =>
      Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2) (fun i _ _ => hf i)
  exact (div_le_div_of_nonneg_right (hh.trans (hs _)) (sq_nonneg _)).trans (block_ratio hC n)

def strip (g : X → ℝ) (Xs : ℕ → Ω → X) (C : ℝ) (n : ℕ) : Set Ω :=
  {ω | |total g Xs n ω| ≤ C * clock n}

omit [IsProbabilityMeasure q] [IsProbabilityMeasure P] in
theorem strip_past (hiid : IsIIDSample q Xs P) (hg : Measurable g) (C n) :
    MeasurableSet[past hiid n] (strip g Xs C n) := by
  have hh := total_past hiid hg n
  let : MeasurableSpace Ω := past hiid n
  exact measurableSet_le hh.abs measurable_const

theorem strip_sum (hiid : IsIIDSample q Xs P) (hg : Measurable g) (h₂ : MemLp g 2 q)
    (he : ∫ x, g x ∂q = 0) (hn : ¬ g =ᵐ[q] 0) {C : ℝ} (hC : 0 ≤ C)
    (hp : 1 < p) :
    Summable fun n => P.real (strip g Xs C n) / rate p n ^ 2 := by
  obtain ⟨M,hM,hh⟩ := occupation hiid hg h₂ he hn
  have h₀ := clock_pos 0
  refine series (fun n => measureReal_nonneg) hp
    (C := M * (C + 1 / clock 0)) (by positivity) fun n => ?_
  have h₁ := clock_pos n
  have hu := hh n 0 (C * clock n) (by positivity)
  simp only [sub_zero] at hu
  refine (Finset.sum_le_sum (s := Finset.range n) fun k hk => measureReal_mono
    (s₁ := strip g Xs C k) (s₂ := {ω | |total g Xs k ω| ≤ C * clock n}) ?_).trans
    (hu.trans ?_)
  · exact fun _ hx => le_trans hx (mul_le_mul_of_nonneg_left
      (clock_mono (Finset.mem_range.mp hk).le) hC)
  · have hl : 1 ≤ 1 / clock 0 * clock n :=
      le_trans (le_of_eq (one_div_mul_cancel h₀.ne').symm)
        (mul_le_mul_of_nonneg_left (clock_mono (Nat.zero_le n)) (by positivity))
    rw [mul_assoc M (C + _),add_mul]
    gcongr

variable {w : ℕ → Ω → ℝ}

theorem transform (hiid : IsIIDSample q Xs P) (hg : Measurable g)
    (h₂ : MemLp g 2 q) (he : ∫ x, g x ∂q = 0) (hp : 1 < p)
    (hm : ∀ k, AEStronglyMeasurable[past hiid k] (w k) P)
    (hw : ∀ k ω, |w k ω| ≤ 1)
    (hs : Summable (fun n => (∫ ω, w n ω ^ 2 ∂P) / rate p n ^ 2)) :
    ∀ᵐ ω ∂P, Tendsto (fun n =>
      (∑ i ∈ Finset.range n, w i ω * g (Xs i ω)) / rate p n) atTop (𝓝 0) := by
  let u (k) := (hm k).mk _
  have hu (k) : Measurable[past hiid k] (u k) := (hm k).stronglyMeasurable_mk.measurable
  have hv (k) : w k =ᵐ[P] u k := (hm k).ae_eq_mk
  let Y (k) (ω) := u k ω * g (Xs k ω)
  have hY (k) : StronglyMeasurable[past hiid (k+1)] (Y k) :=
    (((hu k).mono ((past hiid).mono k.le_succ) le_rfl).mul
      (hg.comp (observed hiid (Nat.lt_succ_self k)))).stronglyMeasurable
  have hg' (k) := h₂.comp_measurePreserving (hiid.measurePreserving k)
  have hi (k) : MemLp (Y k) 2 P := by
    refine (hg' k).norm.mono' ((hY k).aestronglyMeasurable.mono ((past hiid).le _)) ?_
    filter_upwards [hv k] with ω hω
    simp only [Y,Real.norm_eq_abs,abs_mul,comp_apply,← hω]
    exact mul_le_of_le_one_left (abs_nonneg _) (hw k ω)
  have hz (k) : P[Y k | past hiid k] =ᵐ[P] 0 := by
    have hl := (hg' k).integrable (by norm_num)
    have hh := fresh_mean hiid k (f := fun _ => g) (hg.comp measurable_snd) hl
    refine (condExp_mul_of_aestronglyMeasurable_left (hu k).aestronglyMeasurable
      ((hi k).integrable (by norm_num)) hl).trans ?_
    filter_upwards [hh] with ω hω
    rw [Pi.mul_apply,hω,he,mul_zero,Pi.zero_apply]
  have hb : Summable (fun k => (∫ ω, Y k ω ^ 2 ∂P) / rate p k ^ 2) := by
    refine (hs.mul_right (∫ x, g x ^ 2 ∂q)).congr fun k => ?_
    have hu' : MemLp (u k) 2 P := MemLp.of_bound
      ((hu k).mono ((past hiid).le k) le_rfl).aestronglyMeasurable 1
      ((hv k).mono fun ω hω => by rw [Real.norm_eq_abs,← hω]; exact hw k ω)
    have hh := (fresh_product hiid ((hu k).pow_const (2:ℕ)) hu'.integrable_sq
      (g := fun x => g x ^ 2) (hg.pow_const _) h₂.integrable_sq).2
    have hv' : (∫ ω, w k ω ^ 2 ∂P) = ∫ ω, u k ω ^ 2 ∂P :=
      integral_congr_ae ((hv k).mono fun _ he => congrArg (· ^ 2) he)
    simp only [Y,mul_pow]
    rw [hh,hv',div_mul_eq_mul_div]
  have hpos := zero_lt_one.trans hp
  filter_upwards [LogAverage.weighted hY hi (rate_mono hpos) (rate_pos p)
    (rate_top hpos) hb,ae_all_iff.mpr hv,ae_all_iff.mpr hz] with ω ht hu' hz'
  simpa only [Y,hz',Pi.zero_apply,sub_zero,hu'] using ht

omit [IsProbabilityMeasure q] [IsProbabilityMeasure P] in
theorem remainder (hiid : IsIIDSample q Xs P) (hg : Measurable g) (h₂ : MemLp g 2 q) :
    ∀ᵐ ω ∂P, ∀ a : ℕ → ℝ, (∀ᶠ n in atTop, |a n| ≤ 1 / (n : ℝ) ^ 3) →
      Summable (fun i => a i * g (Xs i ω)) := by
  filter_upwards [Reflection.increment_small hiid hg h₂] with ω hw a ha
  have ht := hw.abs
  rw [abs_zero] at ht
  apply (Real.summable_one_div_nat_pow.mpr (show 1 < 2 by decide)).of_norm_bounded_eventually_nat
  filter_upwards [ha,ht.eventually_le_const zero_lt_one,eventually_ge_atTop 1] with n hn hu hp
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hp
  have hn'' : 0 < (n:ℝ) := zero_lt_one.trans_le hn'
  rw [abs_div,abs_of_nonneg (sqrt_nonneg _),div_le_iff₀ (by positivity),one_mul] at hu
  have he : √n ≤ n := by
    apply le_of_sq_le_sq _ hn''.le
    rw [sq_sqrt hn''.le]
    nlinarith
  rw [Real.norm_eq_abs,abs_mul]
  refine (mul_le_mul hn (hu.trans he) (abs_nonneg _) (by positivity)).trans_eq ?_
  field_simp

/-- A predictable investment bounded by one and confined to a
logarithmic neighborhood of a tie up to negligible tails earns only
o(n^(1/4) (log n)^p) almost surely for every p > 1. -/
theorem localized (hiid : IsIIDSample q Xs P) (hg : Measurable g)
    (h₂ : MemLp g 2 q) (he : ∫ x, g x ∂q = 0) (hn : ¬ g =ᵐ[q] 0) (hp : 1 < p)
    (hm : ∀ k, AEStronglyMeasurable[past hiid k] (w k) P)
    (hw : ∀ k ω, |w k ω| ≤ 1) {C : ℝ} (hC : 0 ≤ C)
    (hl : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∉ strip g Xs C n → |w n ω| ≤ 1 / (n : ℝ) ^ 3) :
    ∀ᵐ ω ∂P, Tendsto (fun n =>
      (∑ i ∈ Finset.range n, w i ω * g (Xs i ω)) / rate p n) atTop (𝓝 0) := by
  let A := strip g Xs C
  have hA := strip_past hiid hg C
  let u (n) := (A n).indicator (w n)
  have hu (n) : AEStronglyMeasurable[past hiid n] (u n) P := by
    exact ((hm n).stronglyMeasurable_mk.indicator (hA n)).aestronglyMeasurable.congr
      ((hm n).ae_eq_mk.symm.indicator)
  have hb (n ω) : |u n ω| ≤ 1 := by
    unfold u indicator
    split <;> simp [hw]
  have hs : Summable (fun n => (∫ ω, u n ω ^ 2 ∂P) / rate p n ^ 2) := by
    refine Summable.of_nonneg_of_le (fun n =>
      div_nonneg (integral_nonneg fun ω => sq_nonneg _) (sq_nonneg _)) ?_
      (strip_sum hiid hg h₂ he hn hC hp)
    intro i
    have hi : MemLp (u i) 2 P := MemLp.of_bound ((hu i).mono ((past hiid).le _)) 1
      (.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hb i ω)
    have hA' : MeasurableSet (A i) := (past hiid).le _ _ (hA i)
    rw [← integral_indicator_one hA']
    refine div_le_div_of_nonneg_right (integral_mono hi.integrable_sq
      ((integrable_const _).indicator hA') (fun ω => ?_)) (sq_nonneg _)
    by_cases h : ω ∈ A i
    · rw [indicator_of_mem h,Pi.one_apply]
      simpa using sq_le_sq.mpr ((hb i ω).trans (le_abs_self _))
    simp [u,h]
  filter_upwards [transform hiid hg h₂ he hp hu hb hs,hl,remainder hiid hg h₂] with ω ht hx hr
  have hh := hr (fun n => w n ω - u n ω) (by
    filter_upwards [hx] with n h
    by_cases hh : ω ∈ A n
    · simp only [u,indicator_of_mem hh,sub_self,abs_zero]
      positivity
    simpa only [u,indicator_of_notMem hh,sub_zero] using h hh)
  have hz := ht.add (hh.hasSum.tendsto_sum_nat.div_atTop (rate_top (zero_lt_one.trans hp)))
  rw [add_zero] at hz
  refine hz.congr fun n => ?_
  rw [← add_div,← Finset.sum_add_distrib]
  exact congrArg (· / _) (Finset.sum_congr rfl fun _ _ => by ring)

theorem log_rate (p : ℝ) :
    Tendsto (fun n : ℕ => log n / rate p n) atTop (𝓝 0) := by
  have ht := rate_log p 1
  simp only [rpow_one] at ht
  refine squeeze_zero' ?_ ?_ ht
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact div_nonneg (log_nonneg (by exact_mod_cast hn)) (rate_pos _ _).le
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact div_le_div_of_nonneg_right (log_le_log (by positivity)
    (le_add_of_nonneg_right zero_le_two)) (rate_pos _ _).le

theorem to_root {a : ℕ → ℝ} (p : ℝ)
    (h : Tendsto (fun n => a n / rate p n) atTop (𝓝 0)) :
    Tendsto (fun n => a n / √n) atTop (𝓝 0) := by
  have ht := h.mul (rate_small p)
  rw [zero_mul] at ht
  exact ht.congr fun n => by rw [div_mul_div_cancel₀ (rate_pos p n).ne']

/-- A pointwise bound of logarithmic order after multiplying by n
gives negligible sums at every rate used here. -/
theorem harmonic_rate (p : ℝ) {a : ℕ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᶠ n : ℕ in atTop, n * |a n| ≤ C * log n) :
    Tendsto (fun n => (∑ k ∈ Finset.range n, a k) / rate p n) atTop (𝓝 0) := by
  have ht : Tendsto (fun n => (∑ k ∈ Finset.range n, a k) / clock n ^ 3) atTop (𝓝 0) := by
    refine negligible ((tendsto_pow_atTop (by decide : 3 ≠ 0)).comp clock_top) fun ε hε => ?_
    filter_upwards [h,eventually_ge_atTop 1,(clock_top.const_mul_atTop hε).eventually_ge_atTop
      (4*C)] with n hn hp hc
    have hl : (1:ℝ) ≤ n := by exact_mod_cast hp
    have he : log n ≤ clock n :=
      log_le_log (by linarith) (le_add_of_nonneg_right zero_le_two)
    have hx := clock_pos n
    have hy := clock_mono (Nat.le_succ n)
    have hh : |a n| * ((n:ℝ)+3) ≤ ε * clock n ^ 2 := by
      have hb : (n:ℝ)+3 ≤ 4*n := by linarith
      linarith only [mul_le_mul_of_nonneg_left hb (abs_nonneg (a n)),
        hn,mul_le_mul_of_nonneg_left he hC,mul_le_mul_of_nonneg_right hc hx.le]
    have hh' := (le_div_iff₀ (by positivity : (0:ℝ) < n+3)).mpr hh
    rw [div_eq_mul_inv] at hh'
    refine hh'.trans ((mul_le_mul_of_nonneg_left (tick n) (by positivity)).trans ?_)
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hε.le
    have hv : 0 ≤ clock (n+1) * (clock (n+1)+clock n) := by
      have := clock_pos (n+1)
      positivity
    linarith only [mul_nonneg (sub_nonneg.mpr hy) hv]
  have hu := rate_log p 3
  rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num] at hu
  simp only [rpow_natCast] at hu
  have hv := ht.mul hu
  rw [zero_mul] at hv
  refine hv.congr fun n => ?_
  rw [div_mul_div_cancel₀ (pow_ne_zero _ (clock_pos n).ne')]

end Occupation

end Rati.SLT.Phase.Sequential

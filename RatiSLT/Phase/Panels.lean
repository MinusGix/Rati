/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Phase.Synchrony
import Rati.Learning.TriangularAffinity
import Rati.Learning.SampleVariance

/-!
# Posterior panels with hidden training data

A draw of the sample selects a stochastic row. Draw all reports
independently from that one row, then average over the sample.
The resulting observations are exchangeable and need not be independent.

We prove a necessary affinity test for arbitrary random rows and a
sufficient test from conditional means and variances. For a posterior
gate of asymptotically known size these tests match, even with zeros in
the background law. The two possible thresholds distinguish reporting
a new symbol from changing the frequency of an existing one.
-/

noncomputable section
namespace Rati.SLT.Phase.Panel

open Filter Topology MeasureTheory Real Set Rati.Learning

variable {Ω Y : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [Fintype Y] {N : ℕ → ℕ}

/-- One conditional law of a report. No topology on the space of laws
or regular conditional probability construction is required. -/
structure Source (P : Measure Ω) (Y : Type*) [Fintype Y] where
  row : Ω → ProbDist Y ℝ
  measurable : ∀ y, AEMeasurable (fun ω => row ω y) P

namespace Source

variable (D E : Source P Y)

omit [IsProbabilityMeasure P] in
def replicate (N : ℕ) : Source P (Fin N → Y) where
  row ω := (D.row ω).iid N
  measurable w := Finset.aemeasurable_fun_prod Finset.univ fun i _ => D.measurable (w i)

theorem integrable (y : Y) : Integrable (fun ω => D.row ω y) P :=
  Integrable.of_bound (D.measurable y).aestronglyMeasurable 1 (ae_of_all _ fun ω => by
    rw [Real.norm_eq_abs,abs_of_nonneg ((D.row ω).nonneg y)]
    exact (D.row ω).le_one y)

/-- The sample is hidden. For a panel use `(D.replicate N).average`. -/
def average : ProbDist Y ℝ where
  prob y := ∫ ω, D.row ω y ∂P
  nonneg _ := integral_nonneg fun _ => (D.row _).nonneg _
  sum_eq_one := by
    rw [← integral_finsetSum _ fun i _ => D.integrable i]
    simp [(D.row _).sum_eq_one]

theorem average_expect (f : Y → ℝ) :
    D.average.expect f = ∫ ω, (D.row ω).expect f ∂P := by
  simp only [average,ProbDist.expect,integral_finsetSum _ (fun i _ =>
    (D.integrable i).mul_const (f i)),integral_mul_const]

theorem average_chance (A : Y → Prop) :
    D.average.chance A = ∫ ω, (D.row ω).chance A ∂P := D.average_expect _

theorem chance_integrable (A : Y → Prop) :
    Integrable (fun ω => (D.row ω).chance A) P :=
  integrable_finsetSum _ fun i _ => (D.integrable i).mul_const _

theorem overlap_integrable :
    Integrable (fun ω => 1 - tvDist (D.row ω) (E.row ω)) P := by
  simp_rw [← sum_min_eq_one_sub_tvDist]
  exact integrable_finsetSum _ fun i _ => (D.integrable i).inf (E.integrable i)

/-- Coupling lower bound. The two maps may depend on entirely
different coordinates of the same underlying probability space. -/
theorem overlap_lower :
    (∫ ω, 1 - tvDist (D.row ω) (E.row ω) ∂P) ≤ 1 - tvDist D.average E.average := by
  simp_rw [← sum_min_eq_one_sub_tvDist]
  have hm (i) : Integrable (fun ω => min (D.row ω i) (E.row ω i)) P :=
    (D.integrable i).inf (E.integrable i)
  rw [integral_finsetSum _ fun i _ => hm i]
  exact Finset.sum_le_sum fun i _ => le_min
    (integral_mono (hm i) (D.integrable i) fun _ => min_le_left _ _)
    (integral_mono (hm i) (E.integrable i) fun _ => min_le_right _ _)

end Source

section Bounded

variable {u : ℕ × Ω → ℝ}

/-- A bounded nonnegative failure probability vanishes on average
exactly when it vanishes in probability over the training sample. -/
theorem integral_zero_iff (hm : ∀ n, Integrable (fun ω => u (n, ω)) P)
    (h : ∀ x, u x ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun n => ∫ ω, u (n, ω) ∂P) atTop (𝓝 0) ↔
      Tendsto u (inProbability P) (𝓝 0) := by
  constructor
  · intro ht
    refine tendsto_order.mpr ⟨fun _ hx => Eventually.of_forall fun x =>
      hx.trans_le (h x).1,fun ε hε => eventually_inProbability.mpr fun δ hδ => ?_⟩
    filter_upwards [ht.eventually_lt_const (mul_pos hε hδ)] with n hn
    have hi := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω => (h (n, ω)).1) (hm n) ε
    simp only [not_lt]
    exact le_of_mul_le_mul_left (hi.trans hn.le) hε
  intro ht
  refine tendsto_order.mpr ⟨fun _ hx => Eventually.of_forall fun _ =>
    hx.trans_le (integral_nonneg fun _ => (h _).1),fun ε hε => ?_⟩
  filter_upwards [eventually_inProbability.mp (ht.eventually_lt_const (half_pos hε)) (ε/4)
    (by positivity)] with n hn
  let A := {ω | ¬ u (n, ω) < ε/2}
  let B := toMeasurable P A
  have hb : MeasurableSet B := measurableSet_toMeasurable ..
  have hl : P.real B ≤ ε/4 := by rw [measureReal_def,measure_toMeasurable]; exact hn
  have hu : (fun ω => u (n, ω)) ≤
      fun ω => ε/2 + B.indicator (fun _ => (1:ℝ)) ω := by
    intro ω
    dsimp only
    by_cases hw : ω ∈ B
    · rw [indicator_of_mem hw]
      exact (h _).2.trans (le_add_of_nonneg_left (half_pos hε).le)
    rw [indicator_of_notMem hw,add_zero]
    exact le_of_lt (by_contra fun he => hw (subset_toMeasurable P A he))
  have he := integral_mono (hm n) ((integrable_const _).add ((integrable_const _).indicator hb)) hu
  simp only [Pi.add_apply] at he
  rw [integral_add (integrable_const _) ((integrable_const _).indicator hb),
    integral_indicator_const _ hb] at he
  simp only [integral_const,probReal_univ,one_mul,smul_eq_mul,mul_one] at he
  linarith

theorem chance_mem (p : ProbDist Y ℝ) (A : Y → Prop) : p.chance A ∈ Icc (0:ℝ) 1 := by
  refine ⟨p.chance_nonneg _,?_⟩
  rw [← p.expect_const 1]
  exact p.expect_mono fun _ => by split <;> norm_num

end Bounded

section Testing

variable {Z : ℕ → Type*} [∀ n, Fintype (Z n)] (D E : ∀ n, Source P (Z n))

/-- A panel averages **after** the product. -/
def observations (D : ∀ n, Source P (Z n)) (N : ℕ → ℕ) (n : ℕ) :=
  ((D n).replicate (N n)).average

def Separates (D E : ∀ n, Source P (Z n)) (N : ℕ → ℕ) : Prop :=
  Tendsto (fun n => tvDist (observations D N n) (observations E N n)) atTop (𝓝 1)

/-- No test on the hidden sample experiment can succeed unless
the conditional laws separate in probability under every coupling. -/
theorem conditional_necessary (h : Separates D E N) :
    Tendsto (fun x => bhattacharyya ((D x.1).row x.2) ((E x.1).row x.2) ^ N x.1)
      (inProbability P) (𝓝 0) := by
  unfold Separates at h
  have ht := (tendsto_const_nhds (x := (1:ℝ))).sub h
  rw [sub_self] at ht
  let A n := (D n).replicate (N n)
  let B n := (E n).replicate (N n)
  let u (x : ℕ × Ω) := 1 - tvDist ((A x.1).row x.2) ((B x.1).row x.2)
  have hu (x) : u x ∈ Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr (tvDist_le_one _ _),sub_le_self _ (tvDist_nonneg _ _)⟩
  have hh := (integral_zero_iff (P := P) (u := u) (fun n =>
    (A n).overlap_integrable (B n)) hu).mp (squeeze_zero
      (fun _ => integral_nonneg fun _ => (hu _).1) (fun n => (A n).overlap_lower (B n)) ht)
  have he := hh.sqrt.mul_const (√2)
  rw [sqrt_zero,zero_mul] at he
  refine squeeze_zero (fun _ => pow_nonneg (bhattacharyya_nonneg _ _) _) (fun x => ?_) he
  rw [← bhattacharyya_iid]
  exact ProbDist.affinity_overlap _ _

/-- If one report is by itself inconclusive with high probability,
panel size times squared Hellinger distance must tend to infinity. -/
theorem information_necessary (h : Separates D E N) {η : ℝ} (hη : 0 < η)
    (he : ∀ᶠ x in inProbability P,
      η ≤ bhattacharyya ((D x.1).row x.2) ((E x.1).row x.2)) :
    Tendsto (fun x => N x.1 * ProbDist.hellingerSq ((D x.1).row x.2) ((E x.1).row x.2))
      (inProbability P) atTop := by
  have ht := conditional_necessary D E h
  refine tendsto_atTop.mpr fun b => ?_
  filter_upwards [he,ht.eventually_lt_const (exp_pos (-b / (2*η)))] with x hx hh
  have hp := hη.trans_le hx
  rw [← exp_log (pow_pos hp _),Real.log_pow,Real.exp_lt_exp,lt_div_iff₀ (by positivity)] at hh
  have hk := mul_le_mul_of_nonneg_left (ProbDist.affinity_log_gap hη hx)
    (Nat.cast_nonneg (α := ℝ) (N x.1))
  rw [ProbDist.hellingerSq]
  linarith only [hk,hh]

/-- A statistic determined without the hidden environment has a
predictable conditional mean and negligible sampling error. -/
structure Estimates (D : ∀ n, Source P (Z n)) (N : ℕ → ℕ)
    (g : ∀ n, Z n → ℝ) (a : ℝ) : Prop where
  center : Tendsto (fun x => ((D x.1).row x.2).expect (g x.1)) (inProbability P) (𝓝 a)
  error : Tendsto (fun x =>
    ((D x.1).row x.2).expect (fun i => g x.1 i ^ 2) / N x.1) (inProbability P) (𝓝 0)

variable {D E} {g : ∀ n, Z n → ℝ} {a b : ℝ}

theorem Estimates.consistent (h : Estimates D N g a)
    (hN : ∀ᶠ n in atTop, 0 < N n) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (observations D N n).chance fun w =>
      ε ≤ |ProbDist.sampleAverage (g n) w - a|) atTop (𝓝 0) := by
  let A (n) (w : Fin (N n) → Z n) := ε ≤ |ProbDist.sampleAverage (g n) w - a|
  let u (x : ℕ × Ω) := (((D x.1).row x.2).iid (N x.1)).chance (A x.1)
  simp_rw [observations, Source.average_chance]
  apply (integral_zero_iff (u := u) (P := P) (fun n =>
    ((D n).replicate (N n)).chance_integrable (A n)) (fun x => chance_mem _ _)).mpr
  have ht := (h.error.add ((h.center.sub_const a).pow 2)).div_const (ε^2)
  rw [sub_self, show (0:ℝ)^2 = 0 by norm_num, add_zero, zero_div] at ht
  refine squeeze_zero' (Eventually.of_forall fun _ => ProbDist.chance_nonneg _ _) ?_ ht
  filter_upwards [(horizon (P := P)).eventually hN] with x hx
  let p := (D x.1).row x.2
  exact (le_div_iff₀ (sq_pos_of_pos hε)).mpr
    (((p.iid (N x.1)).chance_sq (fun w => ProbDist.sampleAverage (g x.1) w - a) hε).trans
      (p.sample_mse _ hx a))

/-- This single test works for both samples, even if the conditional
laws are selected by an arbitrarily complicated latent variable. -/
theorem separates_of_estimates (h : Estimates D N g a) (h' : Estimates E N g b)
    (hN : ∀ᶠ n in atTop, 0 < N n) (hab : a ≠ b) : Separates D E N := by
  classical
  let ε := |a - b| / 2
  have he : 0 < ε := half_pos (abs_pos.mpr (sub_ne_zero.mpr hab))
  have ht := (h.consistent hN he).add (h'.consistent hN he)
  rw [add_zero] at ht
  have hu (x : ℝ) :
      (1 : ℝ) ≤ (if ε ≤ |x - a| then 1 else 0) + (if ε ≤ |x - b| then 1 else 0) := by
    have hp := abs_sub_le a x b
    rw [abs_sub_comm a x] at hp
    split_ifs <;> first | norm_num1; done | unfold ε at *; linarith
  have hs := squeeze_zero (fun n => sub_nonneg.mpr
      (tvDist_le_one (observations D N n) (observations E N n))) (fun n => ?_) ht
  · simpa [Separates] using (tendsto_const_nhds (x := (1 : ℝ))).sub hs
  rw [← one_mul (1 - tvDist _ _)]
  exact two_point_loss _ _ (fun _ => by split <;> norm_num) (fun _ => by split <;> norm_num)
    fun w => hu (ProbDist.sampleAverage (g n) w)

end Testing

/-- A random acceptance probability computed once from a training
sample, then used for every report. -/
structure Gate (P : Measure Ω) where
  prob : ℕ × Ω → ℝ
  mem : ∀ x, prob x ∈ Icc (0 : ℝ) 1
  measurable : ∀ n, AEMeasurable (fun ω => prob (n, ω)) P

/-- One panel resolves differences with information scale r. -/
def Amplifies (N : ℕ → ℕ) (r : ℕ → ℝ) : Prop :=
  Tendsto (fun n => N n * r n) atTop atTop

theorem Amplifies.pos {r : ℕ → ℝ} (h : Amplifies N r) : ∀ᶠ n in atTop, 0 < N n := by
  unfold Amplifies at h
  filter_upwards [h.eventually_gt_atTop 0] with n hn
  by_contra! hz
  simp [Nat.eq_zero_of_le_zero hz] at hn

/-- A difference on a letter impossible under the background. -/
def Novel (ν p q : ProbDist Y ℝ) := ∃ y, ν y = 0 ∧ p y ≠ q y

/-- Fast and slow resolution of a pair of signal laws. -/
def Resolved (N : ℕ → ℕ) (r : ℕ → ℝ) (ν p q : ProbDist Y ℝ) : Prop :=
  (Novel ν p q ∧ Amplifies N r) ∨ (p ≠ q ∧ Amplifies N (fun n => r n ^ 2))

/-! ## Width thresholds at a continuous evidence scale -/

/-- Predicted rarity at effective sample size t, including exponential
misspecification costs, powers of t and powers of log t. -/
def rarity (g : Profile) (t : ℕ → ℝ) (n : ℕ) := exp (-g.realScore (t n))

def multiple (g : Profile) (k : ℕ) : Profile :=
  ⟨k * g.linear, k * g.logCoeff, k * g.logLogCoeff⟩

/-- Panel width is specified up to arbitrary bounded log error. -/
structure Width (t : ℕ → ℝ) (N : ℕ → ℕ) (w : Profile) : Prop where
  grows : Tendsto t atTop atTop
  pos : ∀ᶠ n in atTop, 0 < N n
  bound : ∃ C : ℝ, ∀ᶠ n in atTop, |log (N n) - w.realScore (t n)| ≤ C

namespace Width

variable {t : ℕ → ℝ} {w : Profile}

/-- Every divergent target width can be realized by an integer
number of draws. -/
theorem rounded (ht : Tendsto t atTop atTop)
    (hw : (Profile.mk 0 0 0).Ahead w) :
    Width t (fun n => ⌈exp (w.realScore (t n))⌉₊) w := by
  refine ⟨ht,Eventually.of_forall fun n => Nat.ceil_pos.mpr (exp_pos _),log 2,?_⟩
  filter_upwards [(hw.realGap.comp ht).eventually_gt_atTop 0] with n hn
  simp only [Function.comp_apply,Profile.realScore,zero_mul,add_zero,sub_zero] at hn
  let x := w.realScore (t n)
  have hh : 1 ≤ exp x := one_le_exp_iff.mpr hn.le
  have hl := Nat.le_ceil (exp x)
  have hu : (⌈exp x⌉₊ : ℝ) ≤ 2 * exp x := by linarith [Nat.ceil_lt_add_one (exp_pos x).le]
  have h₁ := log_le_log (exp_pos _) hl
  have h₂ := log_le_log ((exp_pos _).trans_le hl) hu
  rw [log_exp] at h₁
  rw [log_mul two_ne_zero (exp_pos x).ne',log_exp] at h₂
  exact (abs_of_nonneg (sub_nonneg.mpr h₁)).le.trans (sub_le_iff_le_add.mpr h₂)

theorem amplifies_iff (h : Width t N w) (g : Profile) :
    Amplifies N (rarity g t) ↔ g.Ahead w := by
  obtain ⟨C,hc⟩ := h.bound
  have he : ∀ᶠ n in atTop, N n * rarity g t n =
      exp (log (N n) - g.realScore (t n)) := by
    filter_upwards [h.pos] with n hn
    rw [rarity,sub_eq_add_neg,exp_add,exp_log (by positivity)]
  unfold Amplifies
  rw [tendsto_congr' he]
  constructor
  · intro hh
    have ht := tendsto_log_atTop.comp hh
    simp only [Function.comp_def,log_exp] at ht
    rcases g.trichotomy w with ha|he|ha
    · exact ha
    · obtain ⟨n,hn,hm⟩ := (hc.and (ht.eventually_gt_atTop C)).exists
      rw [he] at hm
      exact (hm.not_ge (abs_le.mp hn).2).elim
    obtain ⟨n,hn,hm,hl⟩ := (hc.and ((ht.eventually_gt_atTop C).and
      ((ha.realGap.comp h.grows).eventually_gt_atTop 0))).exists
    simp only [Function.comp_apply] at hl
    linarith [(abs_le.mp hn).2]
  intro hg
  refine tendsto_exp_atTop.comp (tendsto_atTop_mono' _ ?_
    (tendsto_atTop_add_const_right _ (-C) (hg.realGap.comp h.grows)))
  filter_upwards [hc] with n hn
  simp only [Function.comp_apply]
  linarith [(abs_le.mp hn).1]

theorem resolves_iff (h : Width t N w) (g : Profile) (ν p q : ProbDist Y ℝ) :
    Resolved N (rarity g t) ν p q ↔
      (Novel ν p q ∧ g.Ahead w) ∨ (p ≠ q ∧ (multiple g 2).Ahead w) := by
  have he : (fun n => rarity g t n ^ 2) = rarity (multiple g 2) t := by
    ext n
    simp only [rarity,← Real.exp_nat_mul,Profile.realScore,multiple]
    ring_nf
  rw [Resolved,he,h.amplifies_iff,h.amplifies_iff]

end Width

namespace Gate

variable {G : Gate P} {s : ℕ → ℝ} {c : ℝ}

/-- Relative concentration in probability. It is not necessary to
control expectations of the relative error or any higher moments. -/
structure Tracks (G : Gate P) (s : ℕ → ℝ) (c : ℝ) : Prop where
  pos : 0 < c
  positive : ∀ᶠ n in atTop, 0 < s n
  rare : Tendsto s atTop (𝓝 0)
  limit : Tendsto (fun x => G.prob x / s x.1) (inProbability P) (𝓝 c)

theorem Tracks.zero (h : G.Tracks s c) : Tendsto G.prob (inProbability P) (𝓝 0) := by
  have ht := h.limit.mul (h.rare.comp horizon)
  rw [mul_zero] at ht
  refine ht.congr' ?_
  filter_upwards [(horizon (P := P)).eventually h.positive] with x hx
  exact div_mul_cancel₀ _ hx.ne'

/-- Conditional on the training sample, a fresh gate success
replaces one background draw by a signal draw. -/
def report (G : Gate P) (ν p : ProbDist Y ℝ) (n : ℕ) : Source P Y where
  row ω := ProbDist.mix (G.prob (n, ω)) (G.mem _).1 (G.mem _).2 ν p
  measurable y := ((aemeasurable_const.sub (G.measurable n)).mul_const (ν y)).add
    ((G.measurable n).mul_const (p y))

section Frequency

variable [DecidableEq Y]

def frequency (s : ℕ → ℝ) (ν : ProbDist Y ℝ) (y : Y) (n : ℕ) (z : Y) :=
  ((if z = y then 1 else 0) - ν y) * (s n)⁻¹

private theorem mean (ν p : ProbDist Y ℝ) (y : Y) (s : ℕ → ℝ) (n : ℕ) :
    p.expect (frequency s ν y n) = (p y - ν y) * (s n)⁻¹ := by
  unfold frequency
  rw [ProbDist.expect_mul_const,ProbDist.expect_sub,ProbDist.expect_const]
  simp [ProbDist.expect]

private theorem second (ν p : ProbDist Y ℝ) (y : Y) (s : ℕ → ℝ) (n : ℕ) :
    p.expect (fun z => frequency s ν y n z ^ 2) ≤ ((s n) ^ 2)⁻¹ := by
  rw [← p.expect_const (((s n) ^ 2)⁻¹)]
  refine p.expect_mono fun z => ?_
  rw [frequency,mul_pow,inv_pow]
  apply mul_le_of_le_one_left (by positivity)
  rw [sq_le_one_iff_abs_le_one,abs_le]
  split <;> constructor <;> linarith [(ν.nonneg y),(ν.le_one y)]

private theorem second_zero (ν p : ProbDist Y ℝ) (y : Y) (hy : ν y = 0)
    (s : ℕ → ℝ) (n : ℕ) :
    p.expect (fun z => frequency s ν y n z ^ 2) = p y / (s n)^2 := by
  simp [ProbDist.expect,frequency,hy,ite_pow,mul_ite,div_eq_mul_inv]

theorem Tracks.estimate (h : G.Tracks s c) (ν p : ProbDist Y ℝ) (y : Y)
    (hN : (ν y = 0 ∧ Amplifies N s) ∨ Amplifies N (fun n => s n ^ 2)) :
    Estimates (G.report ν p) N (frequency s ν y) (c * (p y - ν y)) := by
  constructor
  · refine (h.limit.mul_const (p y - ν y)).congr fun x => ?_
    rw [mean]
    simp only [report, ProbDist.mix_apply,div_eq_mul_inv]
    ring
  rcases hN with ⟨hy,hN⟩|hN
  · have ht := (h.limit.mul_const (p y)).div_atTop (hN.comp horizon)
    refine ht.congr fun x => ?_
    rw [second_zero _ _ _ hy]
    simp only [Function.comp_def,report,ProbDist.mix_apply,hy,mul_zero,zero_add,
      div_eq_mul_inv,mul_inv]
    ring
  have ht := tendsto_inv_atTop_zero.comp (hN.comp (horizon (P := P)))
  refine squeeze_zero ?_ ?_ ht
  · intro x
    apply div_nonneg _ (Nat.cast_nonneg _)
    rw [ProbDist.expect]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (ProbDist.nonneg _ _) (sq_nonneg _)
  intro x
  apply (div_le_div_of_nonneg_right (second ν _ y s x.1) (Nat.cast_nonneg (N x.1))).trans
  simp [Function.comp_def,div_eq_mul_inv,mul_comm]

end Frequency

variable (ν p q : ProbDist Y ℝ)

omit [IsProbabilityMeasure P] in
private theorem common (G : Gate P) (x : ℕ × Ω) (hx : G.prob x < 1) :
    1 - G.prob x ≤ bhattacharyya ((G.report ν p x.1).row x.2)
      ((G.report ν q x.1).row x.2) := by
  refine ProbDist.affinity_lower (r := ν) (fun i => ?_) (fun i => ?_) (sub_pos.mpr hx)
  · exact le_add_of_nonneg_right (mul_nonneg (G.mem x).1 (p.nonneg i))
  · exact le_add_of_nonneg_right (mul_nonneg (G.mem x).1 (q.nonneg i))

omit [IsProbabilityMeasure P] in
/-- Quadratic bound when the two signal laws agree on the entire
zero set of ν. This includes nonzero mass shared there. -/
theorem quadratic (G : Gate P) (hn : ¬ Novel ν p q) (x : ℕ × Ω) (hx : G.prob x ≤ 1 / 2) :
    ProbDist.hellingerSq ((G.report ν p x.1).row x.2) ((G.report ν q x.1).row x.2) ≤
      G.prob x ^ 2 * ProbDist.referenceDistance ν p q := by
  apply le_trans (ProbDist.hellinger_le_triangular _ _)
  rw [ProbDist.triangular,ProbDist.referenceDistance,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [report,ProbDist.mix_apply]
  rcases (ν.nonneg i).eq_or_lt with he|hi
  · have ht : p i = q i := by_contra fun h => hn ⟨i,he.symm,h⟩
    simp [ht,Rati.Math.Triangular.term_self]
  have hb : ν i ≤ (1 - G.prob x) * ν i + G.prob x * p i +
      ((1 - G.prob x) * ν i + G.prob x * q i) := by
    nlinarith only [mul_le_mul_of_nonneg_right hx hi.le,
      mul_nonneg (G.mem x).1 (p.nonneg i),mul_nonneg (G.mem x).1 (q.nonneg i)]
  rw [Rati.Math.Triangular.term,← mul_div_assoc,← mul_pow,show
    (1 - G.prob x) * ν i + G.prob x * p i - ((1 - G.prob x) * ν i + G.prob x * q i) =
      G.prob x * (p i - q i) by ring]
  exact div_le_div_of_nonneg_left (sq_nonneg _) hi hb

theorem Tracks.necessary (h : G.Tracks s c)
    (ht : Separates (G.report ν p) (G.report ν q) N) {k : ℕ} {K : ℝ}
    (hk : ∀ᶠ x in inProbability P,
      ProbDist.hellingerSq ((G.report ν p x.1).row x.2) ((G.report ν q x.1).row x.2) ≤
        G.prob x ^ k * K) :
    Amplifies N (fun n => s n ^ k) := by
  have hi := information_necessary _ _ ht (show (0:ℝ) < 1/2 by norm_num) (by
    filter_upwards [h.zero.eventually_lt_const (by norm_num : (0:ℝ) < 1/2)] with x hx
    exact le_trans (by linarith) (common ν p q G x (by linarith)))
  obtain ⟨B,hB⟩ := ((h.limit.pow k).mul_const K).isBoundedUnder_le.eventually_le
  let C := max B 1
  have hc : 0 < C := one_pos.trans_le (le_max_right _ _)
  refine tendsto_atTop.mpr fun b => ?_
  have he : ∀ᶠ x in inProbability P, b ≤ N x.1 * s x.1 ^ k := by
    filter_upwards [hi.eventually_ge_atTop (b*C),hk,hB,(horizon (P := P)).eventually h.positive]
      with x hu hl hm hp
    refine le_of_mul_le_mul_right (hu.trans ?_) hc
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (hl.trans ?_) (Nat.cast_nonneg _)
    apply le_trans _ (mul_le_mul_of_nonneg_left (hm.trans (le_max_left B 1)) (pow_nonneg hp.le _))
    rw [← mul_assoc,div_pow,mul_div_cancel₀ _ (pow_ne_zero _ hp.ne')]
  filter_upwards [eventually_inProbability.mp he (1/2) (by norm_num)] with n hn
  by_contra! hx
  simp [hx.not_ge] at hn
  norm_num at hn

/-- Exact resolution test for all panel widths, including the two
critical windows. If the signal laws agree at every background zero,
the larger quadratic sample requirement cannot be avoided. -/
theorem Tracks.separates_iff (h : G.Tracks s c) (N : ℕ → ℕ) :
    Separates (G.report ν p) (G.report ν q) N ↔ Resolved N s ν p q := by
  classical
  constructor
  · intro ht
    have hpq : p ≠ q := by
      rintro rfl
      simp [Separates,tvDist_self,tendsto_const_nhds_iff] at ht
    by_cases hn : Novel ν p q
    · refine .inl ⟨hn,?_⟩
      have hh := h.necessary ν p q ht (k := 1) (K := 2) (by
        filter_upwards [h.zero.eventually_lt_const one_pos] with x hx
        rw [ProbDist.hellingerSq,pow_one]
        linarith [common ν p q G x hx])
      simpa only [pow_one] using hh
    refine .inr ⟨hpq,h.necessary ν p q ht (K := ProbDist.referenceDistance ν p q) ?_⟩
    exact (h.zero.eventually_le_const (by norm_num : (0:ℝ) < 1/2)).mono
      fun x hx => quadratic ν p q G hn x hx
  have aux (y : Y) (hy : p y ≠ q y)
      (ha : (ν y = 0 ∧ Amplifies N s) ∨ Amplifies N (fun n => s n ^ 2)) :
      Separates (G.report ν p) (G.report ν q) N := by
    have hN : ∀ᶠ n in atTop, 0 < N n := ha.elim (fun e => e.2.pos) Amplifies.pos
    exact separates_of_estimates (h.estimate ν p y ha) (h.estimate ν q y ha) hN
      (fun he => hy (by linarith only [mul_left_cancel₀ h.pos.ne' he]))
  rintro (⟨⟨y,hy,hp⟩,ha⟩|⟨hp,ha⟩)
  · exact aux _ hp (.inl ⟨hy,ha⟩)
  have hh : ∃ y, p y ≠ q y := by
    by_contra! he
    exact hp (ProbDist.ext (funext he))
  obtain ⟨y,hy⟩ := hh
  exact aux y hy (.inr ha)

end Gate

namespace Readers

open Rati.Condensation Rati.Condensation.CommonRecovery

variable {R Θ A : Type} {Z : R → Type} [∀ k, Fintype (Z k)] (S : Finset R)
  (G : R → Gate P) (N : R → ℕ → ℕ) (ν : ∀ k, ProbDist (Z k) ℝ)
  (K : ∀ k, Channel Θ (Z k) ℝ) (s : R → ℕ → ℝ)

/-- The unknown state selects the signal law. Each reader can have
its own posterior gate, background noise and panel schedule. -/
def experiment (k : R) (n : ℕ) : Channel Θ (Fin (N k n) → Z k) ℝ :=
  ⟨fun x => observations ((G k).report (ν k) (K k x)) (N k) n⟩

/-- Edges for state pairs that fail both tests. -/
def linked (k : R) (x y : Θ) : Prop :=
  ¬ Resolved (N k) (s k) (ν k) (K k x) (K k y)

theorem common (h : ∀ k ∈ S, ∃ c, (G k).Tracks (s k) c) :
    learnablePart S (experiment G N ν K) = components S (linked N ν K s) := by
  refine CommonRecovery.congr S fun k hk x y => ?_
  obtain ⟨c,hc⟩ := h k hk
  exact not_congr (hc.separates_iff (ν k) (K k x) (K k y) (N k))

/-- The complete transition in common worst-state decoding. The
separating symbol can vary across readers and pairs of states. -/
theorem learns_iff [Fintype Θ] [Nonempty Θ] [Fintype A] [Nonempty A] [DecidableEq A]
    (h : ∀ k ∈ S, ∃ c, (G k).Tracks (s k) c) (f : Θ → A) :
    Learns S (experiment G N ν K) f ↔
      ∀ k ∈ S, ∀ x y, f x ≠ f y → Resolved (N k) (s k) (ν k) (K k x) (K k y) := by
  rw [CommonRecovery.learns_iff, common S G N ν K s h,factors]
  exact forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun _ => ⟨fun e hxy => by_contra fun hn => hxy (e hn),
      fun e hn => by_contra fun hxy => hn (e hxy)⟩

/-- Even a single undersampled reader forces every shared label
to be constant. The other readers cannot repair that obstruction. -/
theorem insufficient [Fintype Θ] [Nonempty Θ] [Fintype A] [Nonempty A] [DecidableEq A]
    (h : ∀ k ∈ S, ∃ c, (G k).Tracks (s k) c) {k : R} (hk : k ∈ S)
    (hf : ¬ Amplifies (N k) (s k)) (f : Θ → A) :
    Learns S (experiment G N ν K) f ↔ ∀ x y, f x = f y := by
  rw [learns_iff _ _ _ _ _ _ h]
  refine ⟨fun he x y => by_contra fun hxy => ?_,fun he _ _ x y hxy => (hxy (he x y)).elim⟩
  obtain ⟨c,hc⟩ := h k hk
  rcases he k hk x y hxy with h₁|h₂
  · exact hf h₁.2
  apply hf
  refine tendsto_atTop_mono' _ ?_ h₂.2
  filter_upwards [hc.positive,hc.rare.eventually_le_const one_pos] with n hn hn'
  exact mul_le_mul_of_nonneg_left (pow_le_of_le_one hn.le hn' (by decide : 2 ≠ 0))
    (Nat.cast_nonneg _)

/-- In the intermediate regime, every reader recovers exactly the
signal probabilities at the structural zeros of its background. -/
theorem intermediate (h : ∀ k ∈ S, ∃ c, (G k).Tracks (s k) c)
    (hf : ∀ k ∈ S, Amplifies (N k) (s k))
    (hs : ∀ k ∈ S, ¬ Amplifies (N k) (fun n => s k n ^ 2)) :
    learnablePart S (experiment G N ν K) =
      part (fun k x (y : {z // ν k z = 0}) => K k x y) S := by
  rw [common S G N ν K s h]
  apply of_views
  intro k hk x y
  simp only [linked,Resolved,hf k hk,hs k hk,and_true,and_false,or_false,Novel]
  push Not
  exact ⟨fun e => funext fun i => e i i.property,
    fun e z hz => congrFun e ⟨z,hz⟩⟩

theorem full (h : ∀ k ∈ S, ∃ c, (G k).Tracks (s k) c)
    (hs : ∀ k ∈ S, Amplifies (N k) (fun n => s k n ^ 2)) :
    learnablePart S (experiment G N ν K) = part (fun k x => K k x) S := by
  rw [common S G N ν K s h]
  apply of_views
  intro k hk x y
  refine ⟨fun he => by_contra fun hx => he (.inr ⟨hx,hs k hk⟩),?_⟩
  rintro he (⟨⟨z,_,hz⟩,_⟩|⟨h',_⟩)
  · exact hz (by rw [he])
  · exact h' he

end Readers
end Rati.SLT.Phase.Panel

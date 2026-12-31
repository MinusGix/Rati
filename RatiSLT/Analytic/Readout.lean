/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.SampleSimulation
import RatiSLT.Phase.Hidden
import RatiSLT.Phase.Selection
import SLT.FreeEnergy.StochasticAsymptotics

/-!
# Reading the first stochastic change in a posterior

A finite sensor with a fixed support has a stochastic response on a
scale chosen by the training sample. Its tangent gives the limiting
squared Hellinger distance after division by the squared scale. A reader
with no access to training data can separate the fluctuations from
the baseline exactly when panel size times squared scale diverges in
probability, provided that the tangent almost surely moves the sensor.
The sign of every changed probability may be random.
-/

noncomputable section
namespace Rati.SLT.Phase

open Filter Topology MeasureTheory Set Real Rati.Learning

variable {Ω Ω' Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} [IsProbabilityMeasure Q]

theorem Tight.of_law {U : ℕ × Ω → ℝ} {Z : Ω' → ℝ}
    (h : TendstoInDistribution (fun n ω => U (n, ω)) atTop Z (fun _ => P) Q) :
    Tight P U := by
  intro ε hε
  obtain ⟨a, n, ha⟩ := h.eventually_measure_norm_gt_le hε
  simp only [norm_eq_abs] at ha
  exact ⟨a, (eventually_ge_atTop n).mono fun _ hn =>
    ENNReal.toReal_le_of_le_ofReal hε.le (ha _ hn)⟩

namespace Panel

section Scaling

variable {u v : ℕ × Ω → ℝ} {Z : Ω' → ℝ}

theorem positive_law (h : TendstoInDistribution (fun n ω => u (n, ω)) atTop Z (fun _ => P) Q)
    (hz : ∀ᵐ z ∂Q, 0 < Z z) :
    (∀ᶠ x in inProbability P, 0 < u x) ∧ Tight P (fun x => log (u x)) := by
  have hu : Q.map Z (Ioi 0) = 1 := by
    rw [Measure.map_apply_of_aemeasurable h.aemeasurable_limit measurableSet_Ioi]
    exact (measure_congr (hz.mono fun _ hx => iff_of_true hx (mem_univ _))).trans measure_univ
  have h₀ : Q.map Z {0} = 0 := by
    rw [Measure.map_apply_of_aemeasurable h.aemeasurable_limit (measurableSet_singleton _)]
    exact measure_mono_null (fun z h => (show Z z = 0 from h).not_gt) (ae_iff.mp hz)
  have hμ : IsProbabilityMeasure (Q.map Z) :=
    (Measure.isProbabilityMeasure_map_iff h.aemeasurable_limit).mpr inferInstance
  have ht : TendstoInDistribution (fun n ω => u (n, ω)) atTop id (fun _ => P) (Q.map Z) :=
    ⟨h.forall_aemeasurable, aemeasurable_id, by simpa only [Measure.map_id] using h.tendsto⟩
  have he := probability_win h₀ ht
  rw [measureReal_def, hu, ENNReal.toReal_one] at he
  constructor
  · refine eventually_inProbability.mpr fun ε hε => ?_
    filter_upwards [he.eventually_const_lt (show 1 - ε < 1 by linarith)] with n hn
    have hm : NullMeasurableSet {ω | 0 < u (n, ω)} P :=
      (h.forall_aemeasurable n).nullMeasurable (measurableSet_Ioi (a := (0:ℝ)))
    change P.real {ω | 0 < u (n, ω)}ᶜ ≤ ε
    rw [measureReal_compl₀ hm, probReal_univ]
    linarith
  refine Tight.of_law (Z := log ∘ Z) (Q := Q)
    (moving_map (C := univ) (g := fun _ => log) (G := log) h
      (fun _ => .of_forall fun _ => trivial) (fun _ => measurable_log)
      (measurable_log.comp_aemeasurable h.aemeasurable_limit) ?_)
  filter_upwards [hz] with z hz'
  rw [nhdsWithin_univ]
  exact (continuousAt_log hz'.ne').tendsto.comp tendsto_snd

theorem log_atTop_iff {α : Type*} {l : Filter α} {f : α → ℝ}
    (hf : ∀ᶠ x in l, 0 < f x) :
    Tendsto (fun x => log (f x)) l atTop ↔ Tendsto f l atTop :=
  ⟨fun h => (tendsto_exp_atTop.comp h).congr' (hf.mono fun _ hx => exp_log hx),
    fun h => tendsto_log_atTop.comp h⟩

/-- A weak limit avoids zero. Its scale can be arbitrarily dependent
on its amplitude. -/
theorem amplifies_iff_law
    (h : TendstoInDistribution (fun n ω => u (n, ω)) atTop Z (fun _ => P) Q)
    (hz : ∀ᵐ z ∂Q, 0 < Z z) (hv : ∀ᶠ x in inProbability P, 0 ≤ v x) :
    Tendsto (fun x => v x * u x) (inProbability P) atTop ↔
      Tendsto v (inProbability P) atTop := by
  obtain ⟨hp, ht⟩ := positive_law h hz
  have he (h₁ : ∀ᶠ x in inProbability P, 0 < v x) :
      Tendsto (fun x => v x * u x) (inProbability P) atTop ↔
        Tendsto v (inProbability P) atTop := by
    rw [← log_atTop_iff (h₁.and hp |>.mono fun _ he => mul_pos he.1 he.2),
      ← log_atTop_iff h₁, ← ht.perturb (fun x => log (v x))]
    exact tendsto_congr' ((h₁.and hp).mono fun _ hh => log_mul hh.1.ne' hh.2.ne')
  refine ⟨fun h => (he ?_).mp h, fun h => (he (h.eventually_gt_atTop 0)).mpr h⟩
  filter_upwards [hv, h.eventually_gt_atTop 0] with x hx hx'
  exact hx.lt_of_ne fun h₀ => by simp [← h₀] at hx'

end Scaling

variable [Fintype Y] {N : ℕ → ℕ}

def distance (D : ℕ → Source P Y) (p : ProbDist Y ℝ) (x : ℕ × Ω) :=
  ProbDist.hellingerSq ((D x.1).row x.2) p

def change (D : ℕ → Source P Y) (p : ProbDist Y ℝ) (s : ℕ × Ω → ℝ)
    (x : ℕ × Ω) (y : Y) :=
  (((D x.1).row x.2) y - p y) / s x

/-- Information in a probability tangent, in the convention
$H^2=2-2\sum\sqrt{p q}$. -/
def information (p : ProbDist Y ℝ) (v : Y → ℝ) :=
  ∑ y, (v y / (2 * √(p y))) ^ 2

theorem information_continuous (p : ProbDist Y ℝ) : Continuous (information p) := by
  unfold information
  fun_prop

theorem information_pos {p : ProbDist Y ℝ} {v : Y → ℝ} {y : Y}
    (hy : 0 < p y) (hv : v y ≠ 0) : 0 < information p v := by
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _)
    ⟨y, Finset.mem_univ _, sq_pos_of_ne_zero (div_ne_zero hv (by positivity))⟩

/-- The conditional probability vector has a weak first nonzero
response at scale s. A symbol absent from p stays absent. -/
structure Response (D : ℕ → Source P Y) (p : ProbDist Y ℝ)
    (s : ℕ × Ω → ℝ) (Q : Measure Ω') [IsProbabilityMeasure Q] (Z : Ω' → Y → ℝ) : Prop where
  positive : ∀ᶠ x in inProbability P, 0 < s x
  small : Tendsto s (inProbability P) (𝓝 0)
  measurable : ∀ n, AEMeasurable (fun ω => s (n, ω)) P
  support : ∀ y, p y = 0 → ∀ᶠ x in inProbability P, (D x.1).row x.2 y = 0
  law : TendstoInDistribution (fun n ω => change D p s (n, ω)) atTop Z (fun _ => P) Q

namespace Response

variable {D : ℕ → Source P Y} {p : ProbDist Y ℝ} {s : ℕ × Ω → ℝ}
  {Z : Ω' → Y → ℝ} (h : Response D p s Q Z)

include h

theorem tight (y : Y) : Tight P (fun x => change D p s x y) :=
  Tight.of_law (Q := Q) (Z := fun z => Z z y)
    (h.law.continuous_comp (g := fun z : Y → ℝ => z y) (continuous_apply y))

theorem baseline (y : Y) :
    Tendsto (fun x => (D x.1).row x.2 y) (inProbability P) (𝓝 (p y)) := by
  have ht := ((h.tight y).mul_vanishing h.small).add_const (p y)
  rw [zero_add] at ht
  refine ht.congr' ?_
  filter_upwards [h.positive] with x hx
  rw [change, div_mul_cancel₀ _ hx.ne', sub_add_cancel]

theorem distance_zero : Tendsto (distance D p) (inProbability P) (𝓝 0) := by
  have ht := tendsto_finsetSum Finset.univ fun y _ =>
    (((h.baseline y).sqrt.sub_const (√(p y))).pow 2)
  unfold distance
  simpa only [ProbDist.hellingerSq_eq, sub_self, zero_pow (by decide : 2 ≠ 0),
    Finset.sum_const_zero] using ht

private theorem cell (y : Y) :
    Tendsto (fun x => (√((D x.1).row x.2 y) - √(p y))^2 / s x ^ 2 -
      (change D p s x y / (2 * √(p y)))^2) (inProbability P) (𝓝 0) := by
  rcases (p.nonneg y).eq_or_lt with hz|hp
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [h.support y hz.symm] with x hx
    simp [hx, ← hz]
  have ht := (((h.baseline y).sqrt.add_const (√(p y))).inv₀ (by positivity)).pow 2
  rw [← two_mul] at ht
  have hv := ht.sub_const ((2 * √(p y))⁻¹ ^ 2)
  rw [sub_self] at hv
  refine (((h.tight y).mul (h.tight y)).mul_vanishing hv).congr fun x => ?_
  let u := (D x.1).row x.2 y
  have hn : 0 ≤ u := ((D x.1).row x.2).nonneg y
  have he : u - p y = (√u + √(p y)) * (√u - √(p y)) := by
    rw [← sq_sub_sq, sq_sqrt hn, sq_sqrt hp.le]
  change ((u - p y) / s x) * ((u - p y) / s x) *
    (((√u + √(p y))⁻¹)^2 - ((2 * √(p y))⁻¹)^2) =
    (√u - √(p y))^2 / s x ^ 2 - ((u - p y) / s x / (2 * √(p y)))^2
  rw [mul_sub, ← sq, ← mul_pow, ← mul_pow, div_eq_mul_inv _ (2 * √(p y)),
    he, mul_div_assoc, mul_right_comm (√u + _), mul_inv_cancel₀ (by positivity),
    one_mul, div_pow]

theorem information_law :
    TendstoInDistribution (fun n ω => distance D p (n, ω) / s (n, ω)^2)
      atTop (information p ∘ Z) (fun _ => P) Q := by
  have ht := tendsto_finsetSum Finset.univ fun y _ => h.cell y
  simp only [Finset.sum_sub_distrib, Finset.sum_const_zero, ← Finset.sum_div] at ht
  have hi : TendstoInDistribution (fun n ω => information p (change D p s (n, ω))) atTop
      (information p ∘ Z) (fun _ => P) Q :=
    h.law.continuous_comp (g := information p) (information_continuous p)
  let u (x : ℕ × Ω) := distance D p x / s x ^ 2
  have hv : Tendsto (fun x => u x - information p (change D p s x)) (inProbability P) (𝓝 0) := by
    simp only [u, distance, ProbDist.hellingerSq_eq, information]
    exact ht
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ hi
    ((tendsto_inProbability_iff (f := fun x => u x - information p (change D p s x))).mp hv) ?_
  intro n
  have hm : AEMeasurable (fun ω => distance D p (n, ω)) P := by
    simp only [distance, ProbDist.hellingerSq_eq]
    exact Finset.aemeasurable_fun_sum Finset.univ fun y _ =>
      (((D n).measurable y).sqrt.sub_const (√(p y))).pow_const (2 : ℕ)
  exact hm.div ((h.measurable n).pow_const (2 : ℕ))

/-- Conditional separation requires neither deterministic growth of
the panel nor independence of its scale from the limiting response. -/
theorem separates_iff (hp : ∀ᵐ z ∂Q, 0 < information p (Z z)) :
    Separates D (fixed P (fun _ => p)) N ↔
      Tendsto (fun x => N x.1 * s x ^ 2) (inProbability P) atTop := by
  have he : Tendsto (fun x => N x.1 * distance D p x) (inProbability P) atTop ↔
      Tendsto (fun x => N x.1 * s x ^ 2) (inProbability P) atTop := by
    have hh := amplifies_iff_law (u := fun x => distance D p x / s x^2)
      (v := fun x => N x.1 * s x ^ 2) h.information_law hp
      (.of_forall fun x => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
    refine Iff.trans (tendsto_congr' ?_) hh
    filter_upwards [h.positive] with x hx
    rw [mul_assoc, mul_div_cancel₀ _ (by positivity)]
  refine ⟨fun hs => he.mp ?_, fun ht => fixed_of_gap (D := D) (N := N) (fun _ => p) (he.mpr ht)⟩
  refine information_necessary D (fixed P (fun _ => p)) hs (by norm_num : (0 : ℝ) < 1 / 2) ?_
  filter_upwards [h.distance_zero.eventually_lt_const one_pos] with x hx
  change 1 / 2 ≤ bhattacharyya ((D x.1).row x.2) p
  unfold distance ProbDist.hellingerSq at hx
  linarith

end Response

/-- Vanishing information gives indistinguishability in **total
variation**, which is stronger than failure of perfect decoding. -/
theorem invisible {D E : ℕ → Source P Y}
    (h : Tendsto (fun x => N x.1 * ProbDist.hellingerSq ((D x.1).row x.2) ((E x.1).row x.2))
      (inProbability P) (𝓝 0)) :
    Tendsto (fun n => tvDist (observations D N n) (observations E N n)) atTop (𝓝 0) := by
  let A (n) := (D n).replicate (N n)
  let B (n) := (E n).replicate (N n)
  let v (x : ℕ × Ω) := tvDist ((A x.1).row x.2) ((B x.1).row x.2)
  have ht : Tendsto v (inProbability P) (𝓝 0) := by
    have hs := h.sqrt
    rw [sqrt_zero] at hs
    refine squeeze_zero (fun _ => tvDist_nonneg _ _) (fun x => ?_) hs
    refine le_sqrt_of_sq_le ?_
    let p := (D x.1).row x.2
    let q := (E x.1).row x.2
    have hu := ((ProbDist.tv_sq_triangular (p.iid (N x.1)) (q.iid (N x.1))).trans
      (p.triangular_iid q (N x.1))).trans (mul_le_mul_of_nonneg_left
      (ProbDist.triangular_le_hellinger p q) (Nat.cast_nonneg _))
    change tvDist (p.iid _) (q.iid _) ^ 2 ≤ _ * p.hellingerSq q
    linarith only [hu]
  have hi (n) := (A n).overlap_integrable (B n)
  have hm (n) : Integrable (fun ω => v (n, ω)) P := by
    simpa only [Pi.sub_def, sub_sub_cancel] using (integrable_const (μ := P) (1:ℝ)).sub (hi n)
  have hv := (integral_zero_iff hm (fun _ => ⟨tvDist_nonneg _ _, tvDist_le_one _ _⟩)).mpr ht
  refine squeeze_zero (fun _ => tvDist_nonneg _ _) (fun n => ?_) hv
  have hh := (A n).overlap_lower (B n)
  rw [integral_sub (integrable_const _) (hm n), integral_const, probReal_univ, one_smul] at hh
  exact (sub_le_sub_iff_left _).mp hh

namespace Response

variable {D : ℕ → Source P Y} {p : ProbDist Y ℝ} {s : ℕ × Ω → ℝ}
  {Z : Ω' → Y → ℝ} (h : Response D p s Q Z)

include h

theorem subcritical (hv : Tendsto (fun x => N x.1 * s x ^ 2) (inProbability P) (𝓝 0)) :
    Tendsto (fun n => tvDist (observations D N n)
      (observations (fixed P (fun _ => p)) N n)) atTop (𝓝 0) := by
  have ht := Tight.of_law (U := fun x => distance D p x / s x ^ 2) h.information_law
  refine invisible ((ht.mul_vanishing hv).congr' ?_)
  filter_upwards [h.positive] with x hx
  change distance D p x / _ * _ = _ * distance D p x
  field_simp

end Response

/-! ## Can a symmetric response be completely invisible?

Products of centered statistics on disjoint halves of the panel
estimate a square. Sign cancellations in the average single report
therefore cannot give vanishing total variation at the critical size.
-/

namespace Split

variable {n m : ℕ} {R : ℝ}

private theorem bounded {p : ProbDist Y ℝ} {f : Y → ℝ} (hf : ∀ y, |f y| ≤ R) :
    |p.expect f| ≤ R := by
  rw [abs_le]
  exact ⟨(p.expect_const _).symm.trans_le (p.expect_mono fun y => (abs_le.mp (hf y)).1),
    (p.expect_mono fun y => (abs_le.mp (hf y)).2).trans_eq (p.expect_const _)⟩

theorem square (p : ProbDist Y ℝ) (f : (Fin m → Y) → ℝ) (hf : ∀ w, |f w| ≤ R)
    (hn : m + m ≤ n) :
    ∃ g : (Fin n → Y) → ℝ, (∀ w, |g w| ≤ (R + R)^2) ∧
      ∀ q : ProbDist Y ℝ, (q.iid n).expect g =
        ((q.iid m).expect f - (p.iid m).expect f)^2 := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hn
  let u (w : Fin m → Y) := f w - (p.iid m).expect f
  have hu (w) : |u w| ≤ R + R := (abs_sub _ _).trans
    (add_le_add (hf _) (bounded hf))
  refine ⟨ProbDist.joinScores (ProbDist.joinScores u u) (fun _ : Fin l → Y => 1), ?_, ?_⟩
  · intro w
    simp only [ProbDist.joinScores, mul_one, abs_mul, sq]
    let x := ((Fin.appendEquiv (m + m) l).symm w).1
    have hr := (abs_nonneg _).trans (hu ((Fin.appendEquiv m m).symm x).1)
    exact mul_le_mul (hu _) (hu _) (abs_nonneg _) hr
  intro q
  rw [ProbDist.expect_joinScores, ProbDist.expect_joinScores, ProbDist.expect_const, mul_one,
    sq, show (q.iid m).expect u = _ from (q.iid m).expect_sub f
      (fun _ => (p.iid m).expect f), ProbDist.expect_const]

variable {D : ℕ → Source P Y} {p : ProbDist Y ℝ}

def bias (D : ℕ → Source P Y) (p : ProbDist Y ℝ)
    (M : ℕ → ℕ) (f : ∀ n, (Fin (M n) → Y) → ℝ) (x : ℕ × Ω) :=
  (((D x.1).row x.2).iid (M x.1)).expect (f x.1) - (p.iid (M x.1)).expect (f x.1)

theorem mean_square (D : ℕ → Source P Y) (p : ProbDist Y ℝ) (M : ℕ → ℕ)
    (f : ∀ n, (Fin (M n) → Y) → ℝ) (n : ℕ) (hn : M n + M n ≤ N n)
    (hf : ∀ w, |f n w| ≤ R) :
    Integrable (fun ω => bias D p M f (n, ω) ^ 2) P ∧
    ∫ ω, bias D p M f (n, ω) ^ 2 ∂P ≤ ((R+R)^2 - (-(R+R)^2)) *
      tvDist (observations D N n) (observations (fixed P (fun _ => p)) N n) := by
  obtain ⟨g, hg, he⟩ := square p (f n) hf hn
  let A := (D n).replicate (N n)
  have hh : (fun ω => bias D p M f (n, ω) ^ 2) = fun ω => (A.row ω).expect g :=
    funext fun ω => (he _).symm
  rw [hh]
  constructor
  · exact integrable_finsetSum _ fun i _ => (A.integrable i).mul_const _
  have hv := abs_expect_sub_le_tvDist_of_bounds (observations D N n)
    (observations (fixed P (fun _ => p)) N n) g
    (fun w => (abs_le.mp (hg w)).1) (fun w => (abs_le.mp (hg w)).2)
  have hz : (observations (fixed P (fun _ => p)) N n).expect g = 0 := by
    rw [observations, Source.average_expect]
    change ∫ _ : Ω, (p.iid (N n)).expect g ∂P = _
    simp [he]
  rw [hz, sub_zero] at hv
  rw [← A.average_expect]
  exact (le_abs_self _).trans hv

theorem block_limit
    (ht : Tendsto (fun n => tvDist (observations D N n)
      (observations (fixed P (fun _ => p)) N n)) atTop (𝓝 0))
    (M : ℕ → ℕ) (hm : ∀ n, M n + M n ≤ N n)
    (f : ∀ n, (Fin (M n) → Y) → ℝ) (hf : ∀ n w, |f n w| ≤ R) :
    Tendsto (bias D p M f) (inProbability P) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun δ hδ => eventually_inProbability.mpr fun ε hε => ?_
  have hu := ht.const_mul ((R+R)^2 - (-(R+R)^2))
  rw [mul_zero] at hu
  filter_upwards [hu.eventually_le_const (mul_pos (sq_pos_of_pos hδ) hε)] with n hn
  obtain ⟨hi, he⟩ := mean_square D p M f n (hm n) (hf n)
  have hv := mul_meas_ge_le_integral_of_nonneg (μ := P)
    (ae_of_all _ fun ω => sq_nonneg (bias D p M f (n, ω))) hi (δ^2)
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hδ)
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (sq_nonneg δ))
    (hv.trans (he.trans hn))
  intro ω hw
  simp only [mem_ofPred_eq, Real.dist_eq, sub_zero, not_lt] at hw
  exact sq_le_sq.mpr ((abs_of_pos hδ).trans_le hw)

def clip (R t : ℝ) := max (-R) (min R t)

private theorem clip_le (hR : 0 ≤ R) (x : ℝ) : |clip R x| ≤ R :=
  abs_le.mpr ⟨le_max_left _ _, max_le (neg_le_self hR) (min_le_left _ _)⟩

private theorem near (x y : ℝ) :
    |clip R x - clip R y| ≤ ((x - y)^2 + 1) / 2 := by
  have ht : |clip R x - clip R y| ≤ |x - y| := by
    unfold clip
    refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
    · simp
    exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp) le_rfl)
  nlinarith [sq_nonneg (|x-y| - 1), sq_abs (x-y)]

private theorem far (hR : 0 < R) (x : ℝ) : |clip R x - x| ≤ x^2 / R := by
  rw [le_div_iff₀ hR]
  unfold clip
  rcases le_total x R with h|h
  · rw [min_eq_right h]
    rcases le_total (-R) x with e|e
    · rw [max_eq_right e, sub_self, abs_zero, zero_mul]
      exact sq_nonneg _
    rw [max_eq_left e, abs_of_nonneg (sub_nonneg.mpr e)]
    nlinarith
  rw [min_eq_left h, max_eq_right (neg_le_self hR.le), abs_of_nonpos (sub_nonpos.mpr h)]
  nlinarith

private theorem absolute (p : ProbDist Y ℝ) (f g : Y → ℝ) (h : ∀ x, |f x| ≤ g x) :
    |p.expect f| ≤ p.expect g := by
  unfold ProbDist.expect
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => by
    rw [abs_mul, abs_of_nonneg (p.nonneg _)]
    exact mul_le_mul_of_nonneg_left (h i) (p.nonneg _))

theorem clipping (p : ProbDist Y ℝ) (f : Y → ℝ) {u : ℝ} (he : p.expect f = u)
    (hv : p.expect (fun y => (f y - u) ^ 2) ≤ 1) (hR : 0 < R) :
    |p.expect (clip R ∘ f) - clip R u| ≤ 1 ∧
    |p.expect (clip R ∘ f) - u| ≤ (1 + u ^ 2) / R := by
  have h₁ := absolute p (fun y => clip R (f y) - clip R u)
    (fun y => ((f y - u)^2 + 1) * (2:ℝ)⁻¹) (fun y => by
      simpa only [div_eq_mul_inv] using (near (R := R) (f y) u))
  have h₂ := absolute p (fun y => clip R (f y) - f y) (fun y => f y ^ 2 * R⁻¹)
    (fun y => by simpa only [div_eq_mul_inv] using far hR (f y))
  rw [ProbDist.expect_sub, ProbDist.expect_const, ProbDist.expect_mul_const,
    ProbDist.expect_add, ProbDist.expect_const] at h₁
  rw [ProbDist.expect_sub, he, ProbDist.expect_mul_const] at h₂
  refine ⟨h₁.trans (by linarith), h₂.trans ?_⟩
  rw [div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [ProbDist.centered_second, he] at hv
  linarith [sq_nonneg (u-u)]

def score (m : ℕ) (y : Y) (b : ℝ) (w : Fin m → Y) :=
  √m * (Histogram.freq y w - b)

theorem estimate (p : ProbDist Y ℝ) (y : Y) (b : ℝ) (m : ℕ) :
    let u := √m * (p y - b)
    (p.iid m).expect (score m y b) = u ∧
      (p.iid m).expect (fun w => (score m y b w - u)^2) ≤ 1 := by
  intro u
  rcases m.eq_zero_or_pos with rfl|hm
  · unfold score
    simp [u, ProbDist.expect_const]
  constructor
  · unfold score Histogram.freq
    rw [ProbDist.expect_const_mul, ProbDist.expect_sub, ProbDist.expect_const,
      ProbDist.expect_sampleAverage _ _ hm, Histogram.mean]
  have he (w : Fin m → Y) : (score m y b w - u)^2 = m *
      (ProbDist.sampleAverage (Histogram.cell y) w - p y)^2 := by
    rw [score, show u = _ from rfl, ← mul_sub, mul_pow, sq_sqrt (Nat.cast_nonneg _),
      sub_sub_sub_cancel_right]
    rfl
  have ht := p.variance_sampleAverage (Histogram.cell y) hm
  rw [Histogram.mean, Histogram.second] at ht
  simp_rw [he]
  rw [ProbDist.expect_const_mul, ht, mul_div_cancel₀ _ (by positivity)]
  linarith [p.le_one y, sq_nonneg (p y)]

private theorem recover {u v w ε : ℝ} (hR : 4 ≤ R) (he : 12 < ε * R)
    (a : |v - clip R u| ≤ 1) (b : |v - u| ≤ (1 + u ^ 2) / R) (c : |w| ≤ 1 / R)
    (d : |v - w| ≤ min (ε / 2) (1 / 2)) : |u| < ε := by
  have hr : 0 < R := by linarith
  have hv := (abs_le.mp d)
  have hw : |w| ≤ 1 / 4 := c.trans (one_div_le_one_div_of_le (by norm_num) hR)
  have hc : |clip R u| ≤ 2 := by
    rw [abs_le] at a hw ⊢
    constructor <;> linarith [min_le_right (ε/2) ((1:ℝ)/2)]
  have hu : clip R u = u := by
    rw [abs_le, clip] at hc
    rcases le_total u R with h|h
    · rw [clip, min_eq_right h]
      rw [min_eq_right h] at hc
      exact max_eq_right ((le_max_iff.mp hc.1).resolve_left (by linarith) |>.trans'
        (by linarith))
    rw [min_eq_left h] at hc
    linarith [le_max_right (-R) R]
  rw [hu] at hc
  have hb : |v - u| ≤ 5 / R := b.trans (div_le_div_of_nonneg_right
    (by nlinarith [sq_abs u, abs_nonneg u]) hr.le)
  have hx : 5 / R + 1 / R < ε / 2 := by
    rw [← add_div, div_lt_iff₀ hr]
    linarith
  rw [abs_le] at hb c
  rw [abs_lt]
  constructor <;> linarith [min_le_left (ε/2) ((1:ℝ)/2)]

/-- Any vanishing discrepancy between the *averages* forces the
hidden displacement to vanish on the square-root panel scale. -/
theorem half_limit
    (ht : Tendsto (fun n => tvDist (observations D N n)
      (observations (fixed P (fun _ => p)) N n)) atTop (𝓝 0))
    (M : ℕ → ℕ) (hm : ∀ n, M n + M n ≤ N n) (y : Y) :
    Tendsto (fun x => √(M x.1) * ((D x.1).row x.2 y - p y))
      (inProbability P) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let R := max 4 (13 / ε)
  have hR : 4 ≤ R := le_max_left _ _
  have hr : 0 < R := by linarith
  have he : 12 < ε * R := (by norm_num : (12:ℝ) < 13).trans_le
    ((div_le_iff₀' hε).mp (le_max_right _ _))
  let f n := clip R ∘ score (M n) y (p y)
  have hu := block_limit ht M hm f (fun _ _ => clip_le hr.le _)
  filter_upwards [(hu.abs.eventually_le_const (by rw [abs_zero]; positivity :
    |(0:ℝ)| < min (ε/2) (1/2)))] with x hx
  let g := score (M x.1) y (p y)
  let r := (D x.1).row x.2
  have hq (z : ProbDist Y ℝ) := clipping (z.iid (M x.1)) g
    (estimate z y (p y) (M x.1)).1 (estimate z y (p y) (M x.1)).2 hr
  have hw := (hq p).2
  simp only [sub_self, mul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, add_zero] at hw
  rw [Real.dist_eq, sub_zero]
  exact recover hR he (hq r).1 (hq r).2 hw hx

/-- A possible odd leftover report is harmless once one draw itself
has asymptotically the baseline law, conditional on the sample. -/
theorem coordinate
    (ht : Tendsto (fun n => tvDist (observations D N n)
      (observations (fixed P (fun _ => p)) N n)) atTop (𝓝 0)) (y : Y)
    (he : Tendsto (fun x => (D x.1).row x.2 y) (inProbability P) (𝓝 (p y))) :
    Tendsto (fun x => N x.1 * ((D x.1).row x.2 y - p y)^2)
      (inProbability P) (𝓝 0) := by
  let M (n) := N n / 2
  have hm (n) : M n + M n ≤ N n := by unfold M; omega
  have hv := (((half_limit ht M hm y).pow 2).const_mul 2).add ((he.sub_const (p y)).pow 2)
  norm_num at hv
  refine squeeze_zero (fun _ => by positivity) (fun x => ?_) hv
  rw [mul_pow, sq_sqrt (Nat.cast_nonneg _), ← mul_assoc]
  have hh : (N x.1 : ℝ) ≤ 2 * (M x.1 : ℝ) + 1 := by
    exact_mod_cast (show N x.1 ≤ 2 * M x.1 + 1 by unfold M; omega)
  nlinarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg ((D x.1).row x.2 y - p y))]

end Split

/-- On a fixed support with a common limiting row, total variation
vanishes precisely at vanishing conditional information. -/
theorem vanishing_iff {D : ℕ → Source P Y} {p : ProbDist Y ℝ}
    (he : ∀ y, Tendsto (fun x => (D x.1).row x.2 y) (inProbability P) (𝓝 (p y)))
    (hz : ∀ y, p y = 0 → ∀ᶠ x in inProbability P, (D x.1).row x.2 y = 0) :
    Tendsto (fun n => tvDist (observations D N n)
      (observations (fixed P (fun _ => p)) N n)) atTop (𝓝 0) ↔
    Tendsto (fun x => N x.1 * distance D p x) (inProbability P) (𝓝 0) := by
  refine ⟨fun ht => ?_, fun ht => invisible (D := D) (E := fixed P (fun _ => p)) (N := N) ht⟩
  have hv (y : Y) : Tendsto (fun x => N x.1 * (√((D x.1).row x.2 y) - √(p y))^2)
      (inProbability P) (𝓝 0) := by
    rcases (p.nonneg y).eq_or_lt with h|h
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hz y h.symm] with x hx
      simp [hx, ← h]
    have hh := (Split.coordinate ht y (he y)).div_const (p y)
    rw [zero_div] at hh
    refine squeeze_zero (fun _ => by positivity) (fun x => ?_) hh
    rw [le_div_iff₀ h, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (Histogram.sqrt_loss (((D x.1).row x.2).nonneg y) h.le) (Nat.cast_nonneg _)
  simp only [distance, ProbDist.hellingerSq_eq, Finset.mul_sum]
  simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ fun y _ => hv y

/-- The reciprocal of an asymptotically positive factor is tight.
This does not require a finite negative moment. -/
theorem inverse_tight {u : ℕ × Ω → ℝ} {Z : Ω' → ℝ}
    (h : TendstoInDistribution (fun n ω => u (n, ω)) atTop Z (fun _ => P) Q)
    (hz : ∀ᵐ z ∂Q, 0 < Z z) : Tight P (fun x => (u x)⁻¹) := by
  refine Tight.of_law (Z := (fun t : ℝ => t⁻¹) ∘ Z) (Q := Q)
    (moving_map (C := univ) (g := fun _ (t : ℝ) => t⁻¹) (G := fun t : ℝ => t⁻¹)
      h (fun _ => .of_forall fun _ => trivial) (fun _ => measurable_inv)
      h.aemeasurable_limit.inv ?_)
  filter_upwards [hz] with z hz'
  rw [nhdsWithin_univ]
  exact (continuousAt_inv₀ hz'.ne').tendsto.comp tendsto_snd

/-- At a nonzero response the two sharp endpoints differ. A positive
finite limiting information budget can yield neither total variation
zero nor total variation one. -/
theorem Response.invisible_iff {D : ℕ → Source P Y} {p : ProbDist Y ℝ}
    {s : ℕ × Ω → ℝ} {Z : Ω' → Y → ℝ} (h : Response D p s Q Z)
    (hp : ∀ᵐ z ∂Q, 0 < information p (Z z)) :
    Tendsto (fun n => tvDist (observations D N n)
      (observations (fixed P (fun _ => p)) N n)) atTop (𝓝 0) ↔
    Tendsto (fun x => N x.1 * s x ^ 2) (inProbability P) (𝓝 0) := by
  refine ⟨fun ht => ?_, h.subcritical⟩
  have hv := (vanishing_iff h.baseline h.support).mp ht
  let u (x) := distance D p x / s x ^ 2
  have hg := inverse_tight (u := u) h.information_law hp
  refine (hg.mul_vanishing hv).congr' ?_
  filter_upwards [(positive_law (u := u) h.information_law hp).1] with x hx
  have hd : distance D p x ≠ 0 := by
    intro he
    simp [u, he] at hx
  dsimp only [u]
  field_simp

end Panel
end Rati.SLT.Phase

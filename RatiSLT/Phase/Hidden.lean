/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Phase.Detection

/-!
# What can a reader infer from a hidden random law?

A training environment selects the entire conditional report distribution.
The reader sees independent draws from it but does not see the environment.
We characterize separation of any two such composite hypotheses on a
fixed finite alphabet. Outside events of vanishing probability the two
families of rows must have a uniform Hellinger gap at the sampling scale.
Rows at *different* hidden samples have to be compared. The proof includes
a uniform error bound for the square roots of empirical frequencies, even
at the boundary of the simplex.
-/

noncomputable section
namespace Rati.SLT.Phase.Panel

open Filter Topology MeasureTheory Set Real Rati.Learning

variable {Ω Y : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [Fintype Y] {N : ℕ → ℕ}

namespace Histogram

open Classical in
def cell (y : Y) (z : Y) : ℝ := if z = y then 1 else 0

theorem mean (p : ProbDist Y ℝ) (y : Y) :
    p.expect (cell y) = p y := by
  classical
  simp [ProbDist.expect, cell]

theorem second (p : ProbDist Y ℝ) (y : Y) :
    p.expect (fun z => cell y z ^ 2) = p y := by
  classical
  simp [ProbDist.expect, cell, ite_pow]

variable {n : ℕ}

def freq (y : Y) (w : Fin n → Y) := ProbDist.sampleAverage (cell y) w

omit [Fintype Y] in
theorem nonneg (y : Y) (w : Fin n → Y) : 0 ≤ freq y w := by
  unfold freq ProbDist.sampleAverage cell
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by split <;> norm_num)

theorem sqrt_loss {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (√a - √b)^2 * b ≤ (a - b)^2 := by
  have he : a - b = (√a - √b) * (√a + √b) := by
    rw [mul_comm (√a - √b), ← sq_sub_sq, sq_sqrt ha, sq_sqrt hb]
  rw [he, mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  nlinarith [sq_sqrt hb, mul_nonneg (sqrt_nonneg a) (sqrt_nonneg b)]

/-- The bound is uniform in the probability of the cell. -/
theorem cell_bound (p : ProbDist Y ℝ) (hn : 0 < n) (y : Y) :
    n * (p.iid n).expect (fun w => (√(freq y w) - √(p y))^2) ≤ 1 := by
  rcases (p.nonneg y).eq_or_lt with he|hp
  · have ht := p.expect_sampleAverage (cell y) hn
    rw [mean, ← he] at ht
    simp_rw [← he, sqrt_zero, sub_zero, sq_sqrt (nonneg _ _)]
    rw [show (p.iid n).expect (freq y) = 0 from ht, mul_zero]
    exact zero_le_one
  have hx := (p.iid n).expect_mono fun w => sqrt_loss (nonneg y w) hp.le
  rw [ProbDist.expect_mul_const] at hx
  have hv := p.variance_sampleAverage (cell y) hn
  rw [mean, second] at hv
  have hh := (le_div_iff₀' (by positivity : 0 < (n : ℝ))).mp (hx.trans_eq hv)
  refine le_of_mul_le_mul_right ?_ hp
  rw [mul_assoc, one_mul]
  exact hh.trans (sub_le_self _ (sq_nonneg _))

def error (p : ProbDist Y ℝ) (w : Fin n → Y) :=
  n * ∑ y, (√(freq y w) - √(p y))^2

theorem error_nonneg (p : ProbDist Y ℝ) (w : Fin n → Y) : 0 ≤ error p w :=
  mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem bound (p : ProbDist Y ℝ) (hn : 0 < n) :
    (p.iid n).expect (error p) ≤ Fintype.card Y := by
  unfold error
  rw [ProbDist.expect_const_mul, ProbDist.expect_sum _ (fun y w => (√(freq y w) - √(p y))^2),
    Finset.mul_sum]
  simpa using Finset.sum_le_sum (s := Finset.univ) fun y _ => cell_bound p hn y

theorem tail (p : ProbDist Y ℝ) (hn : 0 < n) {a : ℝ} (ha : 0 < a)
    (A : (Fin n → Y) → Prop) (he : ∀ w, A w → a ≤ error p w) :
    (p.iid n).chance A ≤ Fintype.card Y / a := by
  rw [le_div_iff₀ ha, ProbDist.chance, ← ProbDist.expect_mul_const]
  refine le_trans ((p.iid n).expect_mono (g := error p) ?_) (bound p hn)
  intro w
  split
  · next hw => simpa using he w hw
  · simpa using error_nonneg p w

theorem compare (p q : ProbDist Y ℝ) (w : Fin n → Y) :
    n * p.hellingerSq q ≤ 2 * (error p w + error q w) := by
  rw [ProbDist.hellingerSq_eq, error, error, ← mul_add, ← Finset.sum_add_distrib,
    mul_left_comm (2:ℝ), Finset.mul_sum _ _ (2 : ℝ)]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => ?_) (Nat.cast_nonneg _)
  nlinarith [sq_nonneg (2 * √(freq y w) - √(p y) - √(q y))]

end Histogram

variable {D E : ℕ → Source P Y}

def risk (D : ℕ → Source P Y) (A : ∀ n, (Fin (N n) → Y) → Prop) (x : ℕ × Ω) :=
  (((D x.1).row x.2).iid (N x.1)).chance (A x.1)

theorem risk_iff (D : ℕ → Source P Y) (A : ∀ n, (Fin (N n) → Y) → Prop) :
    Tendsto (fun n => (observations D N n).chance (A n)) atTop (𝓝 0) ↔
      Tendsto (risk D A) (inProbability P) (𝓝 0) := by
  simp_rw [observations, Source.average_chance]
  exact integral_zero_iff (u := risk D A) (fun n => ((D n).replicate (N n)).chance_integrable (A n))
    (fun _ => chance_mem _ _)

private theorem optimal (p q : ProbDist Y ℝ) :
    p.chance (fun y => p y ≤ q y) + q.chance (fun y => ¬ p y ≤ q y) = 1 - tvDist p q := by
  classical
  rw [← sum_min_eq_one_sub_tvDist, ProbDist.chance, ProbDist.chance, ProbDist.expect,
    ProbDist.expect, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases h : p y ≤ q y
  · simp [h]
  · simp [h, min_eq_right (le_of_not_ge h)]

theorem test_iff : Separates D E N ↔
    ∃ A : ∀ n, (Fin (N n) → Y) → Prop, Tendsto (risk D A) (inProbability P) (𝓝 0) ∧
      Tendsto (risk E (fun n w => ¬ A n w)) (inProbability P) (𝓝 0) := by
  constructor
  · intro h
    let A (n) (w : Fin (N n) → Y) := observations D N n w ≤ observations E N n w
    have ht := (tendsto_const_nhds (x := (1:ℝ))).sub h
    rw [sub_self] at ht
    refine ⟨A, (risk_iff D A).mp ?_, (risk_iff E _).mp ?_⟩
    · exact squeeze_zero (fun _ => ProbDist.chance_nonneg _ _) (fun n =>
        (le_add_of_nonneg_right (ProbDist.chance_nonneg _ _)).trans_eq (optimal _ _)) ht
    · exact squeeze_zero (fun _ => ProbDist.chance_nonneg _ _) (fun n =>
        (le_add_of_nonneg_left (ProbDist.chance_nonneg _ _)).trans_eq (optimal _ _)) ht
  rintro ⟨A, hd, he⟩
  exact separates_of_test D E A ((risk_iff D A).mpr hd) ((risk_iff E _).mpr he)

private theorem rate {u : ℕ × Ω → ℝ} (h : Tendsto u (inProbability P) (𝓝 0))
    (hu : ∀ x, 0 ≤ u x) :
    ∃ r : ℕ → ℝ, Tendsto r atTop atTop ∧
      ∀ᶠ x in inProbability P, u x ≤ exp (-2 * (r x.1)^2) / 4 := by
  let v (x : ℕ × Ω) := 4 * (u x + 1 / (x.1 + 1))
  have hp (x) : 0 < v x := mul_pos (by norm_num)
    (add_pos_of_nonneg_of_pos (hu x) (by positivity))
  have hz : Tendsto v (inProbability P) (𝓝 0) := by
    simpa only [add_zero, mul_zero, Function.comp_def] using
      (h.add (tendsto_one_div_add_atTop_nhds_zero_nat.comp horizon)).const_mul 4
  have hl := tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr
    ⟨hz, Eventually.of_forall hp⟩)
  obtain ⟨r, hr, he⟩ := lower_quantile ((tendsto_neg_atBot_atTop.comp hl).atTop_div_const
    (by norm_num : (0:ℝ) < 2))
  refine ⟨_, tendsto_sqrt_atTop.comp hr, ?_⟩
  filter_upwards [he, horizon.eventually (hr.eventually_ge_atTop 0)] with x hx hx'
  change r x.1 ≤ -log (v x) / 2 at hx
  rw [Function.comp_apply, sq_sqrt hx', le_div_iff₀ (by norm_num)]
  refine le_trans (b := v x) ?_ ?_
  · unfold v
    linarith [show 0 < (1:ℝ) / (x.1 + 1) by positivity]
  exact (log_le_iff_le_exp (hp x)).mp (by linarith)

/-- The independent variables range over the same high-probability
event. No averaging over the pair is allowed inside the bound. -/
def UniformAffinity (D E : ℕ → Source P Y) (N : ℕ → ℕ) : Prop :=
  ∃ (r : ℕ → ℝ) (U : ℕ × Ω → Prop), Tendsto r atTop atTop ∧
    (∀ᶠ x in inProbability P, U x) ∧
    ∀ᶠ n in atTop, ∀ ω ν, U (n, ω) → U (n, ν) →
      bhattacharyya ((D n).row ω) ((E n).row ν) ^ N n ≤ exp (-(r n)^2)

theorem Separates.uniform (h : Separates D E N) : UniformAffinity D E N := by
  classical
  obtain ⟨A, hd, he⟩ := test_iff.mp h
  let B (n) (w : Fin (N n) → Y) := ¬ A n w
  have hn (x) : 0 ≤ risk D A x := ProbDist.chance_nonneg _ _
  have hm (x) : 0 ≤ risk E B x := ProbDist.chance_nonneg _ _
  have ht := hd.add he
  rw [add_zero] at ht
  obtain ⟨r, hr, hu⟩ := rate ht (fun x => add_nonneg (hn x) (hm x))
  refine ⟨r, _, hr, hu, .of_forall fun n ω ν hw hv => ?_⟩
  let p := ((D n).row ω).iid (N n)
  let q := ((E n).row ν).iid (N n)
  have hl : 1 - tvDist p q ≤ risk D A (n, ω) + risk E B (n, ν) := by
    rw [← one_mul (1 - tvDist p q)]
    exact two_point_loss _ _ (fun _ => by split <;> norm_num) (fun _ => by split <;> norm_num)
      fun w => by by_cases h : A n w <;> simp [B, h]
  rw [← bhattacharyya_iid]
  refine (ProbDist.affinity_overlap p q).trans ?_
  rw [← sqrt_mul (sub_nonneg.mpr (tvDist_le_one _ _)), sqrt_le_iff]
  refine ⟨(exp_pos _).le, ?_⟩
  rw [← exp_nsmul, two_nsmul, show -(r n)^2 + -(r n)^2 = -2 * (r n)^2 by ring]
  linarith only [hl, hm (n, ω), hn (n, ν), hw, hv]

namespace Family

variable {n : ℕ} {r : ℝ} {p q : ProbDist Y ℝ}

theorem wide (hr : 1 ≤ r) (hn : r ≤ n)
    (h : bhattacharyya p q ^ n ≤ exp (-r ^ 2)) : r ≤ n * p.hellingerSq q := by
  by_cases he : 1 / 2 ≤ bhattacharyya p q
  · have hp := (by norm_num : (0:ℝ) < 1 / 2).trans_le he
    rw [← exp_log (pow_pos hp _), log_pow, exp_le_exp] at h
    have hu := mul_le_mul_of_nonneg_left (ProbDist.affinity_log_gap (by norm_num) he)
      (Nat.cast_nonneg (α := ℝ) n)
    rw [ProbDist.hellingerSq]
    nlinarith [show r ≤ r^2 by nlinarith]
  apply hn.trans
  exact le_mul_of_one_le_right (Nat.cast_nonneg _) (by rw [ProbDist.hellingerSq]; linarith)

theorem narrow (hr : 1 ≤ r) (hn : (n : ℝ) < r)
    (h : bhattacharyya p q ^ n ≤ exp (-r ^ 2)) : bhattacharyya p q ≤ exp (-r) := by
  by_contra! he
  have hp := (exp_pos _).trans he
  rw [← exp_log (pow_pos hp _), log_pow, exp_le_exp] at h
  have hu := (lt_log_iff_exp_lt hp).mpr he
  nlinarith [mul_le_mul_of_nonneg_left hu.le (Nat.cast_nonneg (α := ℝ) n)]

private theorem first (i : Fin n) {a : ℝ} (ha : 0 ≤ a) (A : Y → Prop)
    (he : ∀ y, A y → p y ≤ a) :
    (p.iid n).chance (fun w => A (w i)) ≤ Fintype.card Y * a := by
  classical
  change (p.iid n).expect (fun w => if A (w i) then 1 else 0) ≤ _
  rw [ProbDist.iid, ProbDist.expect_pi_eval (fun _ => p) i
    (fun y => if A y then 1 else 0), ProbDist.expect]
  have hb (y) (_ : y ∈ Finset.univ) : p y * (if A y then (1:ℝ) else 0) ≤ a := by
    split
    · next hy => simpa using he y hy
    · simpa using ha
  simpa using Finset.sum_le_sum hb

private theorem small (y : Y) {a : ℝ} (ha : 0 ≤ a)
    (he : bhattacharyya p q ≤ a) (hq : a < q y) : p y ≤ a := by
  have h := (Finset.single_le_sum (f := fun i => √(p i * q i))
    (fun i _ => sqrt_nonneg _) (Finset.mem_univ y)).trans he
  have hb := (sqrt_le_iff.mp h).2
  exact le_of_mul_le_mul_right (hb.trans (by rw [sq]; gcongr)) (ha.trans_lt hq)

/-- A classifier for a family of alternatives. Small panels can use
the first symbol alone. Larger panels use the square-root histogram. -/
def test (n : ℕ) (r : ℝ) (T : Set (ProbDist Y ℝ)) (w : Fin n → Y) : Prop :=
  if h : 0 < n then
    if (n : ℝ) < r then ∃ q ∈ T, exp (-r) < q (w ⟨0, h⟩)
    else ∃ q ∈ T, Histogram.error q w < r / 4
  else False

theorem errors (hr : 1 ≤ r) {T : Set (ProbDist Y ℝ)} (hq : q ∈ T)
    (h : ∀ z ∈ T, bhattacharyya p z ^ n ≤ exp (-r ^ 2)) :
    (p.iid n).chance (test n r T) ≤
      Fintype.card Y * exp (-r) + Fintype.card Y / (r / 4) ∧
    (q.iid n).chance (fun w => ¬ test n r T w) ≤
      Fintype.card Y * exp (-r) + Fintype.card Y / (r / 4) := by
  have hp : 0 < r := by linarith
  have hn : 0 < n := by
    by_contra! he
    have hu := h _ hq
    rw [Nat.eq_zero_of_le_zero he, pow_zero, one_le_exp_iff] at hu
    nlinarith
  unfold test
  simp only [dite_eq_left hn]
  by_cases hv : (n : ℝ) < r
  · simp only [ite_eq_left hv]
    have hc : (Fintype.card Y : ℝ) * exp (-r) ≤
        Fintype.card Y * exp (-r) + Fintype.card Y / (r / 4) :=
      le_add_of_nonneg_right (by positivity)
    constructor
    · refine le_trans (first ⟨0, hn⟩ (exp_pos _).le (fun y => ∃ z ∈ T, exp (-r) < z y) ?_) hc
      rintro y ⟨z, hz, ht⟩
      exact small y (exp_pos _).le (narrow hr hv (h _ hz)) ht
    · refine le_trans (first ⟨0, hn⟩ (exp_pos _).le
        (fun y => ¬ ∃ z ∈ T, exp (-r) < z y) ?_) hc
      exact fun y hy => le_of_not_gt fun hh => hy ⟨q, hq, hh⟩
  simp only [ite_eq_right hv]
  have hc : (Fintype.card Y : ℝ) / (r / 4) ≤
      Fintype.card Y * exp (-r) + Fintype.card Y / (r / 4) :=
    le_add_of_nonneg_left (by positivity)
  constructor
  · refine le_trans (Histogram.tail p hn (by positivity) _ ?_) hc
    rintro w ⟨z, hz, ht⟩
    linarith [Histogram.compare p z w, wide hr (le_of_not_gt hv) (h _ hz)]
  · refine le_trans (Histogram.tail q hn (by positivity) _ ?_) hc
    exact fun w hw => le_of_not_gt fun hh => hw ⟨q, hq, hh⟩

end Family

/-- Exact detection criterion including bounded and oscillating panels.
A single typical set can be used on both sides. -/
theorem separates_iff_uniform : Separates D E N ↔ UniformAffinity D E N := by
  refine ⟨Separates.uniform, ?_⟩
  rintro ⟨r, U, hr, hu, he⟩
  let T (n) : Set (ProbDist Y ℝ) := {z | ∃ ν, U (n, ν) ∧ (E n).row ν = z}
  let A (n) := Family.test (N n) (r n) (T n)
  let c (n : ℕ) := Fintype.card Y * exp (-r n) + Fintype.card Y / (r n / 4)
  have hc : Tendsto c atTop (𝓝 0) := by
    have h₁ := (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hr)).const_mul
      (Fintype.card Y : ℝ)
    have h₂ := tendsto_const_nhds (x := (Fintype.card Y : ℝ)) |>.div_atTop
      (hr.atTop_div_const (by norm_num : (0:ℝ) < 4))
    simpa only [mul_zero, zero_add, Function.comp_def] using h₁.add h₂
  have hb : ∀ᶠ x in inProbability P,
      risk D A x ≤ c x.1 ∧ risk E (fun n w => ¬ A n w) x ≤ c x.1 := by
    filter_upwards [hu, horizon.eventually he, horizon.eventually (hr.eventually_ge_atTop 1)]
      with x hx hn hp
    refine Family.errors hp (T := T x.1) ⟨x.2, hx, rfl⟩ ?_
    rintro z ⟨ν, hv, rfl⟩
    exact hn _ _ hx hv
  exact test_iff.mpr ⟨A, squeeze_zero' (.of_forall fun _ => ProbDist.chance_nonneg _ _)
    (hb.mono fun _ h => h.1) (hc.comp horizon),
    squeeze_zero' (.of_forall fun _ => ProbDist.chance_nonneg _ _)
      (hb.mono fun _ h => h.2) (hc.comp horizon)⟩

/-- Uniform separation of the two sets of conditional laws on
high-probability environments. -/
def UniformGap (D E : ℕ → Source P Y) (N : ℕ → ℕ) : Prop :=
  ∃ (r : ℕ → ℝ) (U : ℕ × Ω → Prop), Tendsto r atTop atTop ∧
    (∀ᶠ x in inProbability P, U x) ∧
    ∀ᶠ n in atTop, ∀ ω ν, U (n, ω) → U (n, ν) →
      r n ≤ N n * ProbDist.hellingerSq ((D n).row ω) ((E n).row ν)

theorem UniformGap.separates (h : UniformGap D E N) : Separates D E N := by
  obtain ⟨r, U, hr, hu, he⟩ := h
  have ht := hr.atTop_div_const (by norm_num : (0:ℝ) < 2)
  refine separates_iff_uniform.mpr ⟨_, U, tendsto_sqrt_atTop.comp ht, hu, ?_⟩
  filter_upwards [he, ht.eventually_ge_atTop 0] with n hn hp ω ν hw hv
  let p := (D n).row ω
  let q := (E n).row ν
  have hb := pow_le_pow_left₀ (bhattacharyya_nonneg p q)
    (by simpa using Real.add_one_le_exp (bhattacharyya p q - 1)) (N n)
  apply hb.trans
  rw [← exp_nat_mul, Function.comp_apply, sq_sqrt hp, exp_le_exp]
  have hc : r n ≤ N n * p.hellingerSq q := hn _ _ hw hv
  unfold ProbDist.hellingerSq at hc
  linarith

theorem separates_iff_gap (hN : Tendsto N atTop atTop) :
    Separates D E N ↔ UniformGap D E N := by
  refine ⟨fun h => ?_, UniformGap.separates⟩
  obtain ⟨r, U, hr, hu, he⟩ := h.uniform
  have ht : Tendsto (fun n => min (r n) (N n : ℝ)) atTop atTop := by
    refine tendsto_atTop.mpr fun a => ?_
    filter_upwards [hr.eventually_ge_atTop a,
      (tendsto_natCast_atTop_iff.mpr hN).eventually_ge_atTop a] with n h₁ h₂
    exact le_min h₁ h₂
  refine ⟨_, U, ht, hu, ?_⟩
  filter_upwards [he, ht.eventually_ge_atTop 1] with n hn hp ω ν hw hv
  refine Family.wide hp (min_le_right _ _) ((hn _ _ hw hv).trans (exp_le_exp.mpr ?_))
  exact neg_le_neg (pow_le_pow_left₀ (zero_le_one.trans hp) (min_le_left _ _) _)

def fixed (P : Measure Ω) (u : ℕ → ProbDist Y ℝ) (n : ℕ) : Source P Y where
  row _ := u n
  measurable _ := aemeasurable_const

theorem fixed_of_gap (u : ℕ → ProbDist Y ℝ)
    (h : Tendsto (fun x => N x.1 * ProbDist.hellingerSq ((D x.1).row x.2) (u x.1))
      (inProbability P) atTop) :
    Separates D (fixed P u) N := by
  obtain ⟨r, hr, hu⟩ := lower_quantile h
  exact UniformGap.separates ⟨r, _, hr, hu, .of_forall fun _ _ _ hw _ => hw⟩

theorem fixed_iff (u : ℕ → ProbDist Y ℝ) (hN : Tendsto N atTop atTop) :
    Separates D (fixed P u) N ↔
      Tendsto (fun x => N x.1 * ProbDist.hellingerSq ((D x.1).row x.2) (u x.1))
        (inProbability P) atTop := by
  refine ⟨fun h => ?_, fixed_of_gap u⟩
  obtain ⟨r, U, hr, hu, he⟩ := (separates_iff_gap hN).mp h
  refine tendsto_atTop_mono' _ ?_ (hr.comp horizon)
  filter_upwards [hu, horizon.eventually he] with x hx hh
  exact hh _ _ hx hx

namespace Hidden

open Rati.Condensation Rati.Condensation.CommonRecovery

variable {R Θ A : Type} {Z : R → Type} [∀ k, Fintype (Z k)] (S : Finset R)
  (L : ∀ k, Θ → ℕ → Source P (Z k)) (J : R → ℕ → ℕ)

/-- Each hidden environment draws one whole report law. Dependence
across readers is unrestricted. -/
def experiment (k : R) (n : ℕ) : Channel Θ (Fin (J k n) → Z k) ℝ :=
  ⟨fun x => observations (L k x) (J k) n⟩

/-- The common learnable partition for arbitrary mixtures of finite
iid panels. The component test only uses single-report laws. -/
theorem common :
    learnablePart S (experiment L J) = components S
      (fun k x y => ¬ UniformAffinity (L k x) (L k y) (J k)) :=
  CommonRecovery.congr S fun _ _ _ _ => not_congr separates_iff_uniform

theorem learns_iff [Fintype Θ] [Nonempty Θ] [Fintype A] [Nonempty A] [DecidableEq A]
    (f : Θ → A) :
    Learns S (experiment L J) f ↔
      ∀ k ∈ S, ∀ x y, f x ≠ f y → Separates (L k x) (L k y) (J k) := by
  rw [CommonRecovery.learns_iff, learnablePart, factors]
  refine forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun _ => ?_
  exact ⟨fun e hxy => by_contra fun hn => hxy (e hn),
    fun e hn => by_contra fun hxy => hn (e hxy)⟩

def comparison (D E : ∀ k, ℕ → Source P (Z k)) (k : R) (x : Bool) :=
  if x then D k else E k

theorem binary (D E : ∀ k, ℕ → Source P (Z k)) :
    Learns S (experiment (comparison D E) J) id ↔
      ∀ k ∈ S, Separates (D k) (E k) (J k) := by
  rw [learns_iff]
  refine ⟨fun h k hk => h k hk true false (by decide), ?_⟩
  intro h k hk x y hxy
  cases x <;> cases y
  · exact (hxy rfl).elim
  · exact (h k hk).congr fun n => tvDist_symm _ _
  · exact h k hk
  · exact (hxy rfl).elim

end Hidden
end Rati.SLT.Phase.Panel

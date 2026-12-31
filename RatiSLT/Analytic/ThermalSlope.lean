/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.SecantExpansion
import RatiSLT.Phase.Thermal

/-!
# The signed empirical evidence and its derivative

Center the log likelihood of every basin at a single reference. The
result is an exponential family in inverse temperature with a common
normalization. Bounds from the two outside temperatures β/4 and 2β
control the difference between its derivative and a very short secant.
Together with the expansion in `SecantExpansion` this identifies the
leading derivative even after cancellations of arbitrary log order.
-/

noncomputable section

namespace Rati.SLT.Phase.Thermal.Family

open Real Set

/-- Scale-free secant bound at a relative step. -/
theorem relative {F : ℕ → ℝ → ℝ} (h : Family F) {b e : ℝ} (hb : 0 < b)
    (he : 0 < e) (he' : e < 1 / 2) :
    |(F 0 (b * (1 + e)) - F 0 b) / e - b * F 1 b| ≤
      32 * (F 0 (b * (1/4)) + F 0 (b * 2)) * e := by
  have ht : b * (1+e) ∈ Ioo b (b + b/2) := ⟨by nlinarith, by nlinarith⟩
  have hs := mul_le_mul_of_nonneg_left (h.secant 0 hb ht) hb.le
  rw [← abs_of_pos hb, ← abs_mul, abs_of_pos hb] at hs
  have hc (z : ℝ) : b * (z / (b*e)) = z / e := by field_simp
  rw [show (b * (1+e) - b) = b*e by ring, mul_sub b, hc] at hs
  refine hs.trans_eq ?_
  rw [constant, show b*(1/4) = b/4 by ring, mul_comm b 2]
  norm_num [Nat.factorial]
  field_simp
  ring

end Rati.SLT.Phase.Thermal.Family

namespace Rati.SLT.Phase.Basin.Mixed.Tilt

open MeasureTheory ProbabilityTheory Filter Topology Real Set SingularLearningTheory Function
open Pricing

variable {X I Ω : Type*} [MeasurableSpace X] {q : Measure X}
  {D : I → Basin q} {Xs : ℕ → Ω → X} {x : ℕ × Ω}

/-- Center all likelihoods at B's empirical reference. The same
exponential factor then cancels out of the posterior. -/
def score (B C : Basin q) (Xs : ℕ → Ω → X) (x : ℕ × Ω) (w : Fin C.d → ℝ) :=
  x.1 * B.fit Xs x - x.1 * C.fit Xs x + C.statistic Xs x w

def component (B C : Basin q) (Xs : ℕ → Ω → X) (x : ℕ × Ω) (v : ℝ)
    (k : ℕ) (b : ℝ) :=
  exp (-v) * Thermal.raw (priorMeasure C.φ C.W) (score B C Xs x) k b

theorem family (B C : Basin q) (hv : C.Valid Xs x) (v : ℝ) :
    Thermal.Family (component B C Xs x v) := by
  refine (Thermal.family ?_).scale (exp_pos _).le
  intro b _
  simp only [score, mul_add, exp_add]
  exact (hv.integrable b).const_mul _

theorem value (B C : Basin q) (Xs : ℕ → Ω → X) (x : ℕ × Ω) (v b : ℝ) :
    component B C Xs x v 0 b =
      exp (b * (x.1 * B.fit Xs x - x.1 * C.fit Xs x) - v) * C.relative b Xs x := by
  rw [component, Thermal.zero, ← C.mgf_relative, mgf, mgf]
  simp only [score, mul_add, exp_add]
  rw [integral_const_mul, ← mul_assoc, ← exp_add, sub_eq_neg_add _ v]

theorem weight [IsProbabilityMeasure q] {b : ℕ × Ω → ℝ} (ht : 1 < x.1 * b x)
    (i : I) (v : I → ℝ) (j : I) :
    Coexistence.weight D Xs b (fitScale (D i) Xs b) (fun _ => v) x j =
      component (D i) (D j) Xs x (v j) 0 (b x) / laplaceScale (D i).lam (D i).m (x.1*b x) := by
  rw [Coexistence.weight, Coexistence.referenceWeight, factor, mul_assoc,
    mul_div_cancel₀ _ ((D j).population_pos _).ne', fitScale, value]
  rw [show b x * (x.1 * (D i).fit Xs x) -
      log (laplaceScale (D i).lam (D i).m (x.1 * b x)) -
      b x * (x.1 * (D j).fit Xs x) - v j =
      b x * (x.1 * (D i).fit Xs x - x.1 * (D j).fit Xs x) - v j -
      log (laplaceScale (D i).lam (D i).m (x.1 * b x)) by ring, exp_sub,
    exp_log (laplaceScale_pos ht), div_mul_eq_mul_div]

variable [Fintype I]

def mass (D : I → Basin q) (Xs : ℕ → Ω → X) (i : I) (v u : I → ℝ) (y : ℝ)
    (x : ℕ × Ω) (k : ℕ) (b : ℝ) :=
  ∑ j, (u j - y) * component (D i) (D j) Xs x (v j) k b

theorem mass_derivative (hv : ∀ j, (D j).Valid Xs x) (i : I) (v u : I → ℝ) (y : ℝ)
    {β : ℝ} (hp : 0 < β) :
    HasDerivAt (mass D Xs i v u y x 0) (mass D Xs i v u y x 1 β) β :=
  HasDerivAt.fun_sum fun j _ =>
    ((family (D i) (D j) (hv j) (v j)).slope 0 hp).const_mul _

theorem numerator_eq [IsProbabilityMeasure q] {b : ℕ × Ω → ℝ} (ht : 1 < x.1 * b x)
    (i : I) (v u : I → ℝ) (y : ℝ) :
    numerator D Xs b i v u y x = mass D Xs i v u y x 0 (b x) /
      laplaceScale (D i).lam (D i).m (x.1 * b x) := by
  rw [numerator, mass, Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ => by rw [weight ht, mul_div_assoc]

/-- The action of β d/dβ − t, before taking out the common scale. -/
def derivative (D : I → Basin q) (Xs : ℕ → Ω → X) (i : I) (v u : I → ℝ) (y t : ℝ)
    (x : ℕ × Ω) (b : ℝ) :=
  b * mass D Xs i v u y x 1 b - t * mass D Xs i v u y x 0 b

theorem derivative_eq (hv : ∀ j, (D j).Valid Xs x) (i : I) (v u : I → ℝ) (y t : ℝ)
    {β : ℝ} (hp : 0 < β) :
    HasDerivAt (fun b => b^(-t) * mass D Xs i v u y x 0 b)
      (β^(-t-1) * derivative D Xs i v u y t x β) β := by
  have hd := ((hasDerivAt_id' β).rpow_const (p := -t) (.inl hp.ne')).mul
    (mass_derivative hv i v u y hp)
  convert hd using 1
  rw [derivative, rpow_sub hp, rpow_one]
  field_simp
  ring


variable [MeasurableSpace Ω] [IsProbabilityMeasure q] {P : Measure Ω} [IsProbabilityMeasure P]
  {b U : ℕ × Ω → ℝ} {i : I} {v u : I → ℝ} {y ρ a : ℝ} {A : ∀ j, (D j).Atlas}
  (hiid : IsIIDSample q Xs P) (hi : ∀ j, Ahead (D i) (D j))

local notation "L" => logTime b
local notation "e" => step b ρ
local notation "b₁" => bump b ρ
def base (B : Basin q) (b : ℕ × Ω → ℝ) (x : ℕ × Ω) :=
  laplaceScale B.lam B.m (x.1 * b x)

local notation "T" => base (D i) b
local notation "W" => active D i v
local notation "G" => delay D i
local notation "C₀" => Coexistence.contrast W u y

include hiid hi

omit [Fintype I] in
/-- Tight envelopes hold for every fixed rescaling of the
temperature. This includes all lower tiers. -/
theorem envelope [Finite I] (hb : MomentWindow (inProbability P) b 1) (v : I → ℝ)
    (j : I) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun x => component (D i) (D j) Xs x (v j) 0 (b x*s) / T x)
      (inProbability P)
      (𝓝 (anchor D (active D i v) G j * s^(-(D i).lam))) := by
  let := Fintype.ofFinite I
  let c x := b x * s
  have hm : MomentWindow (inProbability P) c 1 := by
    refine MomentWindow.linear (by simpa only [zero_mul] using! hb.zero.mul_const s) ?_
    exact (hb.scale.atTop_mul_pos hs tendsto_const_nhds).congr fun _ => mul_assoc _ _ _
  have ht := ((Pricing.fixed hiid hm i v hi 1).weight_limit hiid hm one_pos j).mul
    ((D i).scale_ratio hb.scale tendsto_const_nhds hs)
  refine ht.congr' ?_
  filter_upwards [hm.scale.eventually_gt_atTop 1] with x hx
  rw [weight hx, mul_assoc, div_mul_div_cancel₀ (laplaceScale_pos hx).ne']
  rfl

variable (hb : LogControl P b a U) (hr : 0 < ρ)

include hb hr

omit [Fintype I] in
private theorem estimate [Finite I] (v : I → ℝ) (j : I) :
    Tendsto (fun x => (L x)^ρ * (((component (D i) (D j) Xs x (v j) 0 (b₁ x) -
        component (D i) (D j) Xs x (v j) 0 (b x)) / e x -
        b x * component (D i) (D j) Xs x (v j) 1 (b x)) / T x))
      (inProbability P) (𝓝 0) := by
  have ht := (((envelope hiid hi hb.basic v j (by norm_num : (0:ℝ) < 1/4)).add
    (envelope hiid hi hb.basic v j zero_lt_two)).const_mul 32).mul
      (cost (ρ := ρ) hb)
  rw [mul_zero] at ht
  refine squeeze_zero_norm' ?_ ht
  have he := tendsto_nhdsWithin_iff.mp (small hb hr)
  filter_upwards [Coexistence.Balance.valid hiid D, hb.basic.pos,
    hb.basic.scale.eventually_gt_atTop 1, he.2, he.1.eventually_lt_const (half_pos one_pos)]
      with x hv hp hx he' he''
  have hm : 0 < T x := laplaceScale_pos hx
  have hl : 0 < (L x)^ρ := rpow_pos_of_pos (log_pos hx) _
  have hh := (family (D i) (D j) (hv j) (v j)).relative hp (show 0 < e x from he') he''
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hl, abs_div, abs_of_pos hm]
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hh hm.le) hl.le).trans_eq ?_
  ring


private theorem sum_estimate (v u : I → ℝ) (y : ℝ) :
    Tendsto (fun x => (L x)^ρ * (((mass D Xs i v u y x 0 (b₁ x) -
        mass D Xs i v u y x 0 (b x)) / e x -
        b x * mass D Xs i v u y x 1 (b x)) / T x))
      (inProbability P) (𝓝 0) := by
  have ht := tendsto_finsetSum Finset.univ fun j _ =>
    (estimate hiid hi hb hr v j).const_mul (u j - y)
  simp only [mul_zero, Finset.sum_const_zero] at ht
  refine ht.congr fun x => ?_
  simp only [mass, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ => by ring

omit hiid hi [Fintype I] [IsProbabilityMeasure q] in
private theorem held (B : Basin q) :
    ∀ᶠ x in inProbability P, laplaceScale B.lam B.m (x.1 * b₁ x) =
      laplaceScale B.lam B.m (x.1 * b x) * ratio (-B.lam) (B.m-1) (L x) (e x) := by
  filter_upwards [hb.basic.scale.eventually_gt_atTop 1,
    (tendsto_nhdsWithin_iff.mp (small hb hr)).2] with x hx he
  rw [bump, ← mul_assoc, laplace_ratio _ _ hx (show 0 < e x from he).le]
  rfl

/-- Identify the actual log-temperature derivative to the same order
as the readout. On a degree j its centered slope multiplier is j/2 − t,
even at a corner where several different powers compete. -/
theorem track {μ : Measure (ChartSpace A)} [IsProbabilityMeasure μ]
    (h : ChartLaw A Xs P μ) (hc : Below A C₀ G a ρ) (t : ℝ) :
    Tendsto (fun x => (L x)^ρ *
      (derivative D Xs i v u y (-(D i).lam + t) x (b x) / T x) -
      euler A C₀ G a (U x) ρ t (fields A Xs x.1 x.2))
      (inProbability P) (𝓝 0) := by
  have ht := (secant hb hr h hiid hi (-(D i).lam) ((D i).m-1) t hc).sub
    (sum_estimate hiid hi hb hr v u y)
  rw [sub_zero] at ht
  refine ht.congr' ?_
  filter_upwards [hb.basic.scale.eventually_gt_atTop 1,
    (control hb hr).basic.scale.eventually_gt_atTop 1, held hb hr (D i)] with x hx hx' he
  have hp := (laplaceScale_pos (lam := (D i).lam) (theta := (D i).m) hx').ne'
  have hz : ratio (-(D i).lam) ((D i).m-1) (L x) (e x) ≠ 0 := by
    rw [he] at hp
    exact right_ne_zero_of_mul hp
  rw [inc, numerator_eq hx, numerator_eq hx', he, derivative, base]
  rw [mul_comm _ (ratio _ _ _ _), ← mul_div_assoc, mul_div_mul_left _ _ hz]
  ring


omit hiid hi hb hr

section Polynomial
variable (A : ∀ j, (D j).Atlas) (c : I → ℝ) (g : I → ℕ)

omit [IsProbabilityMeasure q] [Fintype I] in
private theorem power_rule {w : ℝ} (hw : 0 < w) (j : ℕ) :
    HasDerivAt (fun t : ℝ => t^j) (2 / w * ((j:ℝ)/2 * w^j)) w := by
  convert hasDerivAt_pow j w using 1
  cases j with
  | zero => simp
  | succ j =>
    rw [Nat.succ_sub_one, pow_succ]
    field_simp

omit [IsProbabilityMeasure q] in
theorem band_derivative (a ρ : ℝ) {w : ℝ} (hw : 0 < w) (z : ChartSpace A) :
    HasDerivAt (fun x => band A c g a x ρ z) (2 / w * euler A c g a w ρ 0 z) w := by
  unfold band euler
  simp only [Finset.mul_sum]
  refine HasDerivAt.fun_sum fun j _ => HasDerivAt.fun_sum fun r _ => ?_
  split_ifs
  · simpa only [sub_zero, mul_assoc] using (power_rule hw j).mul_const (entry A c g j r z)
  simp only [zero_mul, mul_zero]
  exact hasDerivAt_const _ _

omit [IsProbabilityMeasure q] in
theorem euler_eq (a ρ t : ℝ) {w : ℝ} (hw : 0 < w) (z : ChartSpace A) :
    euler A c g a w ρ t z =
      w / 2 * deriv (fun x => band A c g a x ρ z) w - t * band A c g a w ρ z := by
  rw [(band_derivative A c g a ρ hw z).deriv, ← mul_assoc,
    div_mul_div_cancel₀ two_ne_zero, div_self hw.ne', one_mul]
  simp only [euler, band, Finset.mul_sum, ← Finset.sum_sub_distrib, sub_zero, sub_mul]

end Polynomial

omit [MeasurableSpace Ω] in
/-- A decomposition valid at any temperature. The leading reference
is immaterial for this exact identity. -/
theorem mass_eq [Nonempty I] (hv : ∀ j, (D j).Valid Xs x) (i : I)
    (v u : I → ℝ) (y β : ℝ) :
    mass D Xs i v u y x 0 β =
      (Coexistence.read u (Coexistence.empirical D Xs (fun _ => β) (fun _ => v) x.1 x.2) - y) *
        Coexistence.total D Xs (fun _ => β) (fun z => β * (z.1 * (D i).fit Xs z))
          (fun _ => v) x := by
  let b (_ : ℕ × Ω) := β
  let H (z : ℕ × Ω) := β * (z.1 * (D i).fit Xs z)
  let d (_ : ℕ × Ω) := v
  have he (j : I) : Coexistence.weight D Xs b H d x j = component (D i) (D j) Xs x (v j) 0 β := by
    rw [Coexistence.weight, Coexistence.referenceWeight, factor, mul_assoc,
      mul_div_cancel₀ _ ((D j).population_pos _).ne', value, mul_sub]
  change _ = (Coexistence.read u (Coexistence.empirical D Xs b d x.1 x.2) - y) *
    Coexistence.total D Xs b H d x
  rw [sub_mul, Coexistence.read, Finset.sum_mul]
  simp only [Coexistence.empirical_eq hv b H d, mul_assoc,
    div_mul_cancel₀ _ (Coexistence.total_pos hv b H d).ne']
  rw [Coexistence.total, Finset.mul_sum, ← Finset.sum_sub_distrib]
  simp only [mass, sub_mul, he]

omit [MeasurableSpace Ω] in
theorem mass_zero [Nonempty I] (hv : ∀ j, (D j).Valid Xs x) (i : I)
    (v u : I → ℝ) (y β : ℝ) :
    mass D Xs i v u y x 0 β = 0 ↔
      Coexistence.read u (Coexistence.empirical D Xs (fun _ => β) (fun _ => v) x.1 x.2) = y := by
  rw [mass_eq hv, mul_eq_zero, or_iff_left (Coexistence.total_pos hv _ _ _).ne', sub_eq_zero]

end Rati.SLT.Phase.Basin.Mixed.Tilt

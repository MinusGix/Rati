/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.MixedPosterior

/-!
# Differentiating the leading logarithmic face by secants

A first-order expansion in probability of an empirical curve cannot
simply be differentiated. Here the joint pole expansion is available
to *every* log order. Take a small **relative** step in inverse
temperature, keep the common normalization fixed during the step and
evaluate the expansion to a higher order before dividing by the step.
Each surviving degree j acquires the multiplier j/2 − λ. The log
powers contribute only lower-order terms.

All statements are on the original data, including at adaptive
temperatures. No regularity of the temperature selection is required.
-/

noncomputable section
namespace Rati.SLT.Phase.Basin.Mixed.Tilt

open MeasureTheory ProbabilityTheory Filter Topology Real Set SingularLearningTheory Function
open Pricing

variable {Ω X I : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {b U : ℕ × Ω → ℝ} {a ρ σ : ℝ}

section Scalar

variable {α : Type*} {f : Filter α} {e L : α → ℝ}

/-- Ratio for a power times a power of the logarithm under a
relative change e. The old logarithm is L. -/
def ratio (p q L e : ℝ) :=
  (1 + e)^p * (1 + log (1 + e) / L)^q

private theorem diff (p : ℝ) (he : Tendsto e f (𝓝[>] 0)) :
    Tendsto (fun x => ((1 + e x)^p - 1) / e x) f (𝓝 p) := by
  have hd : HasDerivAt (fun x : ℝ => x ^ p) p 1 := by
    simpa using (hasDerivAt_id' (1 : ℝ)).rpow_const (p := p) (.inl one_ne_zero)
  simpa only [comp_def, smul_eq_mul, one_rpow, div_eq_inv_mul] using
    hd.tendsto_slope_zero_right.comp he

theorem slope (p q : ℝ) (he : Tendsto e f (𝓝[>] 0)) (hL : Tendsto L f atTop) :
    Tendsto (fun x => (ratio p q (L x) (e x) - 1) / e x) f (𝓝 p) := by
  let u x := log (1 + e x) / L x
  have hd : Tendsto (fun x => log (1 + e x) / e x) f (𝓝 1) := by
    simpa only [comp_def, smul_eq_mul, log_one, sub_zero, div_eq_inv_mul, one_div, inv_one] using
      (hasDerivAt_log one_ne_zero).tendsto_slope_zero_right.comp he
  have ht : Tendsto (fun x => 1 + e x) f (𝓝 1) := by
    simpa using (tendsto_nhdsWithin_iff.mp he).1.const_add 1
  have hu : Tendsto u f (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(ht.log one_ne_zero).div_atTop hL, ?_⟩
    filter_upwards [(tendsto_nhdsWithin_iff.mp he).2, hL.eventually_gt_atTop 0] with x hx h
    exact div_pos (log_pos (lt_add_of_pos_right 1 hx)) h
  have hh := (diff p he).add ((ht.rpow_const (p := p) (.inl one_ne_zero)).mul
    ((diff q hu).mul (hd.div_atTop hL)))
  rw [mul_zero, mul_zero, add_zero] at hh
  refine hh.congr' ?_
  filter_upwards [(tendsto_nhdsWithin_iff.mp hu).2] with x hx
  have hz : u x ≠ 0 := (show 0 < u x from hx).ne'
  change _ + (1 + e x)^p * (_ * _) = ((1 + e x)^p * (1 + u x)^q - 1) / e x
  rw [div_right_comm (log _), show log (1 + e x) / L x = u x from rfl,
    div_mul_div_cancel₀ hz]
  ring

theorem step_limit (p q : ℝ) (he : Tendsto e f (𝓝[>] 0)) (hL : Tendsto L f atTop) :
    Tendsto (fun x => ratio p q (L x) (e x)) f (𝓝 1) := by
  have hh := ((slope p q he hL).mul (tendsto_nhdsWithin_iff.mp he).1).add_const 1
  rw [mul_zero, zero_add] at hh
  refine hh.congr' ?_
  filter_upwards [(tendsto_nhdsWithin_iff.mp he).2] with x hx
  rw [div_mul_cancel₀ _ (show 0 < e x from hx).ne', sub_add_cancel]

end Scalar

/-- The step is one log order smaller than the targeted precision. -/
def step (b : ℕ × Ω → ℝ) (ρ : ℝ) (x : ℕ × Ω) := 1 / (logTime b x)^(ρ + 1)

def bump (b : ℕ × Ω → ℝ) (ρ : ℝ) (x : ℕ × Ω) := b x * (1 + step b ρ x)

local notation "L" => logTime b
local notation "e" => step b ρ
local notation "b₁" => bump b ρ
local notation "L₁" => logTime b₁
local notation "γ" => ρ + (ρ + 1)

variable (hb : LogControl P b a U) (hr : 0 < ρ)
include hb hr

theorem small : Tendsto e (inProbability P) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop
    ((tendsto_rpow_atTop (add_pos hr one_pos)).comp hb.top), ?_⟩
  filter_upwards [hb.top.eventually_gt_atTop 0] with x hx
  exact one_div_pos.mpr (rpow_pos_of_pos hx _)

omit hr in
theorem cost : Tendsto (fun x => (L x)^ρ * e x) (inProbability P) (𝓝 0) := by
  refine ((tendsto_const_nhds (x := (1:ℝ))).div_atTop hb.top).congr' ?_
  filter_upwards [hb.top.eventually_gt_atTop 0] with x hx
  rw [step, rpow_add hx, rpow_one]
  field_simp

theorem log_ratio :
    Tendsto (fun x => L₁ x / L x) (inProbability P) (𝓝 1) := by
  have ht := ((tendsto_nhdsWithin_iff.mp (small hb hr)).1.const_add (1:ℝ))
  rw [add_zero] at ht
  have hh := ((ht.log one_ne_zero).div_atTop hb.top).const_add 1
  rw [add_zero] at hh
  refine hh.congr' ?_
  filter_upwards [hb.basic.scale.eventually_gt_atTop 1, ht.eventually_const_lt one_pos]
    with x hx hx'
  unfold logTime
  rw [bump, ← mul_assoc, log_mul (zero_lt_one.trans hx).ne' hx'.ne', add_div,
    div_self (log_pos hx).ne']

theorem control : LogControl P b₁ a U := by
  have ht := ((tendsto_nhdsWithin_iff.mp (small hb hr)).1.const_add (1:ℝ))
  rw [add_zero] at ht
  have hh : MomentWindow (inProbability P) b₁ 1 := by
    refine MomentWindow.linear (by simpa only [zero_mul] using! hb.basic.zero.mul ht) ?_
    exact (hb.basic.scale.atTop_mul_pos one_pos ht).congr fun _ => mul_assoc _ _ _
  refine ⟨hb.order, hh, hb.tight, ?_⟩
  have hd := (ht.sqrt.mul ((log_ratio hb hr).rpow_const (p := a) (.inl one_ne_zero))).sub_const 1
  rw [sqrt_one, one_rpow, one_mul, sub_self] at hd
  have hk := (hb.actual.mul_vanishing hd).add hb.approx
  rw [zero_add] at hk
  refine hk.congr' ?_
  filter_upwards [hb.top.eventually_gt_atTop 0, hh.log_top.eventually_gt_atTop 0,
    hb.basic.pos] with x hx hx' hp
  rw [div_rpow hx'.le hx.le, bump, Real.sqrt_mul hp.le]
  field_simp
  ring


omit hb hr

/-- The old scale is kept fixed. The correction p+t lets us take a
derivative after removing one selected power. -/
def inc (p q t : ℝ) (b : ℕ × Ω → ℝ) (ρ : ℝ) (x : ℕ × Ω) (F G : ℝ) :=
  (logTime b x)^ρ * ((ratio p q (logTime b x) (step b ρ x) * G - F) / step b ρ x -
    (p+t) * F)

theorem log_shift {s t : ℝ} (hs : 1 < s) (ht : 0 < t) :
    log (s * t) = log s * (1 + log t / log s) := by
  rw [log_mul (zero_lt_one.trans hs).ne' ht.ne', mul_add, mul_one,
    mul_div_cancel₀ _ (log_pos hs).ne']

theorem laplace_ratio (lam m : ℝ) {s t : ℝ} (hs : 1 < s) (ht : 0 ≤ t) :
    laplaceScale lam m (s*(1+t)) = laplaceScale lam m s * ratio (-lam) (m-1) (log s) t := by
  have he := le_add_of_nonneg_right (a := (1:ℝ)) ht
  have hv := zero_lt_one.trans_le he
  have hd := add_nonneg zero_le_one (div_nonneg (log_nonneg he) (log_pos hs).le)
  rw [laplaceScale, laplaceScale, ratio, log_shift hs hv, mul_rpow (log_pos hs).le hd,
    mul_rpow (zero_lt_one.trans hs).le hv.le]
  ring

omit [MeasurableSpace Ω] in
private theorem move (p q : ℝ) (j r : ℕ) {x : ℕ × Ω}
    (hs : 1 < x.1 * b x) (ht : 0 < e x) :
    ratio p q (L x) (e x) * ((√(b₁ x))^j * (1/L₁ x)^r) =
      ratio (p + j/2) (q - r) (L x) (e x) * ((√(b x))^j * (1/L x)^r) := by
  have hp : 0 < b x := pos_of_mul_pos_right (zero_lt_one.trans hs) (Nat.cast_nonneg _)
  have he := lt_add_of_pos_right (1:ℝ) ht
  have hv := zero_lt_one.trans he
  have hd : 0 < 1 + log (1+e x) / L x :=
    add_pos one_pos (div_pos (log_pos he) (log_pos hs))
  have hl : L₁ x = L x * (1 + log (1 + e x) / L x) := by
    unfold logTime
    rw [bump, ← mul_assoc, log_shift hs hv]
  have hw : (1 + e x)^((j:ℝ)/2) = (√(1 + e x))^j := by
    rw [sqrt_eq_rpow, ← rpow_mul_natCast hv.le]
    congr 1
    ring
  rw [ratio, ratio, hl, bump, Real.sqrt_mul hp.le, mul_pow, rpow_add hv, hw,
    rpow_sub hd, rpow_natCast, div_pow, mul_pow, div_pow]
  ring

include hb hr

/-- The higher precision on the stepped sequence also holds using
the original logarithm. -/
theorem shifted_error {F : ℕ × Ω → ℝ}
    (ht : Tendsto (fun x => (L₁ x) ^ γ * F x) (inProbability P) (𝓝 0)) :
    Tendsto (fun x => (L x) ^ γ * F x) (inProbability P) (𝓝 0) := by
  have h' := (((log_ratio hb hr).inv₀ one_ne_zero).rpow_const
    (p := γ) (.inl (inv_ne_zero one_ne_zero))).mul ht
  rw [mul_zero] at h'
  refine h'.congr' ?_
  filter_upwards [hb.top.eventually_gt_atTop 0, (control hb hr).top.eventually_gt_atTop 0]
    with x hx hy
  rw [inv_div, div_rpow hx.le hy.le, ← mul_assoc, div_mul_cancel₀ _ (rpow_pos_of_pos hy _).ne']

theorem negligible (p q t : ℝ) {F G : ℕ × Ω → ℝ}
    (hf : Tendsto (fun x => (L x) ^ γ * F x) (inProbability P) (𝓝 0))
    (hg : Tendsto (fun x => (L₁ x) ^ γ * G x) (inProbability P) (𝓝 0)) :
    Tendsto (fun x => inc p q t b ρ x (F x) (G x)) (inProbability P) (𝓝 0) := by
  have ha := (step_limit p q (small hb hr) hb.top).mul (shifted_error hb hr hg)
  have hh := (ha.sub hf).sub ((hf.mul (tendsto_nhdsWithin_iff.mp (small hb hr)).1).const_mul
    (p+t))
  simp only [mul_zero, sub_zero] at hh
  refine hh.congr' ?_
  filter_upwards [hb.top.eventually_gt_atTop 0] with x hx
  rw [inc, rpow_add hx, step]
  field_simp


omit hb hr
variable [MeasurableSpace X] [Fintype I] {q : Measure X} [IsProbabilityMeasure q]
  {D : I → Basin q} {A : ∀ i, (D i).Atlas} {c : I → ℝ} {g : I → ℕ} {Xs : ℕ → Ω → X}
  {μ : Measure (ChartSpace A)} [IsProbabilityMeasure μ] (h : ChartLaw A Xs P μ)
  (hiid : IsIIDSample q Xs P)

/-- The action of (w/2) d/dw − t on the limiting polynomial. -/
def euler (A : ∀ i, (D i).Atlas) (c : I → ℝ) (g : I → ℕ) (a w ρ t : ℝ) (z : ChartSpace A) :=
  ∑ j ∈ Finset.range (depth a ρ + 1), ∑ r ∈ Finset.range (width D g),
    (j/2 - t) * ((if a * j + r = ρ then w^j else 0) * entry A c g j r z)

include h hiid hb hr

private theorem monomial (p m t : ℝ) (hc : Below A c g a ρ) (j r : ℕ) :
    Tendsto (fun x => inc p m t b ρ x
        ((√(b x))^j * (1/L x)^r * entry A c g j r (fields A Xs x.1 x.2))
        ((√(b₁ x))^j * (1/L₁ x)^r * entry A c g j r (fields A Xs x.1 x.2)) -
      (j/2 - t) * ((if a * j + r = ρ then U x ^ j else 0) * entry A c g j r (fields A Xs x.1 x.2)))
      (inProbability P) (𝓝 0) := by
  have ht := track_term h hiid hb hc j r
  have hz : Tight P (fun x => (if a * j + r = ρ then U x ^ j else 0) *
      entry A c g j r (fields A Xs x.1 x.2)) := by
    refine Tight.mul ?_ (Tight.of_law (Z := entry A c g j r)
      (h.map_regular hiid (regular_entry A c g j r)))
    split_ifs
    · exact hb.tight.pow j
    exact Tight.bounded (K := 0) (.of_forall fun _ => by simp)
  have hv := ((Tight.of_tendsto_zero ht).add hz).congr
    (S := fun x => (L x)^ρ * ((√(b x))^j * (1/L x)^r * entry A c g j r (fields A Xs x.1 x.2)))
    (.of_forall fun _ => sub_add_cancel _ _)
  have hs := (slope (p + j/2) (m-r) (small hb hr) hb.top).sub_const (p + j/2)
  rw [sub_self] at hs
  have hh := (hv.mul_vanishing hs).add (ht.const_mul (j/2 - t))
  rw [mul_zero, add_zero] at hh
  refine hh.congr' ?_
  filter_upwards [hb.basic.scale.eventually_gt_atTop 1, (tendsto_nhdsWithin_iff.mp
    (small hb hr)).2] with x hx he
  have he' : 0 < e x := he
  rw [inc, ← mul_assoc (ratio p m _ _), move p m j r hx he']
  ring

omit h hiid hb hr [IsProbabilityMeasure q] [MeasurableSpace Ω] in
private theorem enlarge (t w : ℝ) (ha : 0 < a) (hs : ρ ≤ σ) (z : ChartSpace A) :
    (∑ j ∈ Finset.range (depth a σ + 1), ∑ r ∈ Finset.range (width D g),
      (j/2 - t) * ((if a*j + r = ρ then w^j else 0) * entry A c g j r z)) =
      euler A c g a w ρ t z := by
  symm
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ
    (Nat.floor_mono (div_le_div_of_nonneg_right hs ha.le)))) ?_
  intro j _ hj
  refine Finset.sum_eq_zero fun r _ => ?_
  have he : a * j + r ≠ ρ := fun h => hj (contains a ρ ha h.le)
  rw [ite_eq_right he, zero_mul, mul_zero]

omit h hiid hb hr [Fintype I] [IsProbabilityMeasure q] [MeasurableSpace Ω] in
private theorem inc_sum {J : Type*} (s : Finset J) (p m t : ℝ) (x : ℕ × Ω) (f g : J → ℝ) :
    (∑ j ∈ s, inc p m t b ρ x (f j) (g j)) =
      inc p m t b ρ x (∑ j ∈ s, f j) (∑ j ∈ s, g j) := by
  simp only [inc, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div]

private theorem formal (p m t : ℝ) (hc : Below A c g a ρ) :
    Tendsto (fun x => inc p m t b ρ x
        (∑ i, c i * (1/L x)^(g i) * (A i).jointSeries (depth a γ)
          (fields A Xs x.1 x.2 i) (√(b x)) (1/L x))
        (∑ i, c i * (1/L₁ x)^(g i) * (A i).jointSeries (depth a γ)
          (fields A Xs x.1 x.2 i) (√(b₁ x)) (1/L₁ x)) -
        euler A c g a (U x) ρ t (fields A Xs x.1 x.2)) (inProbability P) (𝓝 0) := by
  have hh := tendsto_finsetSum (Finset.range (depth a γ + 1)) (fun j _ =>
    tendsto_finsetSum (Finset.range (width D g)) fun r _ => monomial hb hr h hiid p m t hc j r)
  simp only [Finset.sum_const_zero, Finset.sum_sub_distrib] at hh
  refine hh.congr fun x => ?_
  rw [joint, joint, enlarge t (U x) hb.order (show ρ ≤ γ from by linarith)]
  simp only [inc_sum]


omit h hiid hb hr

/-- Signed sum with the winner's fit and Laplace factor removed. -/
def numerator (D : I → Basin q) (Xs : ℕ → Ω → X) (b : ℕ × Ω → ℝ)
    (i : I) (v u : I → ℝ) (y : ℝ) (x : ℕ × Ω) :=
  ∑ j, (u j - y) * Coexistence.weight D Xs b (fitScale (D i) Xs b) (fun _ => v) x j

variable {i : I} {v u : I → ℝ} {y : ℝ} (hi : ∀ j, Ahead (D i) (D j))

local notation "W" => active D i v
local notation "G" => delay D i
local notation "C₀" => Coexistence.contrast W u y

include hiid hb hi

theorem expansion (A : ∀ j, (D j).Atlas) (σ : ℝ) :
    Tendsto (fun x => (L x)^σ * (numerator D Xs b i v u y x -
      ∑ j, C₀ j * (1/L x)^(G j) * (A j).jointSeries (depth a σ)
        (fields A Xs x.1 x.2 j) (√(b x)) (1/L x))) (inProbability P) (𝓝 0) := by
  have hp := Pricing.fixed hiid hb.basic i v hi σ
  have ha := hp.correction hiid hb.basic u y
  simp only [drift, Pi.zero_apply, zero_mul, mul_zero, Finset.sum_const_zero] at ha
  have ht := ha.add (series_error (A := A) hiid hb C₀ G σ)
  rw [zero_add] at ht
  refine ht.congr fun x => ?_
  simp only [adjustment, signed, numerator, ← Finset.sum_sub_distrib, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold Coexistence.contrast
  ring

include h hr

/-- Secant expansion with the winner's Laplace scale held fixed.
The parameters p,m allow any common power and logarithmic weight. -/
theorem secant (p m t : ℝ) (hc : Below A C₀ G a ρ) :
    Tendsto (fun x => inc p m t b ρ x (numerator D Xs b i v u y x)
        (numerator D Xs b₁ i v u y x) -
      euler A C₀ G a (U x) ρ t (fields A Xs x.1 x.2)) (inProbability P) (𝓝 0) := by
  have hn := negligible hb hr p m t (expansion hb hiid hi (v := v) (u := u) (y := y) A γ)
    (expansion (control hb hr) hiid hi (v := v) (u := u) (y := y) A γ)
  have hh := hn.add (formal hb hr h hiid p m t hc)
  rw [zero_add] at hh
  refine hh.congr fun x => ?_
  unfold inc
  ring

end Rati.SLT.Phase.Basin.Mixed.Tilt

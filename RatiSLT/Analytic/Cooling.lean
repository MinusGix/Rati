/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.LogCrossing

/-!
# The mixed expansion along arbitrary cooling schedules

Let u = √β and v = 1/log(nβ). Fix any a > 0. Use the time scale
T = 1/(u^(1/a)+v) and the fraction s = T u^(1/a). The normalized
variables u T^a = s^a and v T = 1-s always lie in the unit interval
for large effective times. This gives a single leading polynomial
on the entire interval, including its endpoints, without an assumed
ratio between the small parameters. Oscillating and data-dependent
schedules are allowed.

Under the lower-order cancellations at weight ρ, multiplication by
T^ρ retains exactly the terms of weight a j + r = ρ. For two terms
of degrees k and m with ak=m this becomes s^m J - (1-s)^m b. In
particular, k=2 and m=1 puts the transition at WBIC and covers both
sides of the window.
-/

noncomputable section
namespace Rati.SLT.Phase.Basin.Mixed.Cooling

open Filter Topology Real Set MeasureTheory ProbabilityTheory SingularLearningTheory Function
open Pricing

variable {Ω : Type*} {a ρ : ℝ} {b : ℕ × Ω → ℝ} {l : Filter (ℕ × Ω)} {x : ℕ × Ω}

def scale (a : ℝ) (b : ℕ × Ω → ℝ) (x : ℕ × Ω) :=
  ((√(b x))^(1/a) + 1/logTime b x)⁻¹

def share (a : ℝ) (b : ℕ × Ω → ℝ) (x : ℕ × Ω) :=
  (√(b x))^(1/a) * scale a b x

local notation "T" => scale a b
local notation "s" => share a b
local notation "L" => logTime b

theorem scale_pos (hb : 0 < b x) (ht : 0 < L x) (a : ℝ) : 0 < scale a b x := by
  unfold scale
  positivity

theorem complement (hb : 0 < b x) (ht : 0 < L x) (a : ℝ) :
    1 - share a b x = scale a b x / L x := by
  have hh : 0 < (√(b x))^(1/a) + 1/L x := by positivity
  unfold share scale
  rw [eq_comm, eq_sub_iff_add_eq, div_eq_mul_one_div (_ : ℝ) (L x),
    mul_comm (_ : ℝ) (1/L x), ← add_mul, add_comm, mul_inv_cancel₀ hh.ne']

theorem inside (hb : 0 < b x) (ht : 0 < L x) (a : ℝ) : share a b x ∈ Ioo (0 : ℝ) 1 :=
  ⟨mul_pos (rpow_pos_of_pos (sqrt_pos.mpr hb) _) (scale_pos hb ht a),
    sub_pos.mp ((complement hb ht a).symm ▸ div_pos (scale_pos hb ht a) ht)⟩

theorem weighted (ha : 0 < a) (hb : 0 < b x) (ht : 0 < L x) :
    (s x)^a = √(b x) * (T x)^a := by
  rw [share, mul_rpow (rpow_nonneg (sqrt_nonneg _) _) (scale_pos hb ht _).le,
    ← rpow_mul (sqrt_nonneg _), one_div, inv_mul_cancel₀ ha.ne', rpow_one]

theorem monomial (ha : 0 < a) (hb : 0 < b x) (ht : 0 < L x) (ρ : ℝ) (j r : ℕ) :
    (T x)^ρ * ((√(b x))^j * (1/L x)^r) =
      ((s x)^a)^j * (1 - s x)^r * (T x)^(ρ - (a*j+r)) := by
  have hp := scale_pos hb ht a
  rw [weighted ha hb ht, complement hb ht, mul_pow, div_pow (T x), ← rpow_mul_natCast hp.le,
    rpow_sub hp, rpow_add hp, rpow_natCast, one_div, inv_pow]
  field_simp

section Window

variable (ha : 0 < a) (hb : MomentWindow l b 1)

include ha hb

theorem top : Tendsto T l atTop := by
  have hu := hb.root.rpow_const (p := 1/a) (.inr (by positivity))
  have he := hu.add ((tendsto_const_nhds (x := (1:ℝ))).div_atTop hb.log_top)
  rw [zero_rpow (by positivity : (1:ℝ) / a ≠ 0), zero_add] at he
  refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨he, ?_⟩)
  filter_upwards [hb.pos, hb.log_top.eventually_gt_atTop 0] with x hx ht
  exact add_pos (rpow_pos_of_pos (sqrt_pos.mpr hx) _) (one_div_pos.mpr ht)

theorem negligible (j r : ℕ) (he : ρ < a * j + r) :
    Tendsto (fun x => (T x)^ρ * ((√(b x))^j * (1/L x)^r)) l (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ ((tendsto_rpow_neg_atTop (sub_pos.mpr he)).comp (top ha hb))
  · filter_upwards [hb.pos, hb.log_top.eventually_gt_atTop 0] with x hx ht
    have hp := scale_pos hx ht a
    positivity
  filter_upwards [hb.pos, hb.log_top.eventually_gt_atTop 0] with x hx ht
  rw [monomial ha hx ht, comp_apply, neg_sub]
  obtain ⟨h₁, h₂⟩ := inside hx ht a
  exact mul_le_of_le_one_left (rpow_pos_of_pos (scale_pos hx ht a) _).le
    ((mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (sub_nonneg.mpr h₂.le) (sub_le_self _ h₁.le))).trans
        (pow_le_one₀ (rpow_pos_of_pos h₁ _).le (rpow_le_one h₁.le h₂.le ha.le)))

theorem remainder {k : ℕ} (hr : 0 < ρ) (hk : ρ < a * (k + 1)) {δ : ℝ} (hd : 0 < δ) :
    Tendsto (fun x => (T x)^ρ * ((√(b x))^(k+1) + 1/(x.1*b x)^δ)) l (𝓝 0) := by
  have ht := negligible ha hb (ρ := ρ) (k+1) 0 (by simpa using hk)
  have hu : Tendsto (fun x => (T x)^ρ / (x.1*b x)^δ) l (𝓝 0) := by
    refine squeeze_zero' ?_ ?_
      ((isLittleO_log_rpow_rpow_atTop ρ hd).tendsto_div_nhds_zero.comp hb.scale)
    · filter_upwards [hb.pos, hb.log_top.eventually_gt_atTop 0] with x hx ht
      have hp := scale_pos hx ht a
      positivity
    filter_upwards [hb.pos, hb.log_top.eventually_gt_atTop 0] with x hx ht
    have he : T x ≤ L x := (div_le_one ht).mp (by
      rw [← complement hx ht]; exact sub_le_self _ (inside hx ht a).1.le)
    exact div_le_div_of_nonneg_right (rpow_le_rpow (scale_pos hx ht a).le he hr.le)
      (rpow_nonneg (by positivity) _)
  simpa only [pow_zero, mul_one, add_zero, mul_add, mul_one_div] using ht.add hu

/-- The difference between the effective clock and the ordinary
sample-size clock disappears for every positive power. -/
theorem clocks :
    Tendsto (fun x => (√(b x))^(1/a) * L x - (b x) ^ (1 / (2 * a)) * log x.1) l (𝓝 0) := by
  have hd : Tendsto b l (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨hb.zero, hb.pos⟩
  refine ((tendsto_log_mul_rpow_nhdsGT_zero (show 0 < 1/(2*a) by positivity)).comp hd).congr' ?_
  filter_upwards [hb.pos, hb.scale.eventually_gt_atTop 0] with x hx ht
  have hn := pos_of_mul_pos_left ht hx.le
  rw [comp_apply, logTime, log_mul hn.ne' hx.ne', sqrt_eq_rpow, ← rpow_mul hx.le,
    show (1 / 2 : ℝ) * (1 / a) = 1 / (2*a) by ring]
  ring

omit ha hb in
theorem fraction (hx : 0 < b x) (ht : 0 < L x) (a : ℝ) :
    share a b x = 1 - (1 + (√(b x))^(1/a) * L x)⁻¹ := by
  rw [eq_sub_iff_add_eq, add_comm, ← eq_sub_iff_add_eq, complement hx ht a, scale]
  have hp : 0 < (√(b x))^(1/a) := by positivity
  field_simp
  ring

theorem finite {w : ℝ} (hw : 0 ≤ w)
    (ht : Tendsto (fun x => (b x) ^ (1 / (2 * a)) * log x.1) l (𝓝 w)) :
    Tendsto s l (𝓝 (w / (1 + w))) := by
  have hh := (clocks ha hb).add ht
  simp only [sub_add_cancel, zero_add] at hh
  have he := ((hh.const_add 1).inv₀ (by positivity)).const_sub 1
  rw [show 1 - (1 + w)⁻¹ = w / (1 + w) by field_simp; ring] at he
  refine he.congr' ?_
  filter_upwards [hb.pos, hb.log_top.eventually_gt_atTop 0] with x hx hv
  exact (fraction hx hv a).symm

theorem infinite (ht : Tendsto (fun x => (b x) ^ (1 / (2 * a)) * log x.1) l atTop) :
    Tendsto s l (𝓝 1) := by
  have hh := (clocks ha hb).add_atTop ht
  simp only [sub_add_cancel] at hh
  have he := (tendsto_atTop_add_const_left _ 1 hh).inv_tendsto_atTop.const_sub 1
  rw [sub_zero] at he
  refine he.congr' ?_
  filter_upwards [hb.pos, hb.log_top.eventually_gt_atTop 0] with x hx hv
  exact (fraction hx hv a).symm

end Window

section Family

variable {X I : Type*} [MeasurableSpace X] [Fintype I] {q : Measure X}
  [IsProbabilityMeasure q] {D : I → Basin q} {A : ∀ i, (D i).Atlas}
  {Xs : ℕ → Ω → X} {c : I → ℝ} {g : I → ℕ}

/-- Relative contribution of all terms on one face of the Newton
polygon. Endpoints are included, even when all terms there are zero. -/
def face (A : ∀ i, (D i).Atlas) (c : I → ℝ) (g : I → ℕ) (a ρ u : ℝ)
    (z : ChartSpace A) :=
  ∑ j ∈ Finset.range (depth a ρ + 1), ∑ r ∈ Finset.range (width D g),
    (if a*j+r = ρ then (u^a)^j * (1-u)^r else 0) * entry A c g j r z

omit [IsProbabilityMeasure q] in
theorem regular_face (A : ∀ i, (D i).Atlas) (c : I → ℝ) (g : I → ℕ) (a ρ u : ℝ) :
    (chartCover A).Regular (face A c g a ρ u) :=
  fun n => continuousOn_finsetSum _ fun j _ => continuousOn_finsetSum _ fun r _ =>
    continuousOn_const.mul (regular_entry A c g j r n)

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : Measure (ChartSpace A)} [IsProbabilityMeasure μ]
  (h : ChartLaw A Xs P μ) (hiid : IsIIDSample q Xs P)
  (hb : MomentWindow (inProbability P) b 1) (ha : 0 < a) (hr : 0 < ρ)

include h hiid hb ha

private theorem single (hc : Below A c g a ρ) (j r : ℕ) :
    Tendsto (fun x => (T x)^ρ * ((√(b x))^j * (1/L x)^r *
      entry A c g j r (fields A Xs x.1 x.2)) -
      (if a*j+r = ρ then ((s x)^a)^j * (1-s x)^r else 0) *
        entry A c g j r (fields A Xs x.1 x.2)) (inProbability P) (𝓝 0) := by
  rcases lt_trichotomy (a * j + r) ρ with he | he | he
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [exact_entry h hiid (hc j r he)] with x hx
    rw [hx, mul_zero, mul_zero, mul_zero, sub_zero]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hb.pos, hb.log_top.eventually_gt_atTop 0] with x hx ht
    rw [← mul_assoc, monomial ha hx ht, ← he, sub_self, rpow_zero, mul_one,
      ite_eq_left rfl, sub_self]
  have hh : Tight P (fun x => entry A c g j r (fields A Xs x.1 x.2)) :=
    Tight.of_law (Z := entry A c g j r) (h.map_regular hiid (regular_entry A c g j r))
  refine (hh.mul_vanishing (negligible ha hb j r he)).congr ?_
  intro x
  rw [ite_eq_right he.ne', zero_mul, sub_zero]
  ring

omit ha hb in
theorem tight_face {U : ℕ × Ω → ℝ} (hu : ∀ᶠ x in inProbability P, U x ∈ Icc 0 1)
    (ha : 0 < a) (c : I → ℝ) (g : I → ℕ) (ρ : ℝ) :
    Tight P (fun x => face A c g a ρ (U x) (fields A Xs x.1 x.2)) := by
  unfold face
  refine tight_sum (Finset.range (depth a ρ + 1)) (fun j x => ∑ r ∈ Finset.range (width D g),
    (if a*j+r = ρ then ((U x)^a)^j * (1-U x)^r else 0) *
      entry A c g j r (fields A Xs x.1 x.2)) ?_
  intro j
  refine tight_sum (Finset.range (width D g)) (fun r x =>
    (if a*j+r = ρ then ((U x)^a)^j * (1-U x)^r else 0) *
      entry A c g j r (fields A Xs x.1 x.2)) ?_
  intro r
  refine Tight.mul ?_ (Tight.of_law (Z := entry A c g j r)
    (h.map_regular hiid (regular_entry A c g j r)))
  refine Tight.bounded (K := 1) ?_
  filter_upwards [hu] with x hx
  split_ifs
  · obtain ⟨h₁, h₂⟩ := hx
    have hh := sub_nonneg.mpr h₂
    rw [abs_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ hh (sub_le_self _ h₁))).trans
        (pow_le_one₀ (by positivity) (rpow_le_one h₁ h₂ ha.le))
  · simp

include hr

omit h in
private theorem taylor (A : ∀ i, (D i).Atlas) (c : I → ℝ) (g : I → ℕ) :
    Tendsto (fun x => (T x)^ρ * (signed D Xs b c g x -
      ∑ i, c i * (1/L x)^(g i) * (A i).jointSeries (depth a ρ)
        (fields A Xs x.1 x.2 i) (√(b x)) (1/L x))) (inProbability P) (𝓝 0) := by
  have hp : ∀ᶠ x in inProbability P, 0 ≤ (T x)^ρ :=
    ((top ha hb).eventually_gt_atTop 0).mono fun _ h => (rpow_pos_of_pos h _).le
  have ht (i : I) := ((A i).poles_scaled hiid hb hp (fun _ hd =>
    remainder ha hb hr (next a ρ ha) hd)).mul ((tendsto_const_nhds (x := c i)).mul
      ((tendsto_const_nhds (x := (1:ℝ))).div_atTop hb.log_top |>.pow (g i)))
  have hh := tendsto_finsetSum Finset.univ (fun i _ => ht i)
  simp only [zero_mul, Finset.sum_const_zero] at hh
  refine hh.congr' ?_
  filter_upwards [] with x
  rw [signed, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold fields
  ring

/-- One formula even if the leading term changes infinitely many
times as the sample size increases. -/
theorem track (hc : Below A c g a ρ) :
    Tendsto (fun x => (T x)^ρ * signed D Xs b c g x -
      face A c g a ρ (s x) (fields A Xs x.1 x.2)) (inProbability P) (𝓝 0) := by
  have ht := tendsto_finsetSum (Finset.range (depth a ρ + 1)) (fun j _ =>
    tendsto_finsetSum (Finset.range (width D g)) fun r _ => single h hiid hb ha hc j r)
  simp only [Finset.sum_const_zero, Finset.sum_sub_distrib, ← Finset.mul_sum] at ht
  have hh := (taylor hiid hb ha hr A c g).add ht
  rw [add_zero] at hh
  refine hh.congr' ?_
  filter_upwards [] with x
  rw [joint, mul_sub, face, sub_add_sub_cancel]

omit h hiid hb ha hr [IsProbabilityMeasure q] [IsProbabilityMeasure μ] in
theorem face_interior {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (z : ChartSpace A) :
    face A c g a ρ u z = (1-u)^ρ * band A c g a ((u/(1-u))^a) ρ z := by
  have hh := sub_pos.mpr hu.2
  unfold band
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  split_ifs with he
  · have hs : (1-u)^ρ = ((1-u)^a)^j * (1-u)^r := by
      rw [← he, rpow_add hh, rpow_mul_natCast hh.le, rpow_natCast]
    rw [hs, div_rpow hu.1.le hh.le, div_pow]
    field_simp
  · ring

omit hb ha hr in
theorem endpoints {k m : ℕ} (e : Axis.TwoTerms A c g a k m)
    {z : ChartSpace A} (hz : z ∈ (chartCover A).support μ) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    face A c g a m u z = u^m * entry A c g k 0 z - (1-u)^m * (-entry A c g 0 m 0) := by
  have hh := sub_pos.mpr hu.2
  rw [face_interior hu, e.formula h hiid hz, ← rpow_mul_natCast (div_pos hu.1 hh).le, e.tie,
    rpow_natCast, rpow_natCast, div_pow, mul_sub, ← mul_assoc,
    mul_div_cancel₀ _ (pow_ne_zero m hh.ne')]

variable [Nonempty I] {H : ℕ × Ω → ℝ} {d : ℕ × Ω → I → ℝ} {p δ u : I → ℝ} {y : ℝ}
  (hp : Pricing D Xs P b H d p g ρ δ)

open Coexistence (empirical total read)

def move (D : I → Basin q) (Xs : ℕ → Ω → X) (b : ℕ × Ω → ℝ)
    (d : ℕ × Ω → I → ℝ) (u : I → ℝ) (y a ρ : ℝ) (x : ℕ × Ω) :=
  (scale a b x)^ρ * (read u (empirical D Xs b d x.1 x.2) - y)

def effect (A : ∀ i, (D i).Atlas) (p : I → ℝ) (g : I → ℕ) (δ u : I → ℝ)
    (y a ρ t : ℝ) (z : ChartSpace A) :=
  (face A (Coexistence.contrast p u y) g a ρ t z + (1-t)^ρ * drift D δ u y) /
    ∑ i, anchor D p g i

omit h hiid hb ha hr [MeasurableSpace Ω] in
private theorem balance (hv : ∀ i, (D i).Valid Xs x)
    (hx : 0 < b x) (ht : 0 < L x) (H : ℕ × Ω → ℝ) (d : ℕ × Ω → I → ℝ) (p : I → ℝ)
    (g : I → ℕ) (u : I → ℝ) (y a ρ : ℝ) :
    move D Xs b d u y a ρ x * total D Xs b H d x =
      (scale a b x)^ρ * signed D Xs b (Coexistence.contrast p u y) g x +
        (1-share a b x)^ρ * adjustment D Xs b H d p g u y ρ x := by
  have he := congrArg ((1-share a b x)^ρ * ·) (accounting hv b H d p g u y ρ)
  have hv' : (1-share a b x)^ρ * (L x)^ρ = (scale a b x)^ρ := by
    rw [complement hx ht, div_rpow (scale_pos hx ht _).le ht.le,
      div_mul_cancel₀ _ (rpow_pos_of_pos ht _).ne']
  simpa only [move, change, mul_add, ← mul_assoc, hv'] using he

include hp

/-- The posterior expansion with a vanishing error on the same sample.
The relative price correction is interpolated with the delay terms. -/
theorem posterior_track (hc : Below A (Coexistence.contrast p u y) g a ρ) :
    Tendsto (fun x => move D Xs b d u y a ρ x -
      effect A p g δ u y a ρ (s x) (fields A Xs x.1 x.2)) (inProbability P) (𝓝 0) := by
  have hv : ∀ᶠ x in inProbability P, s x ∈ Icc (0 : ℝ) 1 := by
    filter_upwards [hb.pos, hb.log_top.eventually_gt_atTop 0] with x hx ht
    exact Ioo_subset_Icc_self (inside hx ht a)
  have hw : Tight P (fun x => (1 - s x)^ρ) := by
    refine Tight.bounded (K := 1) ?_
    filter_upwards [hv] with x hx
    rw [abs_of_nonneg (rpow_nonneg (sub_nonneg.mpr hx.2) _)]
    exact rpow_le_one (sub_nonneg.mpr hx.2) (sub_le_self _ hx.1) hr.le
  have hs := track h hiid hb ha hr hc
  have ht := hp.total_limit hiid hb hr
  have he := hp.correction hiid hb u y
  have hr' : Tight P (move D Xs b d u y a ρ) := by
    have h₁ := ((Tight.of_tendsto_zero hs).add
      (tight_face h hiid hv ha (Coexistence.contrast p u y) g ρ)).add (hw.mul (bounded he))
    refine (h₁.mul (bounded (ht.inv₀ hp.mass.ne'))).congr ?_
    filter_upwards [Coexistence.Balance.valid hiid D, hb.pos,
      hb.log_top.eventually_gt_atTop 0] with x hx hu hl
    rw [sub_add_cancel, ← balance hx hu hl H d p g u y a ρ,
      mul_inv_cancel_right₀ (Coexistence.total_pos hx b H d).ne']
  have hj := he.sub_const (drift D δ u y)
  have hz := ht.sub_const (∑ i, anchor D p g i)
  rw [sub_self] at hj hz
  have ht' := ((hs.add (hw.mul_vanishing hj)).sub (hr'.mul_vanishing hz)).div_const
    (∑ i, anchor D p g i)
  rw [add_zero, sub_zero, zero_div] at ht'
  refine ht'.congr' ?_
  filter_upwards [Coexistence.Balance.valid hiid D, hb.pos,
    hb.log_top.eventually_gt_atTop 0] with x hx hu hl
  rw [mul_sub, sub_add_sub_comm, ← balance hx hu hl H d p g u y a ρ, effect]
  have := hp.mass
  field_simp
  ring

omit h hiid hb ha hr hp [Nonempty I] in
theorem regular_effect (A : ∀ i, (D i).Atlas) (p : I → ℝ) (g : I → ℕ) (δ u : I → ℝ)
    (y a ρ t : ℝ) : (chartCover A).Regular (effect A p g δ u y a ρ t) :=
  fun n => ((regular_face _ _ _ _ _ _ n).add continuousOn_const).div_const _

variable {t : ℝ} (hs : Tendsto (share a b) (inProbability P) (𝓝 t))
include hs

omit hr hp [Nonempty I] hb in
theorem face_limit (c : I → ℝ) (g : I → ℕ) (ρ : ℝ) :
    Tendsto (fun x => face A c g a ρ (s x) (fields A Xs x.1 x.2) -
      face A c g a ρ t (fields A Xs x.1 x.2)) (inProbability P) (𝓝 0) := by
  have hv (j r : ℕ) :
      Tendsto (fun x => (if a*j+r = ρ then ((s x)^a)^j * (1-s x)^r else 0) -
        (if a*j+r = ρ then (t^a)^j * (1-t)^r else 0)) (inProbability P) (𝓝 0) := by
    split_ifs
    · have he := (((hs.rpow_const (.inr ha.le)).pow j).mul
        ((hs.const_sub 1).pow r)).sub_const ((t^a)^j * (1-t)^r)
      rwa [sub_self] at he
    simp
  have hh (j r : ℕ) : Tight P (fun x => entry A c g j r (fields A Xs x.1 x.2)) :=
    Tight.of_law (Z := entry A c g j r) (h.map_regular hiid (regular_entry A c g j r))
  have ht := tendsto_finsetSum (Finset.range (depth a ρ + 1)) (fun j _ =>
    tendsto_finsetSum (Finset.range (width D g)) fun r _ => (hh j r).mul_vanishing (hv j r))
  simp only [Finset.sum_const_zero] at ht
  refine ht.congr' (.of_forall fun x => ?_)
  simp only [face]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun r _ => by ring

theorem posterior_limit (hc : Below A (Coexistence.contrast p u y) g a ρ) :
    Tendsto (fun x => move D Xs b d u y a ρ x -
      effect A p g δ u y a ρ t (fields A Xs x.1 x.2)) (inProbability P) (𝓝 0) := by
  have hd := ((hs.const_sub 1).rpow_const (.inr hr.le)).sub_const ((1-t)^ρ)
  rw [sub_self] at hd
  have he := ((face_limit h hiid ha hs (Coexistence.contrast p u y) g ρ).add
    (hd.mul_const (drift D δ u y))).div_const (∑ i, anchor D p g i)
  rw [zero_mul, zero_add, zero_div] at he
  have ht := (posterior_track h hiid hb ha hr hp hc).add he
  rw [add_zero] at ht
  refine ht.congr' (.of_forall fun x => ?_)
  unfold effect
  ring

omit h hiid hb ha hr hp hs [IsProbabilityMeasure P] in
theorem measurable_scale (hm : ∀ n, AEMeasurable (fun ω => b (n, ω)) P) (a : ℝ) (n : ℕ) :
    AEMeasurable (fun ω => scale a b (n, ω)) P :=
  (((hm n).sqrt.pow_const (1 / a)).add
    (aemeasurable_const.div ((hm n).const_mul (n : ℝ)).log)).inv

/-- The law at any limiting fraction, including both ends of the
transition. Measurability is used for the distributional statement. -/
theorem posterior_law (hm : ∀ n, AEMeasurable (fun ω => b (n, ω)) P)
    (hd : ∀ i n, AEMeasurable (fun ω => d (n, ω) i) P)
    (hc : Below A (Coexistence.contrast p u y) g a ρ) :
    TendstoInDistribution (fun n ω => move D Xs b d u y a ρ (n, ω)) atTop
      (effect A p g δ u y a ρ t) (fun _ => P) μ :=
  tendstoInDistribution_of_tendstoInMeasure_sub _ _
    (h.map_regular hiid (regular_effect _ _ _ _ _ _ _ _ _))
    (tendsto_inProbability_iff.mp (posterior_limit h hiid hb ha hr hp hs hc))
    (fun n => ((measurable_scale hm a n).pow_const ρ).mul
      (((Coexistence.continuous_read u).measurable.comp_aemeasurable
        (Coexistence.Window.measurable hiid hm hd n)).sub_const y))

end Family

section Decision

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Y : Type*} [MeasurableSpace Y] {Q : Measure Y} [IsProbabilityMeasure Q]
  {Z : Y → ℝ} {G F : ℕ × Ω → ℝ}

/-- A sample-dependent approximation with no atom at the boundary
settles every convention for ties. Only the proxy needs measurability. -/
theorem decision (ht : TendstoInDistribution (fun n ω => G (n, ω)) atTop Z (fun _ => P) Q)
    (hz : ∀ᵐ z ∂Q, Z z ≠ 0)
    (he : Tendsto (fun x => F x - G x) (inProbability P) (𝓝 0))
    (E : ℕ → Set Ω) (hv : ∀ᶠ x in inProbability P,
      (0 < F x → x.2 ∈ E x.1) ∧ (x.2 ∈ E x.1 → 0 ≤ F x)) :
    Tendsto (fun n => P.real (E n)) atTop (𝓝 (Q.real {z | 0 < Z z})) := by
  have hn : Q.map Z (frontier (Ioi 0)) = 0 := by
    rw [frontier_Ioi, Measure.map_apply_of_aemeasurable ht.aemeasurable_limit
      (measurableSet_singleton _)]
    refine measure_mono_null ?_ (ae_iff.mp hz)
    exact fun _ hx h' => h' hx
  have hu := ht.continuous_comp (g := fun z : ℝ => |z|) continuous_abs
  have hd : ∀ᵐ z ∂Q, 0 < |Z z| := hz.mono fun _ hx => abs_pos.mpr hx
  have hi := Panel.inverse_tight (u := fun x => |G x|) hu hd
  have hp := (Panel.positive_law (u := fun x => |G x|) hu hd).1
  have he' := he.abs
  rw [abs_zero] at he'
  have hh := hi.mul_vanishing he'
  have ht' := Axis.event_limit ht measurableSet_Ioi hn
  have hZ : {z | 0 < Z z} = Z ⁻¹' Ioi 0 := rfl
  rw [hZ]
  refine Contact.probability_transfer (U := fun n => (fun ω => G (n, ω)) ⁻¹' Ioi 0) ?_ ht'
  filter_upwards [hp, hh.eventually_lt_const zero_lt_one, hv] with x hx ha hv'
  rw [← div_eq_inv_mul, div_lt_one hx] at ha
  change 0 < G x ↔ x.2 ∈ E x.1
  rcases (abs_pos.mp hx).lt_or_gt with hw | hw
  · rw [abs_of_neg hw, abs_lt] at ha
    exact iff_of_false hw.not_gt (fun hv => by linarith [hv'.2 hv])
  rw [abs_of_pos hw, abs_lt] at ha
  exact iff_of_true hw (hv'.1 (by linarith))

end Decision

section Fixed

variable {X I : Type*} [MeasurableSpace X] [Fintype I] [Nonempty I] {q : Measure X}
  [IsProbabilityMeasure q] {D : I → Basin q} {A : ∀ i, (D i).Atlas}
  [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Xs : ℕ → Ω → X}
  {μ : Measure (ChartSpace A)} [IsProbabilityMeasure μ] {i : I} {v u : I → ℝ}
  {k m : ℕ} {y t : ℝ} (h : ChartLaw A Xs P μ) (hiid : IsIIDSample q Xs P)
  (hb : MomentWindow (inProbability P) b 1) (hi : ∀ j, Ahead (D i) (D j))
  (e : Axis.TwoTerms A (Coexistence.contrast (active D i v) u y) (delay D i) a k m)

local notation "W" => active D i v
local notation "G₀" => delay D i
local notation "J" => entry A (Coexistence.contrast W u y) G₀ k 0
local notation "B" => -entry A (Coexistence.contrast W u y) G₀ 0 m 0
local notation "M" => (∑ j, anchor D W G₀ j)

include h hiid hb hi e

/-- The deterministic deficit and stochastic gain, on a common scale
that remains valid arbitrarily far from the transition. -/
theorem interpolation :
    Tendsto (fun x => move D Xs b (fun _ => v) u y a m x -
      ((s x)^m * J (fields A Xs x.1 x.2) - (1 - s x)^m * B) / M)
      (inProbability P) (𝓝 0) := by
  have hp := Pricing.fixed hiid hb i v hi m
  have ht := posterior_track h hiid hb e.order (Nat.cast_pos.mpr e.delay) hp e.below
  have hs := h.fields_mem hiid ((chartCover A).closed_support μ)
    ((chartCover A).support_ae (h.regular hiid))
  refine ht.congr' ?_
  filter_upwards [hb.pos, hb.log_top.eventually_gt_atTop 0, eventually_of_ae (p := fun x =>
    fields A Xs x.1 x.2 ∈ (chartCover A).support μ) (.of_forall hs)] with x hx hl hz
  rw [effect, endpoints h hiid e hz (inside hx hl a)]
  simp [drift]

omit hb hi [Nonempty I] in
theorem boundary_null (ht : t ∈ Icc (0 : ℝ) 1) (hn : t = 1 → ∀ᵐ z ∂μ, J z ≠ 0) :
    ∀ᵐ z ∂μ, t^m * J z - (1-t)^m * B ≠ 0 := by
  have hp := neg_pos.mpr e.deficit
  rcases ht.2.eq_or_lt with h₁ | h₁
  · simpa [h₁, zero_pow e.delay.ne'] using hn h₁
  have hd := mul_pos (pow_pos (sub_pos.mpr h₁) m) hp
  rcases ht.1.eq_or_lt with h₀ | h₀
  · rw [← h₀] at hd ⊢
    filter_upwards [] with z
    rw [zero_pow e.delay.ne', zero_mul, sub_ne_zero]
    exact hd.ne
  filter_upwards [e.atomless_at h hiid (div_pos hd (pow_pos h₀ m))] with z hz
  apply sub_ne_zero.mpr
  intro he
  exact hz ((eq_div_iff (pow_pos h₀ m).ne').mpr ((mul_comm _ _).trans he))

/-- The entire cooling phase diagram, including both exterior regimes.
If the stochastic term vanishes identically, only the endpoint where
the deterministic deficit disappears requires further analysis. -/
theorem threshold (hs : Tendsto s (inProbability P) (𝓝 t)) (ht : t ∈ Icc (0 : ℝ) 1)
    (hn : t = 1 → ∀ᵐ z ∂μ, J z ≠ 0) (E : ℕ → Set Ω)
    (hv : ∀ᶠ x in inProbability P,
      (y < Coexistence.read u (Coexistence.empirical D Xs b (fun _ => v) x.1 x.2) →
        x.2 ∈ E x.1) ∧
      (x.2 ∈ E x.1 → y ≤ Coexistence.read u
        (Coexistence.empirical D Xs b (fun _ => v) x.1 x.2))) :
    Tendsto (fun n => P.real (E n)) atTop (𝓝 (μ.real {z | (1-t)^m * B < t^m * J z})) := by
  let U (z : ChartSpace A) := t^m * J z - (1-t)^m * B
  have hu : (chartCover A).Regular U := fun n =>
    (continuousOn_const.mul (regular_entry _ _ _ _ _ n)).sub continuousOn_const
  have h₁ := (hs.pow m).sub_const (t^m)
  have h₂ := ((hs.const_sub 1).pow m).sub_const ((1-t)^m)
  rw [sub_self] at h₁ h₂
  have hj : Tight P (fun x => J (fields A Xs x.1 x.2)) :=
    Tight.of_law (Z := J) (h.map_regular hiid (regular_entry _ _ _ _ _))
  have hm := (Pricing.fixed hiid hb i v hi m).mass
  have he : Tendsto (fun x => M * move D Xs b (fun _ => v) u y a m x -
      U (fields A Xs x.1 x.2)) (inProbability P) (𝓝 0) := by
    have hh := (((interpolation h hiid hb hi e).const_mul M).add
      (hj.mul_vanishing h₁)).sub (h₂.mul_const B)
    rw [mul_zero, zero_add, zero_mul, sub_zero] at hh
    refine hh.congr' ?_
    filter_upwards [] with x
    rw [mul_sub, mul_div_cancel₀ _ hm.ne']
    unfold U
    ring
  have hz : ∀ᵐ z ∂μ, U z ≠ 0 := boundary_null h hiid e ht hn
  have hg := h.map_regular hiid hu
  have hh : {z | (1-t)^m * B < t^m * J z} = {z | 0 < U z} := by
    ext z
    simp only [mem_ofPred, U, sub_pos]
  rw [hh]
  refine decision (G := fun x => U (fields A Xs x.1 x.2)) hg hz he E ?_
  filter_upwards [hv, hb.pos, hb.log_top.eventually_gt_atTop 0] with x hx hp hl
  have hw := rpow_pos_of_pos (scale_pos hp hl a) (m : ℝ)
  simpa only [move, mul_pos_iff_of_pos_left hm, mul_pos_iff_of_pos_left hw, sub_pos,
    mul_nonneg_iff_of_pos_left hm, mul_nonneg_iff_of_pos_left hw, sub_nonneg] using hx

end Fixed

end Rati.SLT.Phase.Basin.Mixed.Cooling

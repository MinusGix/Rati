/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.Edge
import RatiSLT.Analytic.ThermalSlope

/-!
# Exact empirical threshold on a two-term face

At a two-term face, remove the smaller power before differentiating
the centered *evidence*. The upper coefficient orients the remaining
monomial. With probability tending to one the derivative keeps that
strict orientation throughout a compact positive interval. Hence
there is at most one actual posterior tie, and the centered reading
has the sign of a threshold there. No monotonicity of the raw
posterior is assumed.
-/

noncomputable section
namespace Rati.SLT.Phase.Basin.Mixed

open MeasureTheory ProbabilityTheory Filter Topology Real Set SingularLearningTheory Function
open Pricing

namespace Newton.Edge

/-- The observable is below its threshold, then above it, in the
orientation specified by s. A tie, if present, has nonzero slope. -/
structure Ordered (f : ℝ → ℝ) (s l r : ℝ) : Prop where
  strict : ∀ a ∈ Icc l r, ∀ b ∈ Icc l r, a < b → 0 ≤ s * f a → 0 < s * f b
  slope : ∀ a ∈ Icc l r, f a = 0 → 0 < s * deriv f a

section Deterministic
variable {f : ℝ → ℝ} {s l r w : ℝ}

theorem Ordered.lift {g h : ℝ → ℝ}
    (he : ∀ t, g t = f t * h t) (hp : ∀ t ∈ Icc l r, 0 < h t)
    (hh : ∀ t ∈ Icc l r, DifferentiableAt ℝ h t)
    (hg : ∀ t ∈ Icc l r, 0 < s * deriv g t) : Ordered f s l r := by
  have hd (a) (ha : a ∈ Icc l r) := differentiableAt_of_deriv_ne_zero
    (right_ne_zero_of_mul (hg a ha).ne')
  have hm : StrictMonoOn (fun t => s * g t) (Icc l r) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun t ht => (continuousAt_const.mul (hd t ht).continuousAt).continuousWithinAt) ?_
    intro t ht
    have ht' := interior_subset ht
    rw [((hd t ht').hasDerivAt.const_mul s).deriv]
    exact hg t ht'
  constructor
  · intro a ha b hb hab hp'
    have hl : s * g a < s * g b := hm ha hb hab
    rw [he a, he b, ← mul_assoc, ← mul_assoc] at hl
    exact pos_of_mul_pos_left ((mul_nonneg hp' (hp a ha).le).trans_lt hl) (hp b hb).le
  intro a ha hf
  have hv : f =ᶠ[𝓝 a] (fun t => g t / h t) := by
    filter_upwards [(hh a ha).continuousAt.eventually_ne (hp a ha).ne'] with t ht
    rw [he, mul_div_cancel_right₀ _ ht]
  rw [hv.deriv_eq, ((hd a ha).hasDerivAt.fun_div (hh a ha).hasDerivAt (hp a ha).ne').deriv,
    he, hf, zero_mul, zero_mul, sub_zero, ← mul_div_assoc, ← mul_assoc]
  exact div_pos (mul_pos (hg a ha) (hp a ha)) (pow_pos (hp a ha) 2)

theorem Ordered.above (ho : Ordered f s l r) {z : ℝ}
    (hz : z ∈ Icc l r) (hf : f z = 0) (hw : w ∈ Icc l r) :
    0 < s * f w ↔ z < w := by
  constructor
  · intro hp
    by_contra! h
    rcases h.eq_or_lt with h | h
    · simp [h, hf] at hp
    simpa [hf] using ho.strict w hw z hz h hp.le
  intro ht
  exact ho.strict z hz w hw ht (by rw [hf, mul_zero])

theorem Ordered.below (ho : Ordered f s l r) {z : ℝ}
    (hz : z ∈ Icc l r) (hf : f z = 0) (hw : w ∈ Icc l r) :
    s * f w < 0 ↔ w < z := by
  constructor
  · intro hp
    by_contra! h
    rcases h.eq_or_lt with h | h
    · simp [← h, hf] at hp
    exact hp.not_ge ((ho.above hz hf hw).mpr h).le
  intro ht
  by_contra! hn
  simpa [hf] using ho.strict w hw z hz ht hn

theorem Ordered.unique (ho : Ordered f s l r) {z : ℝ}
    (hz : z ∈ Icc l r) (hf : f z = 0) (hw : w ∈ Icc l r) (he : f w = 0) : w = z := by
  have h₁ := ho.above hz hf hw
  have h₂ := ho.below hz hf hw
  simp only [he, mul_zero, lt_self_iff_false, false_iff, not_lt] at h₁ h₂
  exact le_antisymm h₁ h₂

end Deterministic

variable {X I Ω : Type*} [MeasurableSpace X] [Fintype I] {q : Measure X}
  {D : I → Basin q} {A : ∀ i, (D i).Atlas} {c : I → ℝ} {g : I → ℕ}
  {a w l r : ℝ} {k d H m : ℕ} {x : ℕ × Ω}

theorem remove [IsProbabilityMeasure q] (edge : Edge A c g a k d)
    (he : face A c g a = {(k + d, H), (k, m)}) {z : ChartSpace A}
    (hz : ∀ j r, Vanishes A c g j r → entry A c g j r z = 0) (hw : 0 < w) :
    Tilt.euler A c g a w (order A c g a) (k/2) z =
    (d/2) * w^(k+d) * entry A c g (k+d) H z := by
  have hp (j : ℕ) : HasDerivAt (fun t : ℝ => t^j) ((j:ℝ) / w * w^j) w := by
    convert hasDerivAt_pow j w using 1
    cases j with
    | zero => simp
    | succ j =>
      rw [Nat.succ_sub_one, pow_succ]
      field_simp
  have ht := (hp k).fun_mul (((hp d).const_mul (entry A c g (k+d) H z)).add_const
    (entry A c g k m z))
  rw [Tilt.euler_eq _ _ _ _ _ _ hw, edge.formula he hz, show
    (fun s => band A c g a s (order A c g a) z) =
      (fun s => s^k * (entry A c g (k+d) H z * s^d + entry A c g k m z)) from
        funext (edge.formula he hz), ht.deriv, pow_add]
  field_simp
  ring

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [Fintype I] in
private theorem smaller {Y : ℕ × Ω → ℝ} {Ω' : Type*} [MeasurableSpace Ω']
    {Q : Measure Ω'} [IsProbabilityMeasure Q] {Z : Ω' → ℝ}
    (hh : TendstoInDistribution (fun n ω => Y (n, ω)) atTop Z (fun _ => P) Q)
    (hz : ∀ᵐ z ∂Q, Z z ≠ 0) {Δ : ℕ × Ω → ℝ} (ht : Tendsto Δ (inProbability P) (𝓝 0))
    {b : ℝ} (hb : 0 < b) :
    ∀ᶠ x in inProbability P, |Δ x| < b * |Y x| := by
  let ε x := |Δ x| + 1/(x.1:ℝ)
  have he : Tendsto ε (inProbability P) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hl := (tendsto_natCast_atTop_atTop (R := ℝ)).comp (horizon (P := P))
      simpa only [abs_zero, add_zero] using!
        ht.abs.add ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hl)
    filter_upwards [(horizon (P := P)).eventually_gt_atTop 0] with x hx
    have hp : 0 < x.1 := hx
    change 0 < |Δ x| + 1/(x.1:ℝ)
    positivity
  have hg : Tendsto (fun x => (ε x)⁻¹) (inProbability P) atTop :=
    tendsto_inv_nhdsGT_zero.comp he
  have hu := (Panel.amplifies_iff_law (u := fun x => |Y x|)
    (hh.continuous_comp (g := fun s : ℝ => |s|) continuous_abs)
    (hz.mono fun _ hx => abs_pos.mpr hx) (hg.eventually_ge_atTop 0)).mpr hg
  filter_upwards [hu.eventually_gt_atTop b⁻¹, (tendsto_nhdsWithin_iff.mp he).2] with x hx he'
  have hε : 0 < ε x := he'
  have hh' : |Δ x| ≤ ε x := le_add_of_nonneg_right (by positivity)
  refine hh'.trans_lt ?_
  field_simp at hx
  exact hx

variable [IsProbabilityMeasure q] {Xs : ℕ → Ω → X} {μ : Measure (ChartSpace A)}
  [IsProbabilityMeasure μ] (h : ChartLaw A Xs P μ) (hiid : IsIIDSample q Xs P)
include h hiid

private theorem empirical_zeros (c : I → ℝ) (g : I → ℕ) :
    ∀ᶠ x in inProbability P, ∀ j r, Vanishes A c g j r →
      entry A c g j r (fields A Xs x.1 x.2) = 0 := by
  refine eventually_of_ae (.of_forall fun n => ae_all_iff.mpr fun j =>
    ae_all_iff.mpr fun r => ?_)
  by_cases hv : Vanishes A c g j r
  · have ht := h.fields_mem hiid ((chartCover A).closed_preimage
      (regular_entry A c g j r) (isClosed_singleton (x := (0:ℝ))))
      ((vanishes_iff h hiid j r).mp hv) n
    exact ht.mono fun _ he _ => he
  exact .of_forall fun _ he => (hv he).elim

theorem diffuse (edge : Edge A c g a k d)
    (he : face A c g a = {(k + d, H), (k, m)}) :
    ∀ᵐ z ∂μ, entry A c g (k+d) H z ≠ 0 := by
  have hf : (k+d,H) ∈ face A c g a := by rw [he]; exact mem_insert _ _
  have hd : μ.map (entry A c g (k+d) H) ≪ volume := by
    rw [h.density_regular_iff hiid (regular_entry A c g (k+d) H) (analytic_entry A c g (k+d) H),
      entry_origin A c g (Nat.add_pos_right k edge.degree), ← vanishes_iff h hiid]
    exact hf.1
  have hm := (h.map_regular hiid (regular_entry A c g (k+d) H)).aemeasurable_limit
  have hh := hd (measure_singleton (0:ℝ))
  rw [Measure.map_apply_of_aemeasurable hm (measurableSet_singleton _)] at hh
  exact ae_iff.mpr (measure_mono_null (fun _ hz => not_not.mp hz) hh)

omit h
variable [Nonempty I] {i : I} {v u : I → ℝ} {y : ℝ}
  (hi : ∀ j, Ahead (D i) (D j))

local notation "W" => active D i v
local notation "G" => delay D i
local notation "C₀" => Coexistence.contrast W u y
local notation "ρ" => order A C₀ G a
local notation "S" => statistic D C₀ G (k+d) H Xs
local notation "τ" => -(Basin.lam (D i)) + (k:ℝ)/2
local notation "F" => fun (x : ℕ × Ω) (w : ℝ) => Axis.reading D Xs v u a x w - y

variable (edge : Edge A (Coexistence.contrast (active D i v) u y) (delay D i) a k d)
  (he : face A (Coexistence.contrast (active D i v) u y) (delay D i) a = {(k+d,H), (k,m)})

include hi edge he

omit [Nonempty I] in
/-- A finite-data statistic orients the derivative on the *whole*
interval. The derivative acts on the signed numerator, with the lower
power removed. -/
theorem derivative_sign (hl : 0 < l) (hlr : l ≤ r) :
    ∀ᶠ x in inProbability P, ∀ w ∈ Icc l r,
      0 < S x.1 x.2 * Tilt.derivative D Xs i v u y τ x (Axis.power a w x.1) := by
  obtain ⟨μ, _, h⟩ := chart_law A hiid
  refine Axis.uniform_of_adaptive (nonempty_Icc.mpr hlr) fun U hu => ?_
  let b := Axis.schedule a U
  have hb : LogControl P b a U := (Axis.ratio edge.scale hl hu).1
  have ht := Tilt.track hiid hi hb edge.order_pos h edge.first.below (k/2)
  have hd : 0 < (d:ℝ)/2 := half_pos (Nat.cast_pos.mpr edge.degree)
  have hz := smaller (Y := fun x => entry A C₀ G (k+d) H (fields A Xs x.1 x.2))
    (h.map_regular hiid (regular_entry A C₀ G (k+d) H)) (edge.diffuse h hiid he)
      ht (mul_pos hd (pow_pos hl (k+d)))
  have hc₀ : ∀ᶠ x in inProbability P, S x.1 x.2 =
      entry A C₀ G (k+d) H (fields A Xs x.1 x.2) :=
    eventually_of_ae (.of_forall fun n => (empirical_coefficients A hiid).mono fun _ he =>
      he n _ _ _ _)
  filter_upwards [hz, hb.basic.scale.eventually_gt_atTop 1, empirical_zeros h hiid C₀ G, hc₀]
    with x hx hp hx' hc
  rw [edge.remove he hx' (hl.trans_le (hu x).1)] at hx
  have hh := hx.trans_le (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hl.le (hu x).1 (k+d)) hd.le) (abs_nonneg _))
  have hd' := mul_pos hd (pow_pos (hl.trans_le (hu x).1) (k+d))
  have hf {U V C : ℝ} (hc : 0 < C) (ht : |U - C * V| < C * |V|) : 0 < V * U := by
    rcases lt_or_ge V 0 with hv | hv
    · rw [abs_of_neg hv] at ht
      exact mul_pos_of_neg_of_neg hv (by linarith [(abs_lt.mp ht).2])
    rw [abs_of_nonneg hv] at ht
    have hu' := (abs_lt.mp ht).1
    have hv' := hv.lt_of_ne (fun he => by rw [← he, mul_zero] at ht; exact (abs_nonneg _).not_gt ht)
    exact mul_pos hv' (by linarith)
  have h₁ := hf hd' hh
  have hs : 0 < Tilt.base (D i) b x := laplaceScale_pos hp
  have hl' : 0 < (logTime b x)^ρ := rpow_pos_of_pos (log_pos hp) _
  rw [mul_left_comm, ← mul_div_assoc, mul_pos_iff_of_pos_left hl', div_pos_iff_of_pos_right hs]
    at h₁
  rw [hc]
  exact h₁

omit hiid hi edge he

omit [MeasurableSpace Ω] [Fintype I] [Nonempty I] [IsProbabilityMeasure q] in
private theorem power_slope (a : ℝ) {n : ℕ} (hn : 1 < n) {w : ℝ} (hw : 0 < w) :
    0 < Axis.power a w n ∧ ∃ d > 0, HasDerivAt (fun t => Axis.power a t n) d w := by
  have hp := rpow_pos_of_pos (log_pos (show 1 < (n:ℝ) by exact_mod_cast hn)) a
  exact ⟨pow_pos (div_pos hw hp) 2, _, by positivity,
    ((hasDerivAt_id' w).div_const ((log n)^a)).pow 2⟩

def liftMass (D : I → Basin q) (Xs : ℕ → Ω → X) (i : I) (v u : I → ℝ) (y t a : ℝ)
    (x : ℕ × Ω) :=
  (fun z : ℝ => z^(-t) * Tilt.mass D Xs i v u y x 0 z) ∘ fun w => Axis.power a w x.1

omit [MeasurableSpace Ω] [IsProbabilityMeasure q] in
private theorem read_const (x : ℕ × Ω) (v u : I → ℝ) (a w : ℝ) :
    Axis.reading D Xs v u a x w =
      Coexistence.read u (Coexistence.empirical D Xs (fun _ => Axis.power a w x.1)
        (fun _ => v) x.1 x.2) := by
  unfold Axis.reading
  apply congrArg (Coexistence.read u)
  unfold Coexistence.empirical
  apply congrArg (fun β => (posterior (energies D β Xs (x.1, x.2) + v)).prob)
  rfl

omit [MeasurableSpace Ω] in
private theorem lift_eq (hv : ∀ j, (D j).Valid Xs x) (i : I) (v u : I → ℝ) (y t a : ℝ)
    (w : ℝ) :
    liftMass D Xs i v u y t a x w =
      (Axis.reading D Xs v u a x w - y) * liftMass D Xs i v 1 0 t a x w := by
  let b := Axis.power a w x.1
  have he : Coexistence.read 1
      (Coexistence.empirical D Xs (fun _ => b) (fun _ => v) x.1 x.2) = 1 := by
    simp only [Coexistence.read, Pi.one_apply, one_mul, Coexistence.empirical,
      (posterior _).sum_eq_one]
  rw [read_const]
  change b^(-t) * Tilt.mass D Xs i v u y x 0 b =
    (Coexistence.read u (Coexistence.empirical D Xs (fun _ => b) (fun _ => v) x.1 x.2) - y) *
    (b^(-t) * Tilt.mass D Xs i v 1 0 x 0 b)
  rw [Tilt.mass_eq hv, Tilt.mass_eq hv, he, sub_zero, one_mul, mul_left_comm]

omit [MeasurableSpace Ω] [IsProbabilityMeasure q] in
private theorem lift_pos (hv : ∀ j, (D j).Valid Xs x) (i : I) (v : I → ℝ) (t : ℝ)
    (hp : 0 < Axis.power a w x.1) :
    0 < liftMass D Xs i v 1 0 t a x w := by
  simp only [liftMass, comp_apply, Tilt.mass]
  refine mul_pos (rpow_pos_of_pos hp _) (Finset.sum_pos (fun j _ => ?_) Finset.univ_nonempty)
  rw [Pi.one_apply, Tilt.value, sub_zero, one_mul]
  exact mul_pos (exp_pos _) ((hv j).positive _)

omit [MeasurableSpace Ω] [IsProbabilityMeasure q] [Nonempty I] in
private theorem lift_derivative (hv : ∀ j, (D j).Valid Xs x) (i : I) (v u : I → ℝ) (y t : ℝ)
    (hp : 0 < Axis.power a w x.1) {d : ℝ}
    (hs : HasDerivAt (fun s => Axis.power a s x.1) d w) :
    HasDerivAt (liftMass D Xs i v u y t a x)
      ((Axis.power a w x.1)^(-t-1) * Tilt.derivative D Xs i v u y t x (Axis.power a w x.1) * d)
        w := by
  unfold liftMass
  exact (Tilt.derivative_eq hv i v u y t hp).comp_of_eq w hs rfl

omit [MeasurableSpace Ω] in
private theorem increasing (hv : ∀ j, (D j).Valid Xs x) (hn : 1 < x.1)
    (hl : 0 < l) (i : I) {s t : ℝ}
    (hh : ∀ w ∈ Icc l r,
      0 < s * Tilt.derivative D Xs i v u y t x (Axis.power a w x.1)) :
    Ordered (F x) s l r := by
  refine Ordered.lift (lift_eq hv i v u y t a) ?_ ?_ ?_
  · exact fun w hw => lift_pos hv i v t (power_slope a hn (hl.trans_le hw.1)).1
  · intro w hw
    obtain ⟨hp, d, _, hd⟩ := power_slope a hn (hl.trans_le hw.1)
    exact (lift_derivative hv i v 1 0 t hp hd).differentiableAt
  intro w hw
  obtain ⟨hp, d, hd, hs⟩ := power_slope a hn (hl.trans_le hw.1)
  rw [(lift_derivative hv i v u y t hp hs).deriv, ← mul_assoc, mul_left_comm s]
  exact mul_pos (mul_pos (rpow_pos_of_pos hp _) (hh w hw)) hd

include hiid hi edge he

/-- One actual sharp threshold with its orientation read from
the original observations. -/
theorem ordered (hl : 0 < l) (hlr : l ≤ r) :
    ∀ᶠ x in inProbability P, Ordered (F x) (S x.1 x.2) l r := by
  filter_upwards [edge.derivative_sign hiid hi he hl hlr, Coexistence.Balance.valid hiid D,
    (horizon (P := P)).eventually_gt_atTop 1] with x hx hv hn
  exact increasing hv hn hl i hx

omit he in
/-- The endpoint test actually recovers the exact root count, zero
or one, with probability tending to one. -/
theorem unique_iff (hl : 0 < l) (hlr : l ≤ r) :
    ∀ᶠ x in inProbability P,
      (∃! w, w ∈ Icc l r ∧ Axis.reading D Xs v u a x w = y) ↔ F x l * F x r < 0 := by
  obtain ⟨H, m, he⟩ := edge.pair
  filter_upwards [edge.ordered hiid hi he hl hlr, edge.endpoints hiid hi hl hlr]
    with x ho hx
  rw [← hx]
  refine ⟨fun ⟨z, hz, _⟩ => ⟨z, hz⟩, ?_⟩
  rintro ⟨z,hz,hf⟩
  exact ⟨z, ⟨hz,hf⟩, fun w hw => ho.unique hz (sub_eq_zero.mpr hf) hw.1 (sub_eq_zero.mpr hw.2)⟩

omit he in
/-- With high probability any tie is interior, unique and simple,
with strict signs on the two sides. -/
theorem threshold (hl : 0 < l) (hlr : l ≤ r) :
    ∀ᶠ x in inProbability P, ∀ w ∈ Icc l r, Axis.reading D Xs v u a x w = y →
      w ∈ Ioo l r ∧ deriv (Axis.reading D Xs v u a x) w ≠ 0 ∧
      ∀ z ∈ Icc l r, (Axis.reading D Xs v u a x z = y ↔ z = w) ∧
        (0 < F x l * F x z ↔ z < w) ∧ (0 < F x r * F x z ↔ w < z) := by
  obtain ⟨H, m, he⟩ := edge.pair
  filter_upwards [edge.ordered hiid hi he hl hlr, edge.endpoints hiid hi hl hlr]
    with x ho hx w hw hf
  have hb := hx.mp ⟨w,hw,hf⟩
  have hlw : l < w := hw.1.lt_of_ne fun h =>
    left_ne_zero_of_mul hb.ne (h.symm ▸ sub_eq_zero.mpr hf)
  have hwr : w < r := hw.2.lt_of_ne fun h =>
    right_ne_zero_of_mul hb.ne (h ▸ sub_eq_zero.mpr hf)
  have hw' : F x w = 0 := sub_eq_zero.mpr hf
  have hs := ho.slope w hw hw'
  have hd := right_ne_zero_of_mul hs.ne'
  change deriv (fun z => Axis.reading D Xs v u a x z - y) w ≠ 0 at hd
  rw [deriv_sub_const] at hd
  refine ⟨⟨hlw, hwr⟩, hd, fun z hz => ⟨?_, ?_, ?_⟩⟩
  · exact ⟨fun h => ho.unique hw hw' hz (sub_eq_zero.mpr h), by rintro rfl; exact hf⟩
  · have ht := (ho.below hw hw' (left_mem_Icc.mpr hlr)).mpr hlw
    rw [← ho.below hw hw' hz]
    have hm := mul_self_pos.mpr (left_ne_zero_of_mul hs.ne')
    rw [← mul_pos_iff_of_pos_left hm, mul_mul_mul_comm, mul_pos_iff]
    simp only [ht, not_lt.mpr ht.le, false_and, true_and, false_or]
  have ht := (ho.above hw hw' (right_mem_Icc.mpr hlr)).mpr hwr
  rw [← ho.above hw hw' hz]
  have hm := mul_self_pos.mpr (left_ne_zero_of_mul hs.ne')
  rw [← mul_pos_iff_of_pos_left hm, mul_mul_mul_comm, mul_pos_iff_of_pos_left ht]


/-- The closed interval contains a single simple root, in its interior. -/
def Simple (f : ℝ → ℝ) (l r y : ℝ) : Prop :=
  ∃ w ∈ Ioo l r, f w = y ∧ deriv f w ≠ 0 ∧ ∀ z ∈ Icc l r, f z = y → z = w

omit he in
theorem simple_iff (hl : 0 < l) (hlr : l ≤ r) :
    ∀ᶠ x in inProbability P, Simple (Axis.reading D Xs v u a x) l r y ↔
      ∃ w ∈ Icc l r, Axis.reading D Xs v u a x w = y := by
  filter_upwards [edge.threshold hiid hi hl hlr] with x hx
  constructor
  · rintro ⟨w,hw,hf,_⟩
    exact ⟨w,Ioo_subset_Icc_self hw,hf⟩
  rintro ⟨w,hw,hf⟩
  obtain ⟨hw',hd,hu⟩ := hx w hw hf
  exact ⟨w,hw',hf,hd,fun z hz => (hu z hz).1.mp⟩

include h in
omit he in
/-- The probability assigned to hitting the threshold is exhausted
by samples with exactly one simple crossing. -/
theorem simple_law (hl : 0 < l) (hlr : l ≤ r) :
    Tendsto (fun n => P.real {ω | Simple (Axis.reading D Xs v u a (n, ω)) l r y})
      atTop (𝓝 (μ.real {z | band A C₀ G a l ρ z * band A C₀ G a r ρ z < 0})) := by
  refine Contact.probability_transfer ?_ (edge.tie_law hiid hi h hl hlr)
  exact (edge.simple_iff hiid hi hl hlr).mono fun _ he => he.symm

end Newton.Edge

end Rati.SLT.Phase.Basin.Mixed

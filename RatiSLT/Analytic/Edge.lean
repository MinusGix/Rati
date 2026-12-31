/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.PoleTransport

/-!
# Locating the empirical ties on an exposed edge

If exactly two Taylor degrees k and k+d minimize the signed order,
the limiting path divided by w ^ k is affine in w ^ d. Two readings
therefore determine its zero. The empirical path need not be affine,
monotone, or even have a unique zero. Nevertheless, with probability
tending to one, the endpoint comparison detects *all* its ties on a
fixed compact positive interval, and the secant estimate locates all
of them to vanishing error. The readings may have additive errors
that are negligible relative to the order of the edge.

The proof uses the functional law, compactness of the multiplier
interval and the absence of a limiting endpoint atom. It needs no
assumption of independence of the two coefficients or of the errors.
-/

noncomputable section
namespace Rati.SLT.Phase.Basin.Mixed

open MeasureTheory ProbabilityTheory Filter Topology Real Set SingularLearningTheory Function
open Pricing

namespace Secant

variable {l r ε x y : ℝ} {k d : ℕ} {f : ℝ → ℝ}

/-- Divide out the lower degree and take the difference of the two readings. -/
def gap (k : ℕ) (l r x y : ℝ) := x / l ^ k - y / r ^ k

def intercept (k d : ℕ) (l r x y : ℝ) := x / l ^ k * r ^ d - y / r ^ k * l ^ d

/-- Predicted location in the power coordinate. Both inputs are
centered at the decision threshold. A common scale cancels. -/
def estimate (k d : ℕ) (l r x y : ℝ) := intercept k d l r x y / gap k l r x y

structure Accurate (f : ℝ → ℝ) (k d : ℕ) (l r x y ε : ℝ) : Prop where
  left : 0 < f l * x
  right : 0 < f r * y
  root : ∀ w ∈ Icc l r, f w = 0 →
    x * y < 0 ∧ |w ^ d - estimate k d l r x y| < ε

/-- An observed bracket forces a strict crossing in the open interval. -/
theorem Accurate.crossing (h : Accurate f k d l r x y ε) (hf : ContinuousOn f (Icc l r))
    (hlr : l ≤ r) (hs : x * y < 0) : ∃ w ∈ Ioo l r, f w = 0 := by
  have hp := mul_pos h.left h.right
  rw [mul_mul_mul_comm] at hp
  have hn := neg_of_mul_pos_left hp hs.le
  rcases mul_neg_iff.mp hn with h | h
  · exact intermediate_value_Ioo' hlr hf ⟨h.2, h.1⟩
  exact intermediate_value_Ioo hlr hf ⟨h.1,h.2⟩

theorem Accurate.detect (h : Accurate f k d l r x y ε) (hf : ContinuousOn f (Icc l r))
    (hlr : l ≤ r) : (∃ w ∈ Icc l r, f w = 0) ↔ x * y < 0 := by
  refine ⟨fun ⟨w,hw,he⟩ => (h.root w hw he).1, fun hs => ?_⟩
  obtain ⟨w,hw,he⟩ := h.crossing hf hlr hs
  exact ⟨w, Ioo_subset_Icc_self hw, he⟩

theorem Accurate.cluster (h : Accurate f k d l r x y ε) {s t : ℝ}
    (hs : s ∈ Icc l r) (ht : t ∈ Icc l r) (hz : f s = 0) (hz' : f t = 0) :
    |s ^ d - t ^ d| < 2 * ε := by
  rw [two_mul]
  exact (abs_sub_le _ (estimate k d l r x y) _).trans_lt
    (add_lt_add (h.root s hs hz).2 ((abs_sub_comm ..).trans_lt (h.root t ht hz').2))

/-- Endpoint errors are added in the rescaled units of the path. -/
abbrev Panel (l r : ℝ) := C(↥(Icc l r), ℝ) × ℝ × ℝ

def start (hlr : l ≤ r) (p : Panel l r) :=
  p.1 ⟨l, left_mem_Icc.mpr hlr⟩ + p.2.1

def finish (hlr : l ≤ r) (p : Panel l r) :=
  p.1 ⟨r, right_mem_Icc.mpr hlr⟩ + p.2.2

def badRoot (hlr : l ≤ r) (k d : ℕ) (ε : ℝ) : Set (Panel l r × ↥(Icc l r)) :=
  {p | let x := start hlr p.1
       let y := finish hlr p.1
       p.1.1 p.2 = 0 ∧ (0 ≤ x * y ∨
         ε * |gap k l r x y| ≤ |p.2.val ^ d * gap k l r x y - intercept k d l r x y|)}

/-- Cross multiplication handles a possible zero denominator and keeps
the full exceptional set closed. -/
def bad (hlr : l ≤ r) (k d : ℕ) (ε : ℝ) : Set (Panel l r) :=
  {p | p.1 ⟨l, left_mem_Icc.mpr hlr⟩ * start hlr p ≤ 0} ∪
    {p | p.1 ⟨r, right_mem_Icc.mpr hlr⟩ * finish hlr p ≤ 0} ∪
    Prod.fst '' badRoot hlr k d ε

theorem closed (hlr : l ≤ r) (k d : ℕ) (ε : ℝ) : IsClosed (bad hlr k d ε) := by
  have hl : Continuous (start hlr) := by unfold start; fun_prop
  have hr : Continuous (finish hlr) := by unfold finish; fun_prop
  have hc : IsClosed (badRoot hlr k d ε) := by
    simp only [badRoot, gap, intercept, ofPred_and, ofPred_or]
    refine IsClosed.inter (isClosed_eq ?_ continuous_const)
      (IsClosed.union (isClosed_le continuous_const ?_) (isClosed_le ?_ ?_)) <;> fun_prop
  unfold bad
  refine IsClosed.union (IsClosed.union (isClosed_le ?_ continuous_const)
    (isClosed_le ?_ continuous_const)) (isClosedMap_fst_of_compactSpace _ hc) <;> fun_prop

private theorem read {F : C(↥(Icc l r), ℝ)} {hlr : l ≤ r} {a : ℝ} (ha : 0 < a)
    (he : ∀ w, F w = a * f w)
    (h : (F, a * (x - f l), a * (y - f r)) ∉ bad hlr k d ε) :
    Accurate f k d l r x y ε := by
  let p := (F, a * (x - f l), a * (y - f r))
  have hx : start hlr p = a * x := by simp only [start, p, he]; ring
  have hy : finish hlr p = a * y := by simp only [finish, p, he]; ring
  have hp : 0 < a * a := mul_pos ha ha
  constructor
  · have hh : 0 < F ⟨l, left_mem_Icc.mpr hlr⟩ * start hlr p :=
      lt_of_not_ge fun he => h (Or.inl (Or.inl he))
    rwa [he, hx, mul_mul_mul_comm, mul_pos_iff_of_pos_left hp] at hh
  · have hh : 0 < F ⟨r, right_mem_Icc.mpr hlr⟩ * finish hlr p :=
      lt_of_not_ge fun he => h (Or.inl (Or.inr he))
    rwa [he, hy, mul_mul_mul_comm, mul_pos_iff_of_pos_left hp] at hh
  intro w hw hz
  have hf : F ⟨w,hw⟩ = 0 := by rw [he]; exact mul_eq_zero.mpr (Or.inr hz)
  have hg : gap k l r (a*x) (a*y) = a * gap k l r x y := by unfold gap; ring
  have hi : intercept k d l r (a*x) (a*y) = a * intercept k d l r x y := by
    unfold intercept
    ring
  have h₀ : (p, (⟨w,hw⟩ : Icc l r)) ∉ badRoot hlr k d ε :=
    fun hh => h (Or.inr ⟨_, hh, rfl⟩)
  simp only [badRoot, mem_ofPred_eq, hx, hy, hg, hi, not_and, not_or, not_le] at h₀
  obtain ⟨h₁,h₂⟩ := h₀ hf
  rw [mul_mul_mul_comm] at h₁
  refine ⟨neg_of_mul_neg_right h₁ hp.le, ?_⟩
  rw [mul_left_comm, ← mul_sub, abs_mul, abs_mul a, abs_of_pos ha, mul_left_comm ε,
    mul_lt_mul_iff_right₀ ha] at h₂
  have hn : gap k l r x y ≠ 0 := by
    intro h'
    rw [h', abs_zero, mul_zero ε] at h₂
    exact (abs_nonneg _).not_gt h₂
  rw [estimate, ← mul_div_cancel_right₀ (w ^ d) hn, ← sub_div, abs_div,
    div_lt_iff₀ (abs_pos.mpr hn)]
  exact h₂

private theorem exact_root {a b w : ℝ} (hl : 0 < l) (hlw : l < w) (hwr : w < r)
    (hd : 0 < d) (hε : 0 < ε) (hx : x / l ^ k = a * l ^ d + b)
    (hy : y / r ^ k = a * r ^ d + b)
    (hx' : x ≠ 0) (hz : a * w ^ d + b = 0) :
    x * y < 0 ∧ |w ^ d * gap k l r x y - intercept k d l r x y| < ε * |gap k l r x y| := by
  have hr := hl.trans (hlw.trans hwr)
  have hs := pow_lt_pow_left₀ hlw hl.le hd.ne'
  have ht := pow_lt_pow_left₀ hwr (hl.trans hlw).le hd.ne'
  have hu : x = l ^ k * a * (l ^ d - w ^ d) := by
    rw [eq_sub_iff_add_eq.mpr (show b + a*w ^ d = 0 by linarith)] at hx
    rw [(div_eq_iff (pow_pos hl k).ne').mp hx]
    ring
  have hv : y = r ^ k * a * (r ^ d - w ^ d) := by
    rw [(div_eq_iff (pow_pos hr k).ne').mp hy]
    linear_combination (r ^ k) * hz
  have ha : a ≠ 0 := fun h => hx' (by simp [hu,h])
  constructor
  · rw [hu,hv, mul_mul_mul_comm, mul_mul_mul_comm (l ^ k)]
    exact mul_neg_of_pos_of_neg (mul_pos (mul_pos (pow_pos hl _) (pow_pos hr _))
      (mul_self_pos.mpr ha)) (mul_neg_of_neg_of_pos (sub_neg.mpr hs) (sub_pos.mpr ht))
  have hne : gap k l r x y ≠ 0 := by
    rw [gap, hx, hy, add_sub_add_right_eq_sub, ← mul_sub]
    exact mul_ne_zero ha (sub_ne_zero.mpr (hs.trans ht).ne)
  have he : w ^ d * gap k l r x y - intercept k d l r x y = 0 := by
    rw [gap, intercept, hx, hy]
    linear_combination (l ^ d - r ^ d) * hz
  rw [he, abs_zero]
  exact mul_pos hε (abs_pos.mpr hne)

private theorem exact_path {F : C(↥(Icc l r), ℝ)} {a b : ℝ} (hl : 0 < l)
    (hlr : l ≤ r) (hd : 0 < d) (hε : 0 < ε)
    (he : ∀ w, F w = w.val ^ k * (a * w.val ^ d + b))
    (hx : F ⟨l, left_mem_Icc.mpr hlr⟩ ≠ 0) (hy : F ⟨r, right_mem_Icc.mpr hlr⟩ ≠ 0) :
    (F, 0, 0) ∉ bad hlr k d ε := by
  let L : Icc l r := ⟨l, left_mem_Icc.mpr hlr⟩
  let R : Icc l r := ⟨r, right_mem_Icc.mpr hlr⟩
  rintro ((hx' | hy') | ⟨⟨p, w⟩, hw, h⟩)
  · exact (mul_self_pos.mpr hx).not_ge (by simpa [start] using hx')
  · exact (mul_self_pos.mpr hy).not_ge (by simpa [finish] using hy')
  change p = _ at h
  subst p
  simp only [badRoot, mem_ofPred_eq, start, finish, add_zero] at hw
  have hlw := lt_of_le_of_ne w.property.1 fun h =>
    hx ((congrArg F (show L = w from Subtype.ext h)).trans hw.1)
  have hwr := lt_of_le_of_ne w.property.2 fun h =>
    hy ((congrArg F (show R = w from Subtype.ext h.symm)).trans hw.1)
  have hE (s : Icc l r) : F s / s.val ^ k = a * s.val ^ d + b := by
    rw [he, mul_div_cancel_left₀ _ (pow_pos (hl.trans_le s.property.1) k).ne']
  have hz := (mul_eq_zero.mp ((he w).symm.trans hw.1)).resolve_left (pow_pos (hl.trans hlw) k).ne'
  obtain ⟨h₁,h₂⟩ := exact_root hl hlw hwr hd hε (hE L) (hE R) hx hz
  exact hw.2.elim h₁.not_ge h₂.not_ge

section Transfer

variable {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
  {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure Z} [IsProbabilityMeasure μ]

/-- Endpoints need only be accurate to little-oh of the natural
fluctuation scale. The true path between them need not be sampled. -/
theorem transfer {F : ℕ → Ω → C(↥(Icc l r), ℝ)} {G : Z → C(↥(Icc l r), ℝ)}
    {H : ℕ × Ω → ℝ → ℝ} {b X Y : ℕ × Ω → ℝ} (hl : 0 < l) (hlr : l ≤ r)
    (hd : 0 < d) (hε : 0 < ε) (ht : TendstoInDistribution F atTop G (fun _ => P) μ)
    (he : ∀ᵐ z ∂μ, ∃ u v : ℝ, ∀ w, G z w = w.val ^ k * (u * w.val ^ d + v))
    (hx : ∀ᵐ z ∂μ, G z ⟨l, left_mem_Icc.mpr hlr⟩ ≠ 0)
    (hy : ∀ᵐ z ∂μ, G z ⟨r, right_mem_Icc.mpr hlr⟩ ≠ 0)
    (hb : ∀ᶠ x in inProbability P, 0 < b x ∧ ∀ w, F x.1 x.2 w = b x * H x w)
    (hn : TendstoInMeasure P
      (fun n ω => (b (n, ω) * (X (n, ω) - H (n, ω) l), b (n, ω) * (Y (n, ω) - H (n, ω) r)))
      atTop (fun _ => ((0, 0) : ℝ × ℝ)))
    (hm : ∀ n, AEMeasurable
      (fun ω => (b (n, ω) * (X (n, ω) - H (n, ω) l), b (n, ω) * (Y (n, ω) - H (n, ω) r))) P) :
    ∀ᶠ x in inProbability P, Accurate (H x) k d l r (X x) (Y x) ε := by
  have hj := ht.prodMk_of_tendstoInMeasure_const _ _ _ hn hm
  let U := bad hlr k d ε
  have hu : IsClosed U := closed hlr k d ε
  let T := fun z => (G z, ((0, 0) : ℝ × ℝ))
  have hz : μ (T ⁻¹' U) = 0 := by
    refine measure_mono_null ?_ (ae_iff.mp ((he.and hx).and hy))
    rintro z hz ⟨⟨⟨a,b,he⟩,hx⟩,hy⟩
    exact exact_path hl hlr hd hε he hx hy hz
  have hf : μ.map T (frontier U) = 0 := by
    refine measure_mono_null hu.frontier_subset ?_
    rwa [Measure.map_apply_of_aemeasurable hj.aemeasurable_limit hu.measurableSet]
  have hn' := Axis.event_limit hj hu.measurableSet hf
  change Tendsto _ _ (𝓝 (μ.real (T ⁻¹' U))) at hn'
  rw [measureReal_def, hz, ENNReal.toReal_zero] at hn'
  have hn'' : ∀ᶠ x in inProbability P,
      (F x.1 x.2, b x * (X x - H x l), b x * (Y x - H x r)) ∉ U := by
    refine eventually_inProbability.mpr fun δ hδ => ?_
    filter_upwards [hn'.eventually_le_const hδ] with n hn
    exact (measureReal_mono fun _ h => not_not.mp h).trans hn
  filter_upwards [hb,hn''] with x h hx
  exact read h.1 h.2 hx

end Transfer

end Secant

namespace Newton

variable {X I : Type*} [MeasurableSpace X] [Fintype I] {q : Measure X}
  {D : I → Basin q} {A : ∀ i, (D i).Atlas} {c : I → ℝ} {g : I → ℕ}
  {a l r ε : ℝ} {k d : ℕ}

/-- Exactly two active powers. Neither coefficient need be deterministic. -/
structure Edge (A : ∀ i, (D i).Atlas) (c : I → ℝ) (g : I → ℕ)
    (a : ℝ) (k d : ℕ) : Prop where
  scale : 0 < a
  degree : 0 < d
  pair : ∃ h m : ℕ, face A c g a = {(k + d, h), (k, m)}

namespace Edge

variable (e : Edge A c g a k d)
include e

theorem first : First A c g a (order A c g a) := by
  obtain ⟨h, m, he⟩ := e.pair
  have hp : (k + d, h) ∈ face A c g a := by rw [he]; exact mem_insert _ _
  rw [order_eq e.scale hp]
  exact face_first hp

theorem order_pos : 0 < order A c g a := by
  obtain ⟨h, m, he⟩ := e.pair
  have hp : (k + d, h) ∈ face A c g a := by rw [he]; exact mem_insert _ _
  rw [order_eq e.scale hp, weight]
  exact add_pos_of_pos_of_nonneg (mul_pos e.scale
    (Nat.cast_pos.mpr (Nat.add_pos_right k e.degree))) (Nat.cast_nonneg _)

theorem formula [IsProbabilityMeasure q] {h m : ℕ}
    (he : face A c g a = {(k + d, h), (k, m)}) {z : ChartSpace A}
    (hz : ∀ j r, Vanishes A c g j r → entry A c g j r z = 0) (w : ℝ) :
    band A c g a w (order A c g a) z =
      w ^ k * (entry A c g (k+d) h z * w ^ d + entry A c g k m z) := by
  let S : Finset (ℕ × ℕ) := {(k+d, h), (k,m)}
  have hs : (↑S : Set _) = face A c g a := by rw [he]; simp [S]
  have hn : (k+d,h) ≠ (k,m) := fun eq =>
    (Nat.ne_of_gt (Nat.lt_add_of_pos_right e.degree)) (congrArg Prod.fst eq)
  rw [band_sum e.scale e.first hs hz w]
  unfold S
  rw [Finset.sum_pair hn]
  simp only [pow_add]
  ring

theorem binomial [IsProbabilityMeasure q] {z : ChartSpace A}
    (hz : ∀ j r, Vanishes A c g j r → entry A c g j r z = 0) :
    ∃ u v : ℝ, ∀ w, band A c g a w (order A c g a) z = w ^ k * (u * w ^ d + v) := by
  obtain ⟨h, m, he⟩ := e.pair
  exact ⟨_, _, e.formula he hz⟩

omit e

variable [IsProbabilityMeasure q] [Nonempty I] {Ω : Type*} [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {Xs : ℕ → Ω → X} {i : I}
  {v u : I → ℝ} {y : ℝ}
  (hiid : IsIIDSample q Xs P) (hi : ∀ j, Ahead (D i) (D j))

local notation "W" => active D i v
local notation "G" => delay D i
local notation "C₀" => Coexistence.contrast W u y
local notation "ρ" => order A C₀ G a
local notation "M" => ∑ t, anchor D W G t
local notation "F" => fun (x : ℕ × Ω) (w : ℝ) => Axis.reading D Xs v u a x w - y

variable (edge : Edge A (Coexistence.contrast (active D i v) u y) (delay D i) a k d)
include hiid hi edge

/-- Endpoint observations with error. A common data-dependent
procedure can generate both errors. The precision needed is set by
the order of the exposed edge. -/
theorem noisy (hl : 0 < l) (hlr : l ≤ r) (hε : 0 < ε)
    {x y' : ℕ × Ω → ℝ}
    (hn : Tendsto (fun t => ((log t.1) ^ ρ * (x t - F t l), (log t.1) ^ ρ * (y' t - F t r)))
      (inProbability P) (𝓝 (0, 0)))
    (hm : ∀ n : ℕ, AEMeasurable (fun ω =>
      ((log n) ^ ρ * (x (n, ω) - F (n, ω) l), (log n) ^ ρ * (y' (n, ω) - F (n, ω) r))) P) :
    ∀ᶠ t in inProbability P, Secant.Accurate (F t) k d l r (x t) (y' t) ε := by
  obtain ⟨μ, _, h⟩ := chart_law A hiid
  have hp : 0 < M := (Pricing.fixed hiid (LogWindow.wbic horizon).basic i v hi ρ).mass
  have hL := Axis.functional_limit h hiid hi edge.scale edge.order_pos edge.first.below hl hlr
  let R := Axis.curve A W G u a y ρ l r
  have hz (w : Icc l r) : ∀ᵐ z ∂μ, R z w ≠ 0 := by
    filter_upwards [nonzero h hiid edge.scale (hl.trans_le w.property.1) edge.first]
      with z hz
    change response A W G 0 u y a w ρ z ≠ 0
    simp only [response, drift, Pi.zero_apply, zero_mul, mul_zero, Finset.sum_const_zero, add_zero]
    exact div_ne_zero hz hp.ne'
  refine Secant.transfer (H := F) (b := fun t => (log t.1) ^ ρ) (X := x) (Y := y')
    hl hlr edge.degree hε hL ?_ (hz _) (hz _) ?_ (tendsto_inProbability_iff.mp hn) hm
  · filter_upwards [(chartCover A).support_ae (h.regular hiid)] with z hz
    obtain ⟨b,c,he⟩ := edge.binomial (support_zeros h hiid hz)
    refine ⟨b / M, c / M, fun w => ?_⟩
    change response A W G 0 u y a w ρ z = _
    simp only [response, he, drift, Pi.zero_apply, zero_mul, mul_zero,
      Finset.sum_const_zero, add_zero]
    ring
  filter_upwards [Coexistence.Balance.valid hiid D,
    (Profile.log_top.comp (horizon (P := P))).eventually_gt_atTop 0] with t hv ht
  exact ⟨rpow_pos_of_pos ht _, fun w => Axis.path_apply hv v u a y ρ w⟩

theorem locate (hl : 0 < l) (hlr : l ≤ r) (hε : 0 < ε) :
    ∀ᶠ t in inProbability P, Secant.Accurate (F t) k d l r (F t l) (F t r) ε := by
  refine edge.noisy hiid hi hl hlr hε ?_ (fun _ => ?_)
  · simp only [sub_self, mul_zero]
    exact tendsto_const_nhds
  simp only [sub_self, mul_zero]
  exact aemeasurable_const

/-- On a single high-probability event the endpoint test is necessary
as well as sufficient for *any* interior tie or sign change. -/
theorem endpoints (hl : 0 < l) (hlr : l ≤ r) :
    ∀ᶠ t in inProbability P, (∃ w ∈ Icc l r, Axis.reading D Xs v u a t w = y) ↔
      F t l * F t r < 0 := by
  filter_upwards [edge.locate hiid hi hl hlr one_pos, Coexistence.Balance.valid hiid D]
    with t ht hv
  have hf : Continuous (F t) := (Axis.continuous hv v u a).sub continuous_const
  simpa only [sub_eq_zero] using ht.detect hf.continuousOn hlr

omit edge hi hiid in
private theorem opposite {a b : ℝ} (hl : 0 < l) (hlr : l < r) (hd : 0 < d) (k : ℕ) :
    l ^ k * (a * l ^ d + b) * (r ^ k * (a * r ^ d + b)) < 0 ↔
    a * b < 0 ∧ -b / a ∈ Ioo (l ^ d) (r ^ d) := by
  have hn {s t : ℝ} (hs : 0 < s) : s * t < 0 ↔ t < 0 := by
    simpa using (mul_lt_mul_iff_right₀ hs (b := t) (c := 0))
  rw [mul_mul_mul_comm, hn (mul_pos (pow_pos hl _) (pow_pos (hl.trans hlr) _))]
  by_cases ha : a = 0
  · simp [ha, (mul_self_nonneg b).not_gt]
  have he (s : ℝ) : a * s + b = a * (s - -b / a) := by
    rw [mul_sub, mul_div_cancel₀ _ ha, sub_neg_eq_add]
  rw [he _, he _, mul_mul_mul_comm, hn (mul_self_pos.mpr ha), mul_neg_iff,
    sub_pos, sub_neg, sub_neg, sub_pos]
  have hp := pow_lt_pow_left₀ hlr hl.le hd.ne'
  rw [or_iff_right (fun h => hp.not_ge (h.2.trans h.1).le), ← mem_Ioo]
  refine (and_iff_right_of_imp fun h => ?_).symm
  have hv := (pow_pos hl d).trans h.1
  rcases div_pos_iff.mp hv with ⟨hb,ha⟩ | ⟨hb,ha⟩
  · exact mul_neg_of_pos_of_neg ha (neg_pos.mp hb)
  exact mul_neg_of_neg_of_pos ha (neg_neg_iff_pos.mp hb)

variable {μ : Measure (ChartSpace A)} [IsProbabilityMeasure μ] (h : ChartLaw A Xs P μ)

local notation "J" => fun w => band A C₀ G a w ρ
local notation "V" => fun (l r : ℝ) => (fun z => J l z * J r z) ⁻¹' Iio (0 : ℝ)

include h

omit edge hi hiid h [Nonempty I] in
private theorem test : Newton.SignEvent {x : Bool → ℝ | x false * x true < 0} := by
  refine ⟨measurableSet_lt ((measurable_pi_apply false).mul (measurable_pi_apply true))
    measurable_const, fun x d hd => ?_⟩
  simp only [mem_ofPred_eq]
  rw [mul_mul_mul_comm]
  simpa using (mul_lt_mul_iff_right₀ (mul_pos (hd false) (hd true))
    (b := x false * x true) (c := 0))

/-- The limiting probability of any empirical tie in the interval is
the probability of opposite endpoint signs on the exposed edge. -/
theorem tie_law (hl : 0 < l) (hlr : l ≤ r) :
    Tendsto (fun n => P.real {ω | ∃ w ∈ Icc l r, Axis.reading D Xs v u a (n, ω) w = y})
      atTop (𝓝 (μ.real (V l r))) := by
  let w (b : Bool) := if b then r else l
  have hw (b) : 0 < w b := by
    cases b
    · exact hl
    exact hl.trans_le hlr
  have ht := sign_law (α := fun _ => a) (ϱ := fun _ => ρ) (σ := fun _ => 1)
    h hiid hi (fun _ => edge.scale) hw (fun _ => edge.order_pos)
      (fun _ => edge.first) (fun _ => one_ne_zero) test
  have hm := (h.map_regular hiid (regular_scores A C₀ G
    (fun _ => a) w (fun _ => ρ) (fun _ => 1))).aemeasurable_limit
  rw [measureReal_def, Measure.map_apply_of_aemeasurable hm test.measurable] at ht
  simp only [scores, mem_ofPred_eq, one_mul, preimage] at ht
  refine Contact.probability_transfer ?_ ht
  filter_upwards [edge.endpoints hiid hi hl hlr] with t he
  exact he.symm

omit edge h hiid hi [Nonempty I] in
private theorem stretch {p q : ℝ} (hn : p * q < 0)
    (hl : 0 < l) (hlr : l < r) (hd : 0 < d) (k : ℕ) :
    ∃ t : ℝ, (t ^ (k+d) * p) * (t ^ k * q) < 0 ∧
      -(t ^ k * q) / (t ^ (k+d) * p) ∈ Ioo (l ^ d) (r ^ d) := by
  have hp : 0 < -q / p := by
    rw [div_pos_iff]
    rcases mul_neg_iff.mp hn with h | h
    · exact Or.inl ⟨neg_pos.mpr h.2, h.1⟩
    exact Or.inr ⟨neg_neg_of_pos h.2, h.1⟩
  obtain ⟨s, hs, hs'⟩ := exists_between (pow_lt_pow_left₀ hlr hl.le hd.ne')
  have hsp := (pow_pos hl d).trans hs
  let t := (-q / p / s) ^ (d:ℝ)⁻¹
  have ht : 0 < t := rpow_pos_of_pos (div_pos hp hsp) _
  have he : t ^ d = -q / p / s := rpow_inv_natCast_pow (div_pos hp hsp).le hd.ne'
  refine ⟨t, ?_, ?_⟩
  · rw [mul_mul_mul_comm]
    exact mul_neg_of_pos_of_neg (mul_pos (pow_pos ht _) (pow_pos ht _)) hn
  have h' : -(t ^ k * q) / (t ^ (k+d) * p) = s := by
    rw [div_eq_iff (mul_ne_zero (pow_ne_zero _ ht.ne') (left_ne_zero_of_mul hn.ne)),
      pow_add, he]
    field_simp [left_ne_zero_of_mul hn.ne]
  exact h'.symm ▸ (show s ∈ Ioo (l ^ d) (r ^ d) from ⟨hs, hs'⟩)

variable {H m : ℕ}

omit hi [Nonempty I] in
/-- The same finite-sample witness decides whether *every* positive
nondegenerate interval has positive limiting tie probability. No
joint density, even for the two signed coefficients, is assumed. -/
theorem positive_iff (he : face A C₀ G a = {(k + d, H), (k, m)})
    (hl : 0 < l) (hlr : l < r) :
    0 < μ.real (V l r) ↔ ∃ n, 0 < P {ω |
      statistic D C₀ G (k+d) H Xs n ω * statistic D C₀ G k m Xs n ω < 0} := by
  let U := entry A C₀ G (k+d) H
  let B := entry A C₀ G k m
  let S := fun z => U z * B z
  rw [lt_iff_le_and_ne, and_iff_right measureReal_nonneg, ne_comm, Ne,
    measureReal_eq_zero_iff, ← ne_eq, ← pos_iff_ne_zero]
  have hv := h.regular hiid
  have hh : 0 < μ (V l r) ↔ 0 < μ (S ⁻¹' Iio 0) := by
    constructor
    · intro hp
      refine hp.trans_le (measure_mono_ae ?_)
      filter_upwards [(chartCover A).support_ae hv] with z hz
      change band A C₀ G a l ρ z * band A C₀ G a r ρ z < 0 → U z * B z < 0
      rw [edge.formula he (support_zeros h hiid hz), edge.formula he (support_zeros h hiid hz),
        opposite hl hlr edge.degree]
      exact And.left
    intro hp
    by_contra! hn
    have hc : (V l r)ᶜ ∈ ae μ := by
      rw [mem_ae_iff, compl_compl]
      exact nonpos_iff_eq_zero.mp hn
    suffices ht : ∀ᵐ z ∂μ, ¬ U z * B z < 0 by
      refine hp.ne' (measure_mono_null ?_ (ae_iff.mp ht))
      exact fun _ hz hf => hf hz
    filter_upwards [(chartCover A).support_ae hv, hv] with z hz hz'
    intro hj
    obtain ⟨t, ht⟩ := stretch hj hl hlr edge.degree k
    have hs := (chartCover A).support_smul hv h.matching.invariant hz t
    rw [← preimage_compl] at hc
    apply hs _ ((chartCover A).closed_preimage (f := fun z => J l z * J r z)
      (fun n => (regular_band A C₀ G a l ρ n).mul (regular_band A C₀ G a r ρ n))
      isOpen_Iio.isClosed_compl) hc
    change band A C₀ G a l ρ (t • z) * band A C₀ G a r ρ (t • z) < 0
    rw [edge.formula he (support_zeros h hiid hs), edge.formula he (support_zeros h hiid hs),
      opposite hl hlr edge.degree, entry_smul _ _ _ _ _ hz', entry_smul _ _ _ _ _ hz']
    exact ht
  rw [hh, h.open_regular_iff hiid (f := S)
    (fun n => (regular_entry A C₀ G (k+d) H n).mul (regular_entry A C₀ G k m n)) isOpen_Iio]
  refine exists_congr fun n => ?_
  apply iff_of_eq
  congr 1
  apply measure_congr
  filter_upwards [empirical_coefficients A hiid] with ω hω
  simp only [hω]
  rfl

/-- The same limit governs strict decisions at any two multipliers
chosen on the basis of the training sample. -/
theorem flip_law (hl : 0 < l) (hlr : l ≤ r) :
    Tendsto (fun n => P.real {ω | ∃ s ∈ Icc l r, ∃ t ∈ Icc l r,
      Axis.reading D Xs v u a (n, ω) s < y ∧ y < Axis.reading D Xs v u a (n, ω) t})
      atTop (𝓝 (μ.real (V l r))) := by
  refine Contact.probability_transfer ?_ (edge.tie_law hiid hi h hl hlr)
  filter_upwards [edge.endpoints hiid hi hl hlr, Coexistence.Balance.valid hiid D]
    with x hx hv
  constructor
  · intro he
    have hb := hx.mp he
    simp only [mul_neg_iff, sub_pos, sub_neg] at hb
    rcases hb with h | h
    · exact ⟨r, right_mem_Icc.mpr hlr, l, left_mem_Icc.mpr hlr, h.2, h.1⟩
    exact ⟨l, left_mem_Icc.mpr hlr, r, right_mem_Icc.mpr hlr, h⟩
  rintro ⟨s, hs, t, ht, hs', ht'⟩
  exact isPreconnected_Icc.intermediate_value hs ht (Axis.continuous hv v u a).continuousOn
    ⟨hs'.le, ht'.le⟩

omit h in
/-- A full converse to the necessary corner condition for two-term
faces. Both coefficients may be random and dependent. -/
theorem transition_iff (he : face A C₀ G a = {(k + d, H), (k, m)}) :
    Transition D Xs P v u y a ↔ ∃ n, 0 < P {ω |
      statistic D C₀ G (k+d) H Xs n ω * statistic D C₀ G k m Xs n ω < 0} := by
  obtain ⟨μ, _, h⟩ := chart_law A hiid
  constructor
  · rintro ⟨_, l, r, ε, hl, hlr, hε, ht⟩
    have hh : 0 < μ.real (V l r) := by
      by_contra! hn
      apply ht
      filter_upwards [(edge.flip_law hiid hi h hl hlr).eventually_le_const (hn.trans_lt hε)]
        with n hn'
      exact not_lt.mpr hn'
    rcases hlr.eq_or_lt with h' | h'
    · subst r
      have hz : V l l = ∅ := by
        ext z
        simp [preimage, (mul_self_nonneg (J l z)).not_gt]
      rw [hz, measureReal_empty] at hh
      exact (lt_irrefl _ hh).elim
    exact (edge.positive_iff hiid h he hl h').mp hh
  intro ht
  have hh := (edge.positive_iff hiid h he one_pos one_lt_two).mpr ht
  obtain ⟨ε, hε, hε'⟩ := exists_between hh
  exact ⟨edge.scale, 1, 2, ε, one_pos, one_le_two, hε,
    ((edge.flip_law hiid hi h one_pos one_le_two).eventually_const_lt hε').frequently⟩

end Edge

end Newton

end Rati.SLT.Phase.Basin.Mixed

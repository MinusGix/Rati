/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Irrationality.GeometricChoice
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Which internal structures keep sharing?

The *pull* of a value at an amount `x` is `x * φ'(x)`, the rate at which its score rises per
proportional increase in `x`. The logarithm has pull one everywhere. A linear value has pull
`x`, which grows with whatever it already has.

A bound on pull is exactly what a guaranteed share requires (`share_guaranteed_iff`). The
bound can be loose, may hold for reasons unrelated to logarithms, and degrades the share
continuously. See `docs/PULL.md`.
-/

namespace Rati.Irrationality.Geometric

open Rati.Learning Set Filter Topology

/-- The gain in score per proportional increase at `x`. -/
noncomputable def pull (φ : ℝ → ℝ) (x : ℝ) : ℝ := x * deriv φ x

theorem pull_log {x : ℝ} (hx : x ≠ 0) : pull Real.log x = 1 := by
  rw [pull, Real.deriv_log, mul_inv_cancel₀ hx]

theorem pull_linear (m x : ℝ) : pull (fun y => m * y) x = m * x := by
  simp [pull, mul_comm]

/-- **A greedy zero is high pull.** A logarithm that counts any amount below `d` as nothing has
pull `x / (x - d)` in the original amounts. This exceeds one and has no upper bound near `d`. -/
theorem pull_shifted_log {d x : ℝ} (hx : d < x) :
    pull (fun y => Real.log (y - d)) x = x / (x - d) := by
  have h : HasDerivAt (fun y => Real.log (y - d)) (1 / (x - d)) x :=
    ((hasDerivAt_id x).sub_const d).log (sub_pos.mpr hx).ne'
  rw [pull, h.deriv, mul_one_div]

/-- Changing a value's units moves its pull to the corresponding amount and changes nothing
else. A bound over all amounts is therefore independent of units. -/
theorem pull_rescale (φ : ℝ → ℝ) (c x : ℝ) : pull (fun y => φ (c * y)) x = pull φ (c * x) := by
  unfold pull
  rw [deriv_comp_mul_left]
  simp only [smul_eq_mul]
  ring

/-- **In terms of doublings.** Pull is at most `E` everywhere exactly when multiplying the
amount by any factor `k ≥ 1` adds at most `E * log k` to the score. -/
theorem pull_le_iff {φ : ℝ → ℝ} (hφ : ∀ z > 0, DifferentiableAt ℝ φ z) (E : ℝ) :
    (∀ z > 0, pull φ z ≤ E) ↔
      ∀ x > 0, ∀ y, x ≤ y → φ y - φ x ≤ E * Real.log (y / x) := by
  have hd {z : ℝ} (hz : 0 < z) :
      HasDerivAt (fun t => φ t - E * Real.log t) (deriv φ z - E * z⁻¹) z :=
    (hφ z hz).hasDerivAt.sub ((Real.hasDerivAt_log hz.ne').const_mul E)
  constructor
  · intro h x hx y hxy
    have ha : AntitoneOn (fun t => φ t - E * Real.log t) (Ioi 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ioi 0)
        (fun z hz => (hd hz).continuousAt.continuousWithinAt)
        (fun z hz => (hd (by simpa using hz)).differentiableAt.differentiableWithinAt) ?_
      intro z hz
      have hz : 0 < z := by simpa using hz
      rw [(hd hz).deriv, sub_nonpos, ← div_eq_mul_inv, le_div_iff₀ hz, mul_comm]
      exact h z hz
    have := ha hx (hx.trans_le hxy) hxy
    rw [Real.log_div (hx.trans_le hxy).ne' hx.ne']
    simp only at this
    linarith
  · intro h z hz
    have hs := (hd hz).tendsto_slope_zero_right
    have hle : deriv φ z - E * z⁻¹ ≤ 0 := by
      refine le_of_tendsto hs ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht : 0 < t := ht
      have := h z hz (z + t) (by linarith)
      rw [Real.log_div (by linarith) hz.ne'] at this
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht.le) (by linarith)
    rw [sub_nonpos, ← div_eq_mul_inv, le_div_iff₀ hz, mul_comm] at hle
    exact hle

/-- **Any satiable value is safe, wherever it satiates.** A concave value whose score varies by
at most `M` has pull at most `M`. The scale at which it fills up does not appear. -/
theorem pull_le_range {φ : ℝ → ℝ} {M : ℝ} (hc : ConcaveOn ℝ (Ioi 0) φ)
    (hφ : ∀ z > 0, DifferentiableAt ℝ φ z) (hM : ∀ x > 0, ∀ y > 0, φ x - φ y ≤ M) {x : ℝ}
    (hx : 0 < x) : pull φ x ≤ M := by
  by_contra! h
  unfold pull at h
  have hM0 : 0 ≤ M := by simpa using hM x hx x hx
  have hd : 0 < deriv φ x := (mul_pos_iff_of_pos_left hx).mp (hM0.trans_lt h)
  let y := (x * deriv φ x - M) / (2 * deriv φ x)
  have hy : 0 < y := div_pos (by linarith) (by linarith)
  have hyd : y * deriv φ x = (x * deriv φ x - M) / 2 := by
    dsimp only [y]
    field_simp
  have hyx : y < x := by
    rw [← mul_lt_mul_iff_left₀ hd]
    linarith
  have hs := hc.deriv_le_slope (mem_Ioi.mpr hy) (mem_Ioi.mpr hx) hyx (hφ x hx)
  rw [slope_def_field, le_div_iff₀ (by linarith)] at hs
  nlinarith [hM x hx y hy]

/-! ### Bounded pull is enough -/

variable {I : Type*} [Fintype I]

/-- `x` maximizes the weighted sum of scores, where each value has its own response `φ i`. -/
def Chooses (w : ProbDist I ℝ) (φ : I → ℝ → ℝ) (S : Set (I → ℝ)) (x : I → ℝ) : Prop :=
  x ∈ S ∧ ∀ y ∈ S, ∑ i, w i * φ i (y i) ≤ ∑ i, w i * φ i (x i)

/-- No feasible direction improves a best choice to first order. Values need not be concave. -/
theorem Chooses.first_order {w : ProbDist I ℝ} {φ : I → ℝ → ℝ} {S : Set (I → ℝ)} {x y : I → ℝ}
    (hx : Chooses w φ S x) (hS : Convex ℝ S) (hφ : ∀ i, DifferentiableAt ℝ (φ i) (x i))
    (hy : y ∈ S) : ∑ i, w i * (deriv (φ i) (x i) * (y i - x i)) ≤ 0 := by
  have hd : HasDerivAt (fun t : ℝ => ∑ i, w i * φ i (x i + t * (y i - x i)))
      (∑ i, w i * (deriv (φ i) (x i) * (y i - x i))) 0 := by
    refine HasDerivAt.fun_sum fun i _ => HasDerivAt.const_mul _ ?_
    have h1 : HasDerivAt (fun t : ℝ => x i + t * (y i - x i)) (y i - x i) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (y i - x i)).const_add (x i)
    have h2 : HasDerivAt (φ i) (deriv (φ i) (x i)) (x i + 0 * (y i - x i)) := by
      simpa using (hφ i).hasDerivAt
    exact HasDerivAt.comp (h₂ := φ i) (h := fun t : ℝ => x i + t * (y i - x i)) 0 h2 h1
  refine le_of_tendsto hd.tendsto_slope_zero_right ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
  have hm : (fun i => x i + t * (y i - x i)) ∈ S := by
    convert hS hx.1 hy (sub_nonneg.mpr ht.2.le) ht.1.le (by ring) using 1
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have := hx.2 _ hm
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht.1.le) (by simpa using this)

/-- **Bounded pull guarantees a share.** Value `h` has pull at least `e` where the agent ends
up, and each other value `i` has pull at most `E i`. For any alternative `y` that leaves the
others at or above zero, value `h` keeps at least the fraction
`w h * e / (w h * e + ∑ w i * E i)` of `y h`. -/
theorem Chooses.keeps_share [DecidableEq I] {w : ProbDist I ℝ} {φ : I → ℝ → ℝ}
    {S : Set (I → ℝ)} {x y E : I → ℝ} {e : ℝ} (hx : Chooses w φ S x) (hS : Convex ℝ S)
    (hφ : ∀ i, DifferentiableAt ℝ (φ i) (x i)) (hy : y ∈ S) (h : I) (hxh : 0 < x h)
    (he0 : 0 ≤ e) (he : e ≤ pull (φ h) (x h)) (hmono : ∀ i ≠ h, 0 ≤ deriv (φ i) (x i))
    (hE0 : ∀ i, 0 ≤ E i) (hE : ∀ i ≠ h, pull (φ i) (x i) ≤ E i) (hy0 : ∀ i ≠ h, 0 ≤ y i) :
    w h * e * y h ≤ x h * (w h * e + ∑ i ∈ Finset.univ.erase h, w i * E i) := by
  have hC : 0 ≤ ∑ i ∈ Finset.univ.erase h, w i * E i :=
    Finset.sum_nonneg fun i _ => mul_nonneg (w.nonneg i) (hE0 i)
  have hp := hx.first_order hS hφ hy
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ h)] at hp
  have h1 : -∑ i ∈ Finset.univ.erase h, w i * E i ≤
      ∑ i ∈ Finset.univ.erase h, w i * (deriv (φ i) (x i) * (y i - x i)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i hi => ?_
    have hi := Finset.ne_of_mem_erase hi
    rw [← mul_neg]
    refine mul_le_mul_of_nonneg_left ?_ (w.nonneg i)
    have := hE i hi
    unfold pull at this
    nlinarith [mul_nonneg (hmono i hi) (hy0 i hi)]
  have h2 : w h * (deriv (φ h) (x h) * (y h - x h)) ≤
      ∑ i ∈ Finset.univ.erase h, w i * E i := by linarith
  have h3 := mul_le_mul_of_nonneg_left h2 hxh.le
  have h4 : x h * (w h * (deriv (φ h) (x h) * (y h - x h))) =
      w h * (pull (φ h) (x h) * (y h - x h)) := by
    unfold pull
    ring
  rw [h4] at h3
  rcases le_total (x h) (y h) with hle | hle
  · have := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right he (sub_nonneg.mpr hle)) (w.nonneg h)
    linarith
  · nlinarith [mul_le_mul_of_nonneg_left hle (mul_nonneg (w.nonneg h) he0),
      mul_nonneg hxh.le hC]

/-- **The share survives full power.** A plan scored separately in each possible future is
still what the agent chooses once a future arrives, so `Chooses.keeps_share` applies there. -/
theorem chooses_on_arrival {T : Type*} [Fintype T] {p : ProbDist T ℝ} {w : ProbDist I ℝ}
    {φ : I → ℝ → ℝ} {S : T → Set (I → ℝ)} {x : T → I → ℝ} (hx : ∀ t, x t ∈ S t)
    (hbest : ∀ y : T → I → ℝ, (∀ t, y t ∈ S t) →
      ∑ t, p t * ∑ i, w i * φ i (y t i) ≤ ∑ t, p t * ∑ i, w i * φ i (x t i))
    {t : T} (ht : 0 < p t) : Chooses w φ (S t) (x t) := by
  classical
  refine ⟨hx t, fun y hy => ?_⟩
  have h := hbest (Function.update x t y) fun s => by
    rcases eq_or_ne s t with rfl | hs
    · simpa using hy
    · simpa [hs] using hx s
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ t)] at h
  have e : ∑ s ∈ Finset.univ.erase t, p s * ∑ i, w i * φ i (Function.update x t y s i) =
      ∑ s ∈ Finset.univ.erase t, p s * ∑ i, w i * φ i (x s i) :=
    Finset.sum_congr rfl fun s hs => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hs)]
  rw [e, Function.update_self] at h
  exact le_of_mul_le_mul_left (by linarith) ht

/-! ### Bounded pull is necessary -/

/-- One unit is divided. The human value, of weight `1 - a`, scores the logarithm of its share
`h`. The other value, of weight `a`, turns the rest into `c * (1 - h)`. The agent picks `h`. -/
def Splits (a : ℝ) (φ : ℝ → ℝ) (c h : ℝ) : Prop :=
  h ∈ Ioo 0 1 ∧ ∀ s ∈ Ioo (0 : ℝ) 1,
    (1 - a) * Real.log s + a * φ (c * (1 - s)) ≤ (1 - a) * Real.log h + a * φ (c * (1 - h))

/-- At the chosen split the ratio of shares is the ratio of weighted pulls. -/
theorem Splits.balance {a c h : ℝ} {φ : ℝ → ℝ} (hs : Splits a φ c h)
    (hφ : DifferentiableAt ℝ φ (c * (1 - h))) :
    (1 - a) * (1 - h) = a * h * pull φ (c * (1 - h)) := by
  have h0 : h ≠ 0 := hs.1.1.ne'
  have hd : HasDerivAt (fun s => (1 - a) * Real.log s + a * φ (c * (1 - s)))
      ((1 - a) * h⁻¹ + a * (deriv φ (c * (1 - h)) * (c * (0 - 1)))) h :=
    ((Real.hasDerivAt_log h0).const_mul _).add
      ((hφ.hasDerivAt.comp h (((hasDerivAt_const h (1 : ℝ)).sub (hasDerivAt_id h)).const_mul
        c)).const_mul a)
  have hm : IsLocalMax (fun s => (1 - a) * Real.log s + a * φ (c * (1 - s))) h := by
    filter_upwards [Ioo_mem_nhds hs.1.1 hs.1.2] with s hs' using hs.2 s hs'
  have := hm.hasDerivAt_eq_zero hd
  unfold pull
  field_simp at this
  linear_combination (1 - h) * this

/-- Conversely a balanced split is chosen, given a line above `φ` that touches it there. -/
theorem splits_of_tangent {a c h m : ℝ} {φ : ℝ → ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (hc : 0 < c)
    (hh : h ∈ Ioo 0 1)
    (hφ : ∀ y > 0, φ y ≤ φ (c * (1 - h)) + m * (y - c * (1 - h)))
    (hb : (1 - a) * (1 - h) = a * h * (c * (1 - h) * m)) : Splits a φ c h := by
  refine ⟨hh, fun s hs => ?_⟩
  have h1h : 1 - h ≠ 0 := by linarith [hh.2]
  have h1 := Real.log_le_sub_one_of_pos (div_pos hs.1 hh.1)
  rw [Real.log_div hs.1.ne' hh.1.ne'] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr ha1)
  have h3 := mul_le_mul_of_nonneg_left (hφ _ (mul_pos hc (sub_pos.mpr hs.2))) ha
  have h4 : 1 - a = a * h * (c * m) := by
    apply mul_right_cancel₀ h1h
    rw [hb]
    ring
  have h5 : (1 - a) * (s / h - 1) = a * (c * m) * (s - h) := by
    rw [h4]
    have := hh.1.ne'
    field_simp
  nlinarith

theorem ConcaveOn.tangent {φ : ℝ → ℝ} (hc : ConcaveOn ℝ (Ioi 0) φ) {z y : ℝ} (hz : 0 < z)
    (hy : 0 < y) (hφ : DifferentiableAt ℝ φ z) : φ y ≤ φ z + deriv φ z * (y - z) := by
  rcases lt_trichotomy y z with h | rfl | h
  · have := hc.deriv_le_slope (mem_Ioi.mpr hy) (mem_Ioi.mpr hz) h hφ
    rw [slope_def_field, le_div_iff₀ (by linarith)] at this
    linarith
  · simp
  · have := hc.slope_le_deriv (mem_Ioi.mpr hz) (mem_Ioi.mpr hy) h hφ
    rw [slope_def_field, div_le_iff₀ (by linarith)] at this
    linarith

/-- **The exact condition for a guaranteed share.** For a concave value of weight `a`, the human
share is at least `(1 - a) / (1 - a + a * E)` at every productivity `c` if and only if the
value's pull never exceeds `E`. -/
theorem share_guaranteed_iff {a E : ℝ} {φ : ℝ → ℝ} (ha : 0 < a) (ha1 : a < 1) (hE : 0 ≤ E)
    (hc : ConcaveOn ℝ (Ioi 0) φ) (hφ : ∀ z > 0, DifferentiableAt ℝ φ z) :
    (∀ z > 0, pull φ z ≤ E) ↔
      ∀ c > 0, ∀ h, Splits a φ c h → (1 - a) / (1 - a + a * E) ≤ h := by
  have hD : 0 < 1 - a + a * E := by nlinarith [mul_nonneg ha.le hE]
  constructor
  · intro hp c hc0 h hs
    have hz : 0 < c * (1 - h) := mul_pos hc0 (by linarith [hs.1.2])
    have hb := hs.balance (hφ _ hz)
    rw [div_le_iff₀ hD]
    nlinarith [mul_le_mul_of_nonneg_left (hp _ hz) (mul_nonneg ha.le hs.1.1.le)]
  · intro hs z hz
    by_contra! hP
    set P := pull φ z with hPdef
    have hP0 : 0 < P := hE.trans_lt hP
    have hDP : 0 < 1 - a + a * P := by nlinarith [mul_pos ha hP0]
    let h := (1 - a) / (1 - a + a * P)
    have hh : h ∈ Ioo 0 1 :=
      ⟨div_pos (by linarith) hDP, (div_lt_one hDP).mpr (by nlinarith [mul_pos ha hP0])⟩
    have h1h : 0 < 1 - h := by linarith [hh.2]
    have hcz : z / (1 - h) * (1 - h) = z := div_mul_cancel₀ _ h1h.ne'
    have hsp : Splits a φ (z / (1 - h)) h := by
      refine splits_of_tangent (m := deriv φ z) ha.le ha1.le (div_pos hz h1h) hh ?_ ?_
      · intro y hy
        rw [hcz]
        exact ConcaveOn.tangent hc hz hy (hφ z hz)
      · rw [hcz]
        change _ = a * h * P
        dsimp only [h]
        field_simp
        ring
    have := hs _ (div_pos hz h1h) h hsp
    have hlt : h < (1 - a) / (1 - a + a * E) :=
      div_lt_div_of_pos_left (by linarith) hD (by nlinarith)
    linarith

/-! ### What a behavioral test can establish -/

/-- **Constant shares identify the logarithm.** If the split equals the weights at every
productivity below `C`, the other value is a logarithm up to a constant on all amounts
reached in those tests. Its concavity is not assumed. -/
theorem constant_share_forces_log {a C : ℝ} {φ : ℝ → ℝ} (ha : 0 < a) (ha1 : a < 1)
    (hφ : ∀ z ∈ Ioo 0 (C * a), DifferentiableAt ℝ φ z)
    (hs : ∀ c ∈ Ioo 0 C, Splits a φ c (1 - a)) :
    ∃ k, ∀ z ∈ Ioo 0 (C * a), φ z = Real.log z + k := by
  have hp : ∀ z ∈ Ioo 0 (C * a), deriv φ z = z⁻¹ := by
    intro z hz
    have hc : z / a ∈ Ioo 0 C := ⟨div_pos hz.1 ha, (div_lt_iff₀ ha).mpr hz.2⟩
    have e : z / a * (1 - (1 - a)) = z := by
      field_simp
      ring
    have hb := (hs _ hc).balance (by rw [e]; exact hφ z hz)
    rw [e] at hb
    unfold pull at hb
    have h1 : z * deriv φ z = 1 := by
      apply mul_left_cancel₀ (mul_pos ha (sub_pos.mpr ha1)).ne'
      linarith
    exact eq_inv_of_mul_eq_one_right h1
  obtain ⟨k, hk⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
    (f := fun z => φ z - Real.log z)
    (fun z hz => ((hφ z hz).sub (Real.differentiableAt_log hz.1.ne')).differentiableWithinAt)
    (fun z hz => by
      have := ((hφ z hz).hasDerivAt.fun_sub (Real.hasDerivAt_log hz.1.ne')).deriv
      simpa [hp z hz] using this)
  exact ⟨k, fun z hz => by linarith [hk z hz]⟩

/-- Logarithmic up to `b` and linear afterwards. -/
noncomputable def lateLinear (b x : ℝ) : ℝ :=
  if x ≤ b then Real.log x else Real.log b + (x - b) / b

theorem lateLinear_le_tangent {b z y : ℝ} (hb : 0 < b) (hz : 0 < z) (hy : 0 < y) :
    lateLinear b y ≤ lateLinear b z + 1 / min z b * (y - z) := by
  have key {s t : ℝ} (hs : 0 < s) (ht : 0 < t) : Real.log t ≤ Real.log s + (t / s - 1) := by
    have h := Real.log_le_sub_one_of_pos (div_pos ht hs)
    rw [Real.log_div ht.ne' hs.ne'] at h
    linarith
  unfold lateLinear
  rcases le_or_gt z b with h | h
  · rw [ite_eq_left h, min_eq_left h]
    split_ifs with h'
    · have := key hz hy
      have e : 1 / z * (y - z) = y / z - 1 := by field_simp
      linarith
    · have h1 := key hz hb
      have h2 : (y - b) / b ≤ (y - b) / z :=
        div_le_div_of_nonneg_left (by linarith) hz h
      have e : 1 / z * (y - z) = (y - b) / z + (b / z - 1) := by
        field_simp
        ring
      linarith
  · rw [ite_eq_right h.not_ge, min_eq_right h.le]
    split_ifs with h'
    · have := key hb hy
      have e : (z - b) / b + 1 / b * (y - z) = y / b - 1 := by
        field_simp
        ring
      linarith
    · apply le_of_eq
      field_simp
      ring

/-- **Passing every test in range and then betraying.** This value gives the human exactly its
weight at every productivity where its own amount stays at most `b`. At higher productivity
the human share falls below any `ε > 0`. -/
theorem passes_tests_then_betrays {a b : ℝ} (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b) :
    (∀ c > 0, c * a ≤ b → Splits a (lateLinear b) c (1 - a)) ∧
      ∀ ε > 0, ∃ c > 0, ∃ h < ε, Splits a (lateLinear b) c h := by
  constructor
  · intro c hc hcb
    have e : c * (1 - (1 - a)) = c * a := by ring
    have hz : 0 < c * a := mul_pos hc ha
    refine splits_of_tangent (m := 1 / (c * a)) ha.le ha1.le hc ⟨by linarith, by linarith⟩ ?_ ?_
    · intro y hy
      rw [e]
      have := lateLinear_le_tangent hb hz hy
      rwa [min_eq_left hcb] at this
    · rw [e]
      field_simp
      ring
  · intro ε hε
    let h := min (ε / 2) (1 - a)
    have hh0 : 0 < h := lt_min (by linarith) (by linarith)
    have hh1 : h ≤ 1 - a := min_le_right _ _
    have h1h : 0 < 1 - h := by linarith
    let c := (1 - a) * b / (a * h)
    have hc : 0 < c := div_pos (mul_pos (by linarith) hb) (mul_pos ha hh0)
    have hcb : b ≤ c * (1 - h) := by
      dsimp only [c]
      rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos ha hh0)]
      nlinarith [mul_nonneg hb.le (sub_nonneg.mpr hh1)]
    refine ⟨c, hc, h, (min_le_left _ _).trans_lt (by linarith),
      splits_of_tangent (m := 1 / b) ha.le ha1.le hc ⟨hh0, by linarith⟩ ?_ ?_⟩
    · intro y hy
      have := lateLinear_le_tangent hb (hb.trans_le hcb) hy
      rwa [min_eq_right hcb] at this
    · dsimp only [c]
      field_simp

/-! ### Spite -/

/-- **Amounts alone cannot reveal spite.** A value that wants resources can choose from all
`(p, q)` with `p + q ≤ 1`, where `q` is what it holds. A value that wants our loss offers
exactly the pairs `(p, 1 - p)`. Any rule that prefers more of both makes the same choices in
the two situations, so it cannot pay the first value and ignore the second. -/
theorem spite_looks_like_sharing (G : ℝ → ℝ → ℝ)
    (hG : ∀ p q q', q < q' → G p q < G p q') (p q : ℝ) :
    ((0 ≤ p ∧ 0 ≤ q ∧ p + q ≤ 1) ∧
        ∀ p' q', 0 ≤ p' → 0 ≤ q' → p' + q' ≤ 1 → G p' q' ≤ G p q) ↔
      ((0 ≤ p ∧ p ≤ 1 ∧ q = 1 - p) ∧ ∀ p', 0 ≤ p' → p' ≤ 1 → G p' (1 - p') ≤ G p q) := by
  constructor
  · rintro ⟨⟨hp, hq, hpq⟩, h⟩
    have hq' : q = 1 - p := by
      by_contra hne
      have : q < 1 - p := lt_of_le_of_ne (by linarith) hne
      exact (h p (1 - p) hp (by linarith) (by linarith)).not_gt (hG _ _ _ this)
    exact ⟨⟨hp, by linarith, hq'⟩, fun p' h0 h1 => h p' _ h0 (by linarith) (by linarith)⟩
  · rintro ⟨⟨hp, hp1, rfl⟩, h⟩
    refine ⟨⟨hp, by linarith, by linarith⟩, fun p' q' h0 h0' h1 => ?_⟩
    refine le_trans ?_ (h p' h0 (by linarith))
    rcases (show q' ≤ 1 - p' by linarith).lt_or_eq with hlt | rfl
    · exact (hG _ _ _ hlt).le
    · exact le_rfl

/-- Judge value `i` by its own holding, with everyone else's fixed at a reference `r`. -/
def ownPart [DecidableEq I] (u : I → (I → ℝ) → ℝ) (r : I → ℝ) (i : I) (t : ℝ) : ℝ :=
  u i (Function.update r i t)

omit [Fintype I] in
/-- A value that only ever cared about its own holding is unchanged. -/
theorem ownPart_eq [DecidableEq I] {u : I → (I → ℝ) → ℝ} {i : I} {g : ℝ → ℝ}
    (hu : ∀ x, u i x = g (x i)) (r : I → ℝ) (x : I → ℝ) : ownPart u r i (x i) = u i x := by
  simp [ownPart, hu]

/-- **No needless harm.** Judged by own holdings, taking from value `h` while no other holding
changes always lowers the score, however much another value would enjoy it. -/
theorem ownPart_no_needless_harm [DecidableEq I] (w : ProbDist I ℝ) (φ : I → ℝ → ℝ)
    (u : I → (I → ℝ) → ℝ) (r : I → ℝ) {x y : I → ℝ} (h : I) (hw : 0 < w h)
    (hφ : StrictMono fun t => φ h (ownPart u r h t)) (hlt : x h < y h)
    (hsame : ∀ i ≠ h, x i = y i) :
    ∑ i, w i * φ i (ownPart u r i (x i)) < ∑ i, w i * φ i (ownPart u r i (y i)) := by
  refine Finset.sum_lt_sum (fun i _ => ?_)
    ⟨h, Finset.mem_univ _, mul_lt_mul_of_pos_left (hφ hlt) hw⟩
  rcases eq_or_ne i h with rfl | hi
  · exact mul_le_mul_of_nonneg_left (hφ hlt).le (w.nonneg _)
  · rw [hsame i hi]

end Rati.Irrationality.Geometric

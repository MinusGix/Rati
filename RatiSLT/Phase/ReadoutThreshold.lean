/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Phase.Competition
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# An exact threshold for an arbitrary finite posterior readout

Let u be a signed decision advantage, for example a utility minus a
target. Reweight the basin evidence by exp(t v). The tilt v favors
positive advantages and disfavors negative ones, with at least one
strict change on each side. There is a unique threshold for choosing
the better action. It is continuous in the evidence, including at
limits where some components disappear.

A secant identity gives the displacement at every vanishing scale.
It only needs convergence of weights and a first-order statement
about the signed sum. The theorem applies as well to correlated
adaptive choices and limiting weights on the boundary.
-/

noncomputable section
namespace Rati.SLT.Phase.ReadoutThreshold

open Filter Topology Set Real Function

variable {I α : Type*} {p u v : I → ℝ} {l : Filter α}

/-- Evidence weights and directional changes. Neutral components
on either side of the decision are allowed. -/
structure Crosses (p u v : I → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ p i
  direction : ∀ i, 0 ≤ u i * v i
  high : ∃ i, 0 < p i ∧ 0 < u i ∧ 0 < v i
  low : ∃ i, 0 < p i ∧ u i < 0 ∧ v i < 0

theorem Crosses.positive (h : Crosses p u v) {w : I → ℝ} (hw : ∀ i, 0 < w i) :
    Crosses w u v where
  nonneg i := (hw i).le
  direction := h.direction
  high := h.high.imp fun i hi => ⟨hw i, hi.2⟩
  low := h.low.imp fun i hi => ⟨hw i, hi.2⟩

theorem Crosses.neg (h : Crosses p u v) : Crosses p (-u) (-v) where
  nonneg := h.nonneg
  direction i := by simpa only [Pi.neg_apply, neg_mul_neg] using h.direction i
  high := h.low.imp fun _ hi => ⟨hi.1, neg_pos.mpr hi.2.1, neg_pos.mpr hi.2.2⟩
  low := h.high.imp fun _ hi => ⟨hi.1, neg_neg_of_pos hi.2.1, neg_neg_of_pos hi.2.2⟩

variable [Fintype I]

/-- Normalization does not change the sign of this score. -/
def score (p u v : I → ℝ) (t : ℝ) := ∑ i, p i * u i * exp (t * v i)

/-- Unique decision boundary whenever the evidence crosses. -/
def cut (p u v : I → ℝ) := invFun (score p u v) 0

def sensitivity (p u v : I → ℝ) := ∑ i, p i * (u i * v i)

def secant (p u v : I → ℝ) (t : ℝ) :=
  ∑ i, p i * (u i * v i) * dslope exp 0 (t * v i)

theorem score_zero (p u v : I → ℝ) : score p u v 0 = ∑ i, p i * u i := by
  simp [score]

theorem score_neg (p u v : I → ℝ) (t : ℝ) :
    score p (-u) (-v) t = -score p u v (-t) := by
  simp [score, Finset.sum_neg_distrib]

theorem score_smul (p u v : I → ℝ) (t c : ℝ) :
    score (c • p) u v t = c * score p u v t := by
  simp only [score, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem add_secant (p u v : I → ℝ) (t : ℝ) :
    score p u v t = score p u v 0 + t * secant p u v t := by
  rw [score_zero, score, secant, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he := sub_smul_dslope exp 0 (t * v i)
  rw [sub_zero, smul_eq_mul, exp_zero] at he
  linear_combination -p i * u i * he

theorem secant_zero (p u v : I → ℝ) : secant p u v 0 = sensitivity p u v := by
  simp only [secant, zero_mul, dslope_same, Real.deriv_exp, exp_zero, mul_one, sensitivity]

theorem secant_tendsto {w : α → I → ℝ} {t : α → ℝ} (hw : ∀ i, Tendsto (fun x => w x i) l (𝓝 (p i)))
    (ht : Tendsto t l (𝓝 0)) (u v : I → ℝ) :
    Tendsto (fun x => secant (w x) u v (t x)) l (𝓝 (sensitivity p u v)) := by
  have hc : ContinuousAt (dslope exp 0) 0 :=
    continuousAt_dslope_same.mpr (hasDerivAt_exp _).differentiableAt
  rw [← secant_zero]
  simp only [secant, zero_mul]
  exact tendsto_finsetSum _ fun i _ => ((hw i).mul_const _).mul
    (hc.tendsto.comp (by simpa only [zero_mul] using ht.mul_const (v i)))

namespace Crosses
variable (h : Crosses p u v)

include h

theorem sensitivity_pos : 0 < sensitivity p u v := by
  obtain ⟨i, hi, hu, hv⟩ := h.high
  exact Finset.sum_pos' (fun j _ => mul_nonneg (h.nonneg j) (h.direction j))
    ⟨i, Finset.mem_univ i, mul_pos hi (mul_pos hu hv)⟩

omit [Fintype I] in
theorem mono_term (i : I) {s t : ℝ} (hst : s ≤ t) :
    p i * u i * exp (s * v i) ≤ p i * u i * exp (t * v i) := by
  have hp := h.nonneg i
  have he := h.direction i
  rcases lt_trichotomy (u i) 0 with hu|hu|hu
  · have hv := nonpos_of_mul_nonneg_right he hu
    exact mul_le_mul_of_nonpos_left (exp_le_exp.mpr (mul_le_mul_of_nonpos_right hst hv))
      (mul_nonpos_of_nonneg_of_nonpos hp hu.le)
  · simp [hu]
  have hv := nonneg_of_mul_nonneg_right he hu
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hst hv))
    (mul_nonneg hp hu.le)

theorem strict : StrictMono (score p u v) := by
  intro s t hst
  obtain ⟨i, hi, hu, hv⟩ := h.high
  exact Finset.sum_lt_sum (fun j _ => h.mono_term j hst.le)
    ⟨i, Finset.mem_univ _, mul_lt_mul_of_pos_left
      (exp_lt_exp.mpr (mul_lt_mul_of_pos_right hst hv)) (mul_pos hi hu)⟩

theorem high_limit : Tendsto (score p u v) atTop atTop := by
  classical
  obtain ⟨i, hi, hu, hv⟩ := h.high
  have he : Tendsto (fun t : ℝ => p i * u i * exp (t * v i)) atTop atTop :=
    (tendsto_exp_atTop.comp (tendsto_id.atTop_mul_const hv)).const_mul_atTop (mul_pos hi hu)
  refine tendsto_atTop_mono' atTop ?_ (he.atTop_add (tendsto_const_nhds
    (x := ∑ j ∈ Finset.univ.erase i, p j * u j * exp (0 * v j))))
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [score, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  exact add_le_add le_rfl (Finset.sum_le_sum fun j _ => h.mono_term j ht)

theorem root_exists : ∃ t, score p u v t = 0 := by
  obtain ⟨x, hx⟩ := (h.neg.high_limit.eventually_gt_atTop 0).exists
  obtain ⟨y, hy⟩ := (h.high_limit.eventually_gt_atTop 0).exists
  rw [score_neg, neg_pos] at hx
  exact intermediate_value_univ (-x) y (show Continuous (score p u v) by unfold score; fun_prop)
    ⟨hx.le, hy.le⟩

theorem root : score p u v (cut p u v) = 0 := invFun_eq h.root_exists

theorem below {t : ℝ} : score p u v t < 0 ↔ t < cut p u v :=
  h.root ▸ h.strict.lt_iff_lt

theorem above {t : ℝ} : 0 < score p u v t ↔ cut p u v < t :=
  h.root ▸ h.strict.lt_iff_lt

theorem eq {t : ℝ} : score p u v t = 0 ↔ t = cut p u v :=
  h.root ▸ h.strict.injective.eq_iff

theorem unique : ∃! t, score p u v t = 0 :=
  ⟨_, h.root, fun _ ht => h.eq.mp ht⟩

theorem cut_tendsto {w : α → I → ℝ} (hw : ∀ i, Tendsto (fun x => w x i) l (𝓝 (p i)))
    (he : ∀ᶠ x in l, Crosses (w x) u v) :
    Tendsto (fun x => cut (w x) u v) l (𝓝 (cut p u v)) := by
  have ht (t : ℝ) : Tendsto (fun x => score (w x) u v t) l (𝓝 (score p u v t)) :=
    tendsto_finsetSum _ fun i _ => ((hw i).mul_const _).mul_const _
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun a ha => ?_⟩
  · filter_upwards [he, (ht a).eventually (gt_mem_nhds (h.below.mpr ha))] with x hx hg
    exact hx.below.mp hg
  filter_upwards [he, (ht a).eventually (lt_mem_nhds (h.above.mpr ha))] with x hx hg
  exact hx.above.mp hg

/-- Exact until the secant is replaced by its limit. -/
theorem displacement :
    cut p u v * secant p u v (cut p u v) = -score p u v 0 := by
  have ht := h.root
  rw [add_secant] at ht
  linarith

end Crosses

private theorem positive_side (hp : ∀ i, 0 ≤ p i) (hz : ∑ i, p i * u i = 0)
    (hu : ∃ i, 0 < p i ∧ u i ≠ 0) : ∃ i, 0 < p i ∧ 0 < u i := by
  by_contra! he
  have hle (i : I) : p i * u i ≤ 0 := by
    rcases (hp i).eq_or_lt with hi|hi
    · rw [← hi, zero_mul]
    exact mul_nonpos_of_nonneg_of_nonpos hi.le (he i hi)
  obtain ⟨i, hi, hx⟩ := hu
  exact (Finset.sum_neg' (s := Finset.univ) (f := fun i => p i * u i) (fun j _ => hle j)
    ⟨i, Finset.mem_univ _, mul_neg_of_pos_of_neg hi ((he i hi).lt_of_ne hx)⟩).ne hz

/-- Tilting by the signed advantage itself needs no extra directional
hypothesis, provided the leading decision is tied and nontrivial. -/
theorem canonical (hp : ∀ i, 0 ≤ p i) (hz : ∑ i, p i * u i = 0)
    (hu : ∃ i, 0 < p i ∧ u i ≠ 0) : Crosses p u u := by
  obtain ⟨i, hi, hx⟩ := positive_side hp hz hu
  obtain ⟨j, hj, hy⟩ := positive_side (u := -u) hp (by simp [hz])
    (hu.imp fun i h => ⟨h.1, neg_ne_zero.mpr h.2⟩)
  exact ⟨hp, fun j => mul_self_nonneg _, ⟨i, hi, hx, hx⟩,
    ⟨j, hj, neg_pos.mp hy, neg_pos.mp hy⟩⟩

omit [Fintype I] in
/-- Common scaling does not affect the decision boundary. -/
theorem Crosses.rescale (h : Crosses p u v) {c : ℝ} (hc : 0 < c) :
    Crosses (c • p) u v :=
  ⟨fun i => mul_nonneg hc.le (h.nonneg i), h.direction,
    h.high.imp fun _ hi => ⟨mul_pos hc hi.1, hi.2⟩,
    h.low.imp fun _ hi => ⟨mul_pos hc hi.1, hi.2⟩⟩

theorem Crosses.cut_rescale (h : Crosses p u v) {c : ℝ} (hc : 0 < c) :
    cut (c • p) u v = cut p u v := by
  symm
  rw [← (h.rescale hc).eq, score_smul, h.root, mul_zero]

/-- The signed boundary slope near any tie, along arbitrary
families of weights. The identity continues to hold at exact ties. -/
theorem Crosses.cut_expansion (h : Crosses p u v) (hz : score p u v 0 = 0)
    {w : α → I → ℝ} (hw : ∀ i, Tendsto (fun x => w x i) l (𝓝 (p i)))
    (he : ∀ᶠ x in l, Crosses (w x) u v) :
    ∃ f : α → ℝ, Tendsto f l (𝓝 (sensitivity p u v)) ∧
      ∀ᶠ x in l, cut (w x) u v = -score (w x) u v 0 / f x := by
  have ht := h.cut_tendsto hw he
  rw [← h.eq.mp hz] at ht
  have hs := secant_tendsto hw ht u v
  refine ⟨_, hs, ?_⟩
  filter_upwards [he, hs.eventually_const_lt h.sensitivity_pos] with x hx hp
  exact (eq_div_iff hp.ne').mpr hx.displacement

/-- An exact model-independent formula for a binary partition.
The tilt adds opposite log weights to the two sides. -/
theorem Crosses.binary (h : Crosses p u v)
    (hv : ∀ i, v i = 0 ∨ v i = 1 ∨ v i = -1) (hu : ∀ i, v i = 0 → u i = 0) :
    cut p u v =
      log ((∑ i, if v i = -1 then p i * -u i else 0) /
        (∑ i, if v i = 1 then p i * u i else 0)) / 2 := by
  let a := ∑ i, if v i = -1 then p i * -u i else 0
  let b := ∑ i, if v i = 1 then p i * u i else 0
  let t := cut p u v
  have hr : b * exp t - a * exp (-t) = score p u v t := by
    unfold b a score
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases hv i with he|he|he
    · simp [he, hu i he]
    · norm_num [he]
    norm_num [he]
  have hb : 0 < b := by
    obtain ⟨i, hi, ht, hx⟩ := h.high
    refine Finset.sum_pos' (fun j _ => ?_) ⟨i, Finset.mem_univ _, ?_⟩
    · split
      · next he =>
        have hd := h.direction j
        rw [he, mul_one] at hd
        exact mul_nonneg (h.nonneg _) hd
      exact le_rfl
    rw [ite_eq_left (show v i = 1 by rcases hv i with h|h|h <;> linarith)]
    exact mul_pos hi ht
  rw [show score p u v t = 0 from h.root, sub_eq_zero, exp_neg, ← div_eq_mul_inv,
    eq_div_iff (exp_pos _).ne', mul_assoc, ← exp_add] at hr
  have he := congrArg log (eq_div_iff hb.ne' |>.mpr ((mul_comm _ _).trans hr))
  rw [log_exp] at he
  exact (eq_div_iff two_ne_zero).mpr (by rw [mul_two]; exact he)

section Posterior

variable [Nonempty I]

def shifted (F v : I → ℝ) (t : ℝ) (i : I) := F i - t * v i

def advantage (F u v : I → ℝ) (t : ℝ) := ∑ i, u i * posterior (shifted F v t) i

def threshold (F u v : I → ℝ) := cut (posterior F).prob u v

theorem continuous_posterior : Continuous (fun F : I → ℝ => (posterior F).prob) := by
  apply continuous_pi
  intro i
  simp only [posterior_apply]
  exact (show Continuous (fun F : I → ℝ => exp (-F i)) by fun_prop).div
    (by fun_prop) fun F => (partition_pos F).ne'

theorem advantage_eq (F u v : I → ℝ) (t : ℝ) :
    advantage F u v t = score (posterior F).prob u v t /
      ((∑ j, exp (-shifted F v t j)) / (∑ j, exp (-F j))) := by
  unfold advantage score
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [posterior_apply, posterior_apply, shifted, neg_sub, sub_eq_add_neg, exp_add]
  have := partition_pos F
  have := partition_pos (shifted F v t)
  field_simp

variable (h : Crosses p u v)
include h

theorem Crosses.continuous_threshold : Continuous (fun F => threshold F u v) :=
  continuous_iff_continuousAt.mpr fun F => (h.positive (posterior_pos F)).cut_tendsto
    (fun i => ((continuous_apply i).comp continuous_posterior).tendsto F)
    (.of_forall fun E => h.positive (posterior_pos E))

/-- At every finite sample, for every prior tilt, the strict
preferences and the indifference point are all determined by the cut. -/
theorem Crosses.posterior_switch (F : I → ℝ) (t : ℝ) :
    (advantage F u v t < 0 ↔ t < threshold F u v) ∧
    (advantage F u v t = 0 ↔ t = threshold F u v) ∧
    (0 < advantage F u v t ↔ threshold F u v < t) := by
  have hp := div_pos (partition_pos (shifted F v t)) (partition_pos F)
  have he := h.positive (posterior_pos F)
  rw [advantage_eq, div_lt_iff₀ hp, lt_div_iff₀ hp, zero_mul, div_eq_zero_iff, or_iff_left hp.ne']
  exact ⟨he.below, he.eq, he.above⟩

end Posterior
end Rati.SLT.Phase.ReadoutThreshold

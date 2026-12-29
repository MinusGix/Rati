/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.OpposedScore
import Rati.Learning.ThresholdLoss

/-! # Threshold rules attain the order of binary decision risk

For any affine gap, there is a deterministic threshold on a sum
of individual scores with expected regret at most twice the
largest stake of a close opposed pair. This is uniform in the
payoffs, including when the boundary approaches an endpoint.
-/

noncomputable section
namespace Rati.Learning.Experiments.Panels
open Rati.Math Triangular Set Real

variable {I W : Type*} [Fintype I] {Y : I → Type*} [∀ i, Fintype (Y i)]
    {p : ∀ i, W → ProbDist (Y i) ℝ} {N : I → ℕ} {x y : W} {g : W → ℝ}
variable {u : W → Bool → ℝ} {r t : ℝ}
open Filter
open scoped Topology

omit [Fintype I] in
theorem finite_loss_limit {A : Type*} [Finite A] {P : A → Prop} {L : A → W → ℝ}
    (h : ∀ t > r, ∃ a, P a ∧ ∀ x, L a x ≤ t) : ∃ a, P a ∧ ∀ x, L a x ≤ r := by
  by_contra! hn
  have hb : ∀ᶠ t in 𝓝[>] r, ∀ a, P a → ∃ x, t < L a x := by
    refine eventually_all.mpr fun a => ?_
    by_cases ha : P a
    swap
    · exact .of_forall fun _ he => (ha he).elim
    obtain ⟨x, hx⟩ := hn a ha
    filter_upwards [Ioo_mem_nhdsGT hx] with t ht
    exact fun _ => ⟨x, ht.2⟩
  have he : ∀ᶠ t in 𝓝[>] r, r < t := self_mem_nhdsWithin
  obtain ⟨t, ht, hall⟩ := (he.and hb).exists
  obtain ⟨a, ha, hl⟩ := h t ht
  obtain ⟨x, hx⟩ := hall a ha
  exact hx.not_ge (hl x)

def IsThreshold (N : I → ℕ) (d : Data N Y → Bool) : Prop :=
  ∃ s : (Σ i, Y i) → ℝ, ∃ c t : ℝ, (∀ j, s j ∈ Icc (-1 : ℝ) 1) ∧
    ∀ w, d w = thresholdAction (c + t * total N s w)

omit [∀ i, Fintype (Y i)] in
theorem threshold_const (N : I → ℕ) (b : Bool) :
    IsThreshold (Y := Y) N (fun _ => b) := by
  refine ⟨0, if b then 1 else -1, 0, fun j => ?_, fun w => ?_⟩
  · norm_num
  cases b <;> norm_num [thresholdAction]

variable [TopologicalSpace W] {M : Mixtures W} [CompactSpace W] [Nonempty W] [DecidableEq I]

omit [Nonempty W] in
theorem binary_rule_of_bound (N : I → ℕ) (hp : ContinuousLaws p) (ha : AffineLaws M p)
    (hg : Continuous (payoffGap u true false)) (hm : M.Affine (payoffGap u true false))
    (hr' : 0 < r) (hrt : r ≤ t)
    (hD : ∀ v w, r ≤ payoffGap u true false v → payoffGap u true false w ≤ -r →
      payoffGap u true false v - payoffGap u true false w ≤ t * separation N p v w) :
    ∃ d : Data N Y → Bool, IsThreshold N d ∧
      ∀ x, (joint N p x).expect (fun w => actionRegret u x (d w)) ≤ t := by
  let g := payoffGap u true false
  have ht := hr'.trans_le hrt
  by_cases hx : ∃ x, r ≤ g x
  swap
  · push Not at hx
    refine ⟨_, threshold_const N false, fun x => ?_⟩
    rw [ProbDist.expect_const, actionRegret, finMax_bool, sub_le_iff_le_add, max_le_iff]
    have he : u x true - u x false < r := hx x
    constructor <;> linarith only [he, ht, hrt]
  by_cases hy : ∃ y, g y ≤ -r
  swap
  · push Not at hy
    refine ⟨_, threshold_const N true, fun x => ?_⟩
    rw [ProbDist.expect_const, actionRegret, finMax_bool, sub_le_iff_le_add, max_le_iff]
    have he : -r < u x true - u x false := hy x
    constructor <;> linarith only [he, ht, hrt]
  obtain ⟨v, hv⟩ := hx
  obtain ⟨w, hw⟩ := hy
  obtain ⟨s, c, hs, h₁, h₂⟩ := opposed_score_of_bound N hp ha hg hm
    ht.le hD hv hw
  refine ⟨fun a => thresholdAction (c + 2*t * total N s a),
    ⟨s, c, 2*t, hs, fun _ => rfl⟩, fun x => ?_⟩
  refine threshold_loss _ ht (total_variance N p x s) ?_ ?_
  · rw [total_mean]
    intro h
    exact h₁ x (by linarith only [h, hrt])
  rw [total_mean]
  intro h
  exact h₂ x (by linarith only [h, hrt])

theorem binary_rule_strict (N : I → ℕ) (hp : ContinuousLaws p) (ha : AffineLaws M p)
    (hg : Continuous (payoffGap u true false)) (hm : M.Affine (payoffGap u true false))
    (hr : opposition N p (payoffGap u true false) < r) :
    ∃ d : Data N Y → Bool, IsThreshold N d ∧
      ∀ x, (joint N p x).expect (fun w => actionRegret u x (d w)) ≤ 2*r := by
  have hr' := (opposition_nonneg N hp hg).trans_lt hr
  exact binary_rule_of_bound N hp ha hg hm hr' (by linarith)
    fun _ _ => opposed_separation N hp ha hg hm hr

theorem binary_rule (N : I → ℕ) (hp : ContinuousLaws p) (ha : AffineLaws M p)
    (hg : Continuous (payoffGap u true false)) (hm : M.Affine (payoffGap u true false)) :
    ∃ d : Data N Y → Bool, IsThreshold N d ∧
      ∀ x, (joint N p x).expect (fun w => actionRegret u x (d w)) ≤
        2 * opposition N p (payoffGap u true false) := by
  refine finite_loss_limit (P := IsThreshold N)
    (L := fun d x => (joint N p x).expect (fun w => actionRegret u x (d w))) fun t ht => ?_
  obtain ⟨d, hd, h⟩ := binary_rule_strict N hp ha hg hm
    (r := t / 2) (by linarith only [ht])
  exact ⟨d, hd, fun x => (h x).trans_eq (by ring)⟩

end Rati.Learning.Experiments.Panels

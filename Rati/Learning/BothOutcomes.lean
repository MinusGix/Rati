/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.WeightedPairs

/-!
# When both faces can be approached

The two bounded nonnegative scores already imply the quadratic
comparison. The scores need not be complements, and their sum is
not assumed to be bounded by the rate.
-/

noncomputable section
namespace Rati.Learning.SampleConversion
open Set Real Filter Topology CountSimulation Channel.MixtureBudget ProbDist

open Rati.Math.Triangular

variable {Θ A : Type*} [Fintype A] {K : Channel Θ A ℝ} {U : Channel Θ Bool ℝ}
    {r : ℝ} {M N : ℕ → ℕ}

theorem split_cost {u v a b f g : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hf : f ∈ Icc (0 : ℝ) r) (hg : g ∈ Icc (0 : ℝ) r) (hab : a * b ≤ 0) :
    -(r * term u v) ≤ f * cost a u v + g * cost b u v := by
  rcases (hf.1.trans hf.2).eq_or_lt with hr|hr
  · rw [show f = 0 by linarith [hf.1,hf.2],show g = 0 by linarith [hg.1,hg.2],← hr]
    simp
  let s := a*f + b*g
  have hs : s^2 ≤ r * (a^2*f + b^2*g) := by
    unfold s
    linarith only [mul_nonpos_of_nonpos_of_nonneg hab (mul_nonneg hf.1 hg.1),
      mul_le_mul_of_nonneg_left hf.2 (mul_nonneg (sq_nonneg a) hf.1),
      mul_le_mul_of_nonneg_left hg.2 (mul_nonneg (sq_nonneg b) hg.1)]
  have he : r * cost (s/r) u v = (u+v) * (s^2/r) + 2 * (v-u) * s := by
    unfold cost
    field_simp
    ring
  have hl := mul_le_mul_of_nonneg_left (cost_lower hu hv (s/r)) hr.le
  rw [he] at hl
  have ht := mul_le_mul_of_nonneg_left ((div_le_iff₀' hr).mpr hs) (add_nonneg hu hv)
  unfold cost
  unfold s at hl ht
  linarith only [hl,ht]

theorem sum_cost (P Q : ProbDist A ℝ) (a : ℝ) (f : A → ℝ) :
    ∑ i, f i * cost a (P i) (Q i) = cost a (P.expect f) (Q.expect f) := by
  unfold cost
  rw [expect,expect,Finset.sum_mul,Finset.sum_mul,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem opposite_votes (P Q : ProbDist Bool ℝ) :
    vote (P true) (Q true) * vote (P false) (Q false) ≤ 0 := by
  rw [vote,vote,div_mul_div_comm]
  refine div_nonpos_of_nonpos_of_nonneg ?_ (mul_nonneg
    (add_nonneg (P.nonneg _) (Q.nonneg _)) (add_nonneg (P.nonneg _) (Q.nonneg _)))
  rw [complement,complement]
  linarith only [sq_nonneg (P true - Q true)]

theorem comparison_of_tables (h : ∀ j, Table K U j r) : Comparison K U r := by
  obtain ⟨f,hf,he⟩ := h true
  obtain ⟨g,hg,hh⟩ := h false
  intro x y
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    split_cost ((K x).nonneg i) ((K y).nonneg i) (hf i) (hg i) (opposite_votes (U x) (U y))
  rw [Finset.sum_add_distrib,Finset.sum_neg_distrib,← Finset.mul_sum,
    sum_cost, sum_cost, he, he, hh, hh, cost_vote ((U x).nonneg true) ((U y).nonneg true),
    cost_vote ((U x).nonneg false) ((U y).nonneg false)] at hs
  rw [triangular, Fintype.sum_bool,triangular]
  linarith only [hs]

/-- Here only the weighted acceptance tests remain. -/
theorem both_iff [Nonempty Θ] (ha : JointlyAffine K U)
    (hu : ∀ j, ∀ d > 0, ∃ x, U x j < d) (hr : 0 ≤ r)
    (hn : Tendsto N atTop atTop) (hs : AtLeast M N r)
    (hm : ∀ c > r, ∃ᶠ i in atTop, (M i : ℝ) / N i ≤ c) :
    Vanishing K U M N ↔ ∀ j, Weighted K U j r := by
  rw [pair_iff ha hr hn hs hm]
  exact ⟨fun h j => h.2 j (hu j),fun h =>
    ⟨comparison_of_tables (fun j => (h j).table ha hr),fun j _ => h j⟩⟩

/-- When one target cell can be arbitrarily rare, simulating an
equally long stream to vanishing error requires exact simulation
of a single reading. The reverse holds on every family. -/
theorem equal_samples {j : Bool} (ha : JointlyAffine K U)
    (hu : ∀ d > 0, ∃ x, U x j < d) (hn : Tendsto N atTop atTop) :
    Vanishing K U N N ↔ K.BlackwellDominates U := by
  constructor
  · intro h
    have hj : ∀ c > (1:ℝ), ∃ᶠ i in atTop, (N i : ℝ) / N i ≤ c := by
      intro c hc
      apply Eventually.frequently
      filter_upwards [hn.eventually (eventually_gt_atTop 0)] with i hi
      rw [div_self (by positivity)]
      exact hc.le
    rcases h.boundary ha hn zero_le_one hj j with ⟨d,hd,he⟩|ht
    · obtain ⟨x,hx⟩ := hu d hd
      exact False.elim (hx.not_ge (he x))
    have hb : Table K (Rare.orient U j) true 1 := by
      simpa only [Table,Rare.orient_true] using ht
    obtain ⟨V,hv,he⟩ := Rare.unit_source hb zero_lt_one
    have hx : V = Rare.orient U j := by
      ext x b
      cases b <;> simp [he,complement]
    rw [hx] at hv
    exact hv.trans (Rare.restore U j)
  intro h ε he
  filter_upwards with i
  exact relax (Channel.simulates_zero.mpr (h.iid (N i))) he.le

end Rati.Learning.SampleConversion

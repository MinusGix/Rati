/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.WeightedBlocks

/-! # Extending a block estimate to every subsequence

Suppose a report stays near one target from the start of a block
through the end of the next. Every sufficiently late observation
then has almost all past weight in an interval of nearly identical
reports. A subsequence can be chosen after seeing the history.
-/

noncomputable section
namespace Rati.Learning.Occupation
open MeasureTheory Filter Set Tube
open scoped ENNReal Topology

variable {w : ℕ → ℝ} {p : ℕ → Prop} {E F : Type*} [MetricSpace E] [MetricSpace F]
  {X : ℕ → E} {Y : ℕ → F} {a : E} {b : F} {f : E → F} {ε : ℝ}

namespace Blocks
variable {A : Blocks} {φ : ℕ → ℕ} {y : ℕ → E}

def Overlap (A : Blocks) (X y : ℕ → E) :=
  ∀ ε > (0 : ℝ), ∀ᶠ j in atTop, ∀ n ∈ Icc (A.start j) (A.finish (j + 1)), dist (X n) (y j) < ε

/-- The most recent complete block, defaulting to zero initially. -/
def stage (A : Blocks) (n : ℕ) :=
  if h : A.finish 0 ≤ n then (A.strict.tendsto_atTop.exists_le_lt_succ h).choose else 0

theorem stage_bounds {n : ℕ} (hn : A.finish 0 ≤ n) :
    A.finish (A.stage n) ≤ n ∧ n < A.finish (A.stage n + 1) := by
  rw [stage, dite_eq_left hn]
  exact (A.strict.tendsto_atTop.exists_le_lt_succ hn).choose_spec.2

theorem stage_top (A : Blocks) : Tendsto A.stage atTop atTop := by
  refine tendsto_atTop.mpr fun j => ?_
  filter_upwards [eventually_ge_atTop (A.finish j)] with n hn
  have hh := stage_bounds ((A.strict.monotone (Nat.zero_le j)).trans hn)
  exact Nat.le_of_lt_succ (A.strict.lt_iff_lt.mp (hn.trans_lt hh.2))

def along (A : Blocks) (hφ : StrictMono φ) : Blocks :=
  ⟨fun i => min (φ i) (A.start (A.stage (φ i))), φ, fun _ => min_le_left _ _, hφ⟩

theorem Dominates.along (h : A.Dominates w) (hφ : StrictMono φ) :
    (A.along hφ).Dominates w := by
  have hs := A.stage_top.comp hφ.tendsto_atTop
  have hm : Monotone (mass w) := monotone_nat_of_le_succ fun i => by
    rw [mass_succ]
    exact le_add_of_nonneg_right (h.weights.nonneg _)
  refine ⟨h.weights, squeeze_zero' (Eventually.of_forall fun _ =>
    div_nonneg (mass_nonneg h.weights.nonneg _) (mass_nonneg h.weights.nonneg _)) ?_
    (h.ratio.comp hs)⟩
  filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop (A.finish 0)),
    (A.strict.tendsto_atTop.comp hs).eventually h.weights.positive] with i hi hp
  exact div_le_div₀ (mass_nonneg h.weights.nonneg _) (hm (min_le_right _ _))
    hp (hm (stage_bounds hi).1)

theorem Overlap.near (h : A.Overlap X y) (hφ : StrictMono φ)
    (ha : Tendsto (X ∘ φ) atTop (𝓝 a)) : (A.along hφ).Near X a := by
  intro ε he
  have hd : 0 < ε / 3 := by positivity
  filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop (A.finish 0)),
    (A.stage_top.comp hφ.tendsto_atTop).eventually (h _ hd),
    Metric.tendsto_nhds.mp ha _ hd] with i hi hh ht n hn
  obtain ⟨hl, hu⟩ := stage_bounds hi
  have hx := (A.ordered _).trans hl
  change n ∈ Icc (min (φ i) (A.start (A.stage (φ i)))) (φ i) at hn
  rw [min_eq_right hx] at hn
  have ha := hh (φ i) ⟨hx, hu.le⟩
  have hb := hh n ⟨hn.1, hn.2.trans hu.le⟩
  dsimp only [Function.comp_apply] at ha hb ht
  rw [dist_comm] at ha
  exact (dist_triangle _ (y (A.stage (φ i))) _).trans_lt
    (by linarith only [ha, hb, ht, dist_triangle (y (A.stage (φ i))) (X (φ i)) a])


theorem along_top (ht : Tendsto A.start atTop atTop) (hφ : StrictMono φ) :
    Tendsto (A.along hφ).start atTop atTop := by
  refine tendsto_atTop.mpr fun k => ?_
  filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop k),
    (ht.comp (A.stage_top.comp hφ.tendsto_atTop)).eventually (eventually_ge_atTop k)]
    with i hi hh
  exact le_min hi hh

/-- Uniformly late blocks preserve a vanishing approximation error. -/
theorem Near.transfer {Z : ℕ → E} (h : A.Near X a) (ht : Tendsto A.start atTop atTop)
    (he : Tendsto (fun n => dist (Z n) (X n)) atTop (𝓝 0)) : A.Near Z a := by
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (he.eventually (gt_mem_nhds (half_pos hε)))
  filter_upwards [ht.eventually (eventually_ge_atTop N), h _ (half_pos hε)] with j hj hh n hn
  exact (dist_triangle _ (X n) _).trans_lt
    ((add_lt_add (hN _ (hj.trans hn.1)) (hh _ hn)).trans_eq (add_halves ε))


/-- Approach a boundary point through a prescribed open set. This
selection can be made before choosing any of the averaging weights. -/
theorem approach {s : Set E} (hs : IsOpen s) (ha : a ∈ closure s)
    (hh : ∀ x ∈ s, ∃ φ : ℕ → ℕ, ∃ hφ : StrictMono φ, (A.select hφ).Near X x) :
    ∃ ψ : ℕ → ℕ, ∃ hψ : StrictMono ψ, (A.select hψ).Near X a ∧
      ∀ j, ∀ i ∈ Icc (A.start (ψ j)) (A.finish (ψ j)), X i ∈ s := by
  let δ (j : ℕ) := (1 : ℝ) / (j + 1)
  have hc (j : ℕ) : ∃ k ≥ j, ∀ i ∈ Icc (A.start k) (A.finish k),
      X i ∈ s ∩ Metric.ball a (δ j) := by
    obtain ⟨x, hx, hd⟩ := Metric.mem_closure_iff.mp ha _ (show 0 < δ j by unfold δ; positivity)
    obtain ⟨φ, hφ, he⟩ := hh x hx
    have hv := he.eventually (P := fun y => y ∈ s ∩ Metric.ball a (δ j))
      (inter_mem (hs.mem_nhds hx) (Metric.isOpen_ball.mem_nhds (Metric.mem_ball'.mpr hd)))
    obtain ⟨k, hk, hu⟩ := ((hφ.tendsto_atTop.eventually (eventually_ge_atTop j)).and hv).exists
    exact ⟨φ k, hk, hu⟩
  choose f hf hg using hc
  obtain ⟨φ, hφ, hh⟩ := strictMono_subseq_of_id_le hf
  refine ⟨_, hh, fun ε he => ?_, fun j i hi => (hg _ i hi).1⟩
  have ht : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [(ht.comp hφ.tendsto_atTop).eventually (gt_mem_nhds he)] with j hj i hi
  exact (Metric.mem_ball.mp (hg (φ j) i hi).2).trans hj

end Blocks
end Rati.Learning.Occupation

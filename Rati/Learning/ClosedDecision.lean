/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
module

public import Mathlib.Topology.MetricSpace.Basic

/-!
# Learning a discontinuous decision from a shrinking error bound

A map of the first Lebesgue class pulls open sets back to countable
unions of relatively closed sets. If its image is separable, the
preimages of countably many balls give a single sequence of closed
sets resolving the decision to every positive precision.

At time n impose the longest feasible initial segment of these tests.
For every fixed segment, the true parameter eventually satisfies it.
This works even for discrete targets, where approximation by continuous
maps into the target may be impossible.
-/

@[expose] public section
noncomputable section

namespace Rati.Learning

open Filter Set TopologicalSpace
open scoped Topology

variable {W Y : Type*} [MetricSpace W] [MetricSpace Y] {S : Set W} {g : W → Y}

/-- Every open decision region has a relatively Fσ preimage. -/
def LebesgueOneOn (g : W → Y) (S : Set W) : Prop :=
  ∀ U : Set Y, IsOpen U → ∃ C : ℕ → Set W, (∀ i, IsClosed (C i)) ∧
    ∀ w ∈ S, g w ∈ U ↔ ∃ i, w ∈ C i

theorem LebesgueOneOn.resolves (hg : LebesgueOneOn g S)
    (hs : IsSeparable (g '' S)) (hne : S.Nonempty) :
    ∃ C : ℕ → Set W, (∀ i, IsClosed (C i)) ∧ ∀ w ∈ S, ∀ ε : ℝ, 0 < ε →
      ∃ i, w ∈ C i ∧ ∀ z ∈ S, z ∈ C i → dist (g z) (g w) < ε := by
  obtain ⟨D, hd, hm⟩ := hs
  have : Countable D := hd
  have : Nonempty D := by
    obtain ⟨u, hu⟩ := hne
    obtain ⟨q, hq, _⟩ := Metric.mem_closure_iff.mp (hm (mem_image_of_mem _ hu)) 1 zero_lt_one
    exact ⟨q, hq⟩
  let r (n : ℕ) := (1 : ℝ) / (n + 1)
  choose F hc hf using fun (q : D) (n : ℕ) =>
    hg (Metric.ball (q : Y) (r n)) Metric.isOpen_ball
  obtain ⟨p, hp⟩ := exists_surjective_nat (D × ℕ × ℕ)
  refine ⟨fun i => F (p i).1 (p i).2.1 (p i).2.2, fun i => hc _ _ _, ?_⟩
  intro w hw ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hε)
  have hr : r n < ε / 2 := hn
  obtain ⟨q, hq, he⟩ := Metric.mem_closure_iff.mp
    (hm (mem_image_of_mem _ hw)) (r n) (by unfold r; positivity)
  obtain ⟨k, hk⟩ := (hf ⟨q, hq⟩ n w hw).mp he
  obtain ⟨i, hi⟩ := hp (⟨q, hq⟩, n, k)
  refine ⟨i, ?_⟩
  simp only [hi]
  refine ⟨hk, fun z hz h => ?_⟩
  have ht : dist (g z) q < r n := (hf ⟨q, hq⟩ n z hz).mpr ⟨k, h⟩
  exact (dist_triangle_right _ _ q).trans_lt (by linarith only [hr, he, ht])

namespace ClosedDecision

variable (C : ℕ → Set W)

def possible (r : ℝ) (z : W) (i : ℕ) := ∃ u ∈ C i, dist z u ≤ r

def accepts (S : Set W) (r : ℝ) (z : W) (k : ℕ) (w : W) :=
  w ∈ S ∧ ∀ i < k, possible C r z i → w ∈ C i

variable (hne : S.Nonempty)
open Classical in
theorem longest (r : ℝ) (z : W) (n : ℕ) (hne : S.Nonempty) :
    ∃ w ∈ S, ∀ k ≤ n, (∃ u, accepts C S r z k u) → accepts C S r z k w := by
  let P (k : ℕ) := ∃ u, accepts C S r z k u
  have hp : P 0 := ⟨hne.choose, hne.choose_spec, fun i hi => by omega⟩
  obtain ⟨w, hw, he⟩ := Nat.findGreatest_spec (P := P) (Nat.zero_le n) hp
  exact ⟨w, hw, fun _ hk h => ⟨hw, fun i hi => he i (hi.trans_le (Nat.le_findGreatest hk h))⟩⟩

def select (hne : S.Nonempty) (r : ℝ) (z : W) (n : ℕ) := (longest C r z n hne).choose

theorem select_mem (r : ℝ) (z : W) (n : ℕ) : select C hne r z n ∈ S :=
  (longest C r z n hne).choose_spec.1

variable {w : W} {r : ℕ → ℝ} {z : ℕ → W}

theorem true_eventually (hc : ∀ i, IsClosed (C i)) (hw : w ∈ S)
    (hr : Tendsto r atTop (𝓝 0)) (hz : ∀ᶠ n in atTop, dist (z n) w ≤ r n) (k : ℕ) :
    ∀ᶠ n in atTop, accepts C S (r n) (z n) k w := by
  suffices ht : ∀ᶠ n in atTop, ∀ i ∈ Iio k, possible C (r n) (z n) i → w ∈ C i from
    ht.mono fun _ he => ⟨hw, he⟩
  rw [eventually_all_finite (finite_Iio k)]
  intro i _
  by_cases hi : w ∈ C i
  · exact Eventually.of_forall fun _ _ => hi
  obtain ⟨ε, hε, he⟩ := Metric.isOpen_iff.mp (hc i).isOpen_compl w hi
  filter_upwards [hz, hr.eventually (gt_mem_nhds (half_pos hε))] with n hn ht
  rintro ⟨u, hu, hd⟩
  have ha : dist u w < ε :=
    (dist_triangle_left u w (z n)).trans_lt (by linarith only [hn, ht, hd])
  exact (he ha hu).elim

theorem eventually_mem (hc : ∀ i, IsClosed (C i)) (hw : w ∈ S)
    (hr : Tendsto r atTop (𝓝 0)) (hz : ∀ᶠ n in atTop, dist (z n) w ≤ r n)
    {i : ℕ} (hi : w ∈ C i) :
    ∀ᶠ n in atTop, select C hne (r n) (z n) n ∈ C i := by
  filter_upwards [true_eventually C hc hw hr hz (i + 1), hz,
    eventually_ge_atTop (i + 1)] with n hn he ht
  exact ((longest C _ _ n hne).choose_spec.2 _ ht ⟨w, hn⟩).2 i (Nat.lt_succ_self i) ⟨w, hi, he⟩

end ClosedDecision

theorem LebesgueOneOn.recover (hg : LebesgueOneOn g S)
    (hs : IsSeparable (g '' S)) (hne : S.Nonempty) {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) :
    ∃ D : ℕ → W → Y, ∀ w ∈ S, ∀ z : ℕ → W, (∀ᶠ n in atTop, dist (z n) w ≤ r n) →
      Tendsto (fun n => D n (z n)) atTop (𝓝 (g w)) := by
  obtain ⟨C, hc, he⟩ := hg.resolves hs hne
  refine ⟨fun n z => g (ClosedDecision.select C hne (r n) z n), fun w hw z hz => ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨i, hi, hh⟩ := he w hw ε hε
  filter_upwards [ClosedDecision.eventually_mem C hne hc hw hr hz hi] with n hn
  exact hh _ (ClosedDecision.select_mem C hne _ _ _) hn

end Rati.Learning

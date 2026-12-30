/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactGameCausal

/-!
# A uniform finite set of test worlds

Fix a finite list of bounded rational functions, a size cap
and a precision. There are finitely many sample points such that
every linear combination bounded by the cap on the samples takes
all its values within the given precision of its sample values.

The cap is on the combination itself. Its coefficients need
not be bounded, even modulo a fixed numerical tolerance.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Announcement

open BooleanFrontier
open Barrier (Solvent Family)
open Game (Funded Defeats Delayed Strategy High)
open Adaptive (Policy)
open Universal (FiniteUpside)

variable {Φ World C V I : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {D : ℕ → Set (Φ → ℚ)} {P Q H : Market Φ ℚ} {s : Set World}
  {p : Φ → ℚ} {a b : Gamble Φ ℚ} {n m i : ℕ} {c d K ε : ℚ}

def Limited (s : Set World) (f : World → ℚ) :=
  ∃ M : ℚ, 0 ≤ M ∧ ∀ w ∈ s, |f w| ≤ M

variable {f g : World → ℚ}

theorem Limited.const (s : Set World) (c : ℚ) : Limited s (fun _ => c) :=
  ⟨|c|, abs_nonneg _, fun _ _ => le_rfl⟩

theorem Limited.scale (h : Limited s f) (c : ℚ) : Limited s (fun w => c * f w) := by
  obtain ⟨M, nn, cap⟩ := h
  exact ⟨|c| * M, mul_nonneg (abs_nonneg _) nn, fun w hw => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (cap w hw) (abs_nonneg _)⟩

theorem Limited.add (h : Limited s f) (k : Limited s g) :
    Limited s (fun w => f w + g w) := by
  obtain ⟨A, nn, left⟩ := h
  obtain ⟨B, ok, right⟩ := k
  exact ⟨A+B, add_nonneg nn ok, fun w hw =>
    (abs_add_le ..).trans (add_le_add (left w hw) (right w hw))⟩

theorem Limited.sub (h : Limited s f) (k : Limited s g) :
    Limited s (fun w => f w - g w) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using h.add (k.scale (-1))

theorem Limited.code (h : Limited s f) (pos : 0 < ε) :
    ∃ (N : ℕ) (tag : World → Fin N),
      ∀ w ∈ s, ∀ v ∈ s, tag w = tag v → |f w - f v| ≤ ε := by
  obtain ⟨M, nn, cap⟩ := h
  obtain ⟨N, large⟩ := exists_nat_gt (2 * M / ε)
  let x (w) := (f w + M) / ε
  let tag (w) : Fin (N + 1) := ⟨min N ⌊x w⌋₊, Nat.lt_succ_of_le (min_le_left ..)⟩
  have sides (w) (hw : w ∈ s) : ((tag w).val : ℚ) ≤ x w ∧ x w < (tag w).val + (1:ℚ) := by
    obtain ⟨lo, hi⟩ := abs_le.mp (cap w hw)
    have low : 0 ≤ x w := div_nonneg (by linarith) pos.le
    have high : x w ≤ (N : ℚ) :=
      (div_le_div_of_nonneg_right (by linarith : f w + M ≤ 2 * M) pos.le).trans large.le
    have eq : (tag w).val = ⌊x w⌋₊ := min_eq_right (Nat.floor_le_of_le high)
    rw [eq]
    exact ⟨Nat.floor_le low, Nat.lt_floor_add_one _⟩
  refine ⟨N + 1, tag, fun w hw v hv eq => ?_⟩
  have first := sides w hw
  rw [eq] at first
  have last := sides v hv
  have both : |x w - x v| ≤ 1 :=
    abs_le.mpr ⟨by linarith only [first.1, last.2], by linarith only [first.2, last.1]⟩
  rw [show x w - x v = (f w - f v) / ε by unfold x; ring, abs_div, abs_of_pos pos,
    div_le_iff₀ pos, one_mul] at both
  exact both

theorem pivot (h : Limited s f) (live : s.Nonempty) :
    ∃ w ∈ s, ∃ t : World → ℚ, Limited s t ∧ ∀ v ∈ s, f w * t v = f v := by
  by_cases zero : ∀ w ∈ s, f w = 0
  · obtain ⟨w, hw⟩ := live
    exact ⟨w, hw, _, Limited.const _ 0, fun v hv => by rw [zero v hv, mul_zero]⟩
  push Not at zero
  obtain ⟨w, hw, nz⟩ := zero
  exact ⟨w, hw, _, h.scale (f w)⁻¹, fun v _ => mul_inv_cancel_left₀ nz _⟩

def mix (F : Finset I) (v : I → World → ℚ) (x : I → ℚ) (w : World) :=
  ∑ i ∈ F, x i * v i w

theorem partition (live : s.Nonempty) (F : Finset I) (v : I → World → ℚ)
    (bounded : ∀ i ∈ F, Limited s (v i)) (nn : 0 ≤ K) (pos : 0 < ε) :
    ∃ T : Finset World, (∀ w ∈ T, w ∈ s) ∧
    ∃ C : Type, Finite C ∧ ∃ tag : World → C,
      ∀ x, (∀ w ∈ T, |mix F v x w| ≤ K) →
        ∀ w ∈ s, ∀ y ∈ s, tag w = tag y → |mix F v x w - mix F v x y| ≤ ε := by
  classical
  induction F using Finset.induction_on generalizing K ε v with
  | empty =>
    exact ⟨∅, by simp, Unit, inferInstance, fun _ => (), fun _ _ _ _ _ _ _ => by
      simpa only [mix, sum_empty, sub_self, abs_zero] using pos.le⟩
  | @insert i F miss ih =>
    obtain ⟨u, hu, t, lim, eq⟩ := pivot (bounded i (mem_insert_self ..)) live
    let v' (j : I) (w : World) := v j w - v j u * t w
    have small (j) (hj : j ∈ F) : Limited s (v' j) :=
      (bounded j (mem_insert_of_mem hj)).sub (lim.scale _)
    have split (x : I → ℚ) (w) (hw : w ∈ s) :
        mix F v' x w = mix (insert i F) v x w - mix (insert i F) v x u * t w := by
      have drop : x i * v i w - x i * v i u * t w = 0 := by
        rw [mul_assoc, eq w hw, sub_self]
      simp only [mix, v', mul_sub, sum_sub_distrib, sum_insert miss, add_mul, sum_mul,
        ← mul_assoc]
      linarith only [drop]
    obtain ⟨M, mp, cap⟩ := lim
    have cost : 0 ≤ K + K * M := add_nonneg nn (mul_nonneg nn mp)
    obtain ⟨T, inside, C, finite, tag, stable⟩ := ih v' small cost (half_pos pos)
    obtain ⟨N, cell, close⟩ := Limited.code (f := t) ⟨M, mp, cap⟩
      (div_pos (half_pos pos) (by positivity : 0 < K + 1))
    refine ⟨insert u T, ?_, C × Fin N, inferInstance, fun w => (tag w, cell w), ?_⟩
    · intro w hw
      rcases mem_insert.mp hw with rfl | hit
      · exact hu
      exact inside w hit
    intro x allowed w hw y hy same
    have here := allowed u (mem_insert_self ..)
    have test (z) (hz : z ∈ T) : |mix F v' x z| ≤ K + K * M := by
      rw [split x z (inside z hz)]
      exact (abs_sub ..).trans (add_le_add (allowed z (mem_insert_of_mem hz))
        ((abs_mul ..).trans_le (mul_le_mul here (cap z (inside z hz)) (abs_nonneg _) nn)))
    have first := stable x test w hw y hy (congrArg Prod.fst same)
    rw [split x w hw, split x y hy] at first
    have last := (le_div_iff₀ (by positivity : 0 < K + 1)).mp
      (close w hw y hy (congrArg Prod.snd same))
    have err : |mix (insert i F) v x u * (t w - t y)| ≤ ε / 2 := by
      rw [abs_mul, mul_comm]
      exact (mul_le_mul_of_nonneg_left (here.trans (le_add_of_nonneg_right zero_le_one))
        (abs_nonneg _)).trans last
    rw [mul_sub] at err
    exact abs_le.mpr ⟨by linarith only [(abs_le.mp first).1, (abs_le.mp err).1],
      by linarith only [(abs_le.mp first).2, (abs_le.mp err).2]⟩

theorem sample (live : s.Nonempty) (F : Finset I) (v : I → World → ℚ)
    (bounded : ∀ i ∈ F, Limited s (v i)) (nn : 0 ≤ K) (pos : 0 < ε) :
    ∃ T : Finset World, (∀ w ∈ T, w ∈ s) ∧
      ∀ x, (∀ w ∈ T, |mix F v x w| ≤ K) →
        ∀ w ∈ s, ∃ y ∈ T, |mix F v x w - mix F v x y| ≤ ε := by
  classical
  obtain ⟨S, inside, C, finite, tag, close⟩ := partition live F v bounded nn pos
  let : Fintype C := Fintype.ofFinite _
  let : Nonempty s := live.to_subtype
  let key (w : s) := tag w.val
  let pick (c) := Function.invFun key c
  let T := univ.image (fun c => (pick c).val)
  refine ⟨S ∪ T, ?_, ?_⟩
  · intro w hw
    rcases mem_union.mp hw with hit | hit
    · exact inside w hit
    obtain ⟨c, _, rfl⟩ := mem_image.mp hit
    exact (pick c).property
  intro x test w hw
  have eq : tag w = tag (pick (tag w)).val := (Function.apply_invFun_apply
    (f := key) (a := ⟨w, hw⟩)).symm
  exact ⟨_, mem_union_right S (mem_image.mpr ⟨tag w, mem_univ _, rfl⟩),
    close x (fun _ h => test _ (mem_union_left _ h)) w hw _ (pick _).property eq⟩

end Announcement

end Rati.LogicalInduction.Compact

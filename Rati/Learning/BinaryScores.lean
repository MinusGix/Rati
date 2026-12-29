/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.BinaryReadout
import Rati.Learning.BinaryScore
import Rati.Learning.BinarySignal

/-!
# Combining several tests into a single randomized question

Approximate the desired mean with a score of one record. The score
can grow with the stage provided its size is small compared with the
square root of the total link strength. Such means form a closed
linear space when total strength diverges.
-/

noncomputable section
namespace Rati.Learning.BinaryLink
open Filter Set
open scoped Topology

open Experiments Real

variable {Θ : Type*} {Y U : ℕ → Type*} [∀ i, Fintype (Y i)] [∀ i, Fintype (U i)]
    {N : ℕ → ℕ} {K : ∀ i, Fin (N i) → Channel Bool (Y i) ℝ}
    {p : Sequence Θ U} {f g : Θ → ℝ}

def SmallScores (K : ∀ i, Fin (N i) → Channel Bool (Y i) ℝ) (p : Sequence Θ U)
    (f : Θ → ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ i in atTop, ∃ t : U i → ℝ,
    (∀ w, |t w| ≤ ε * √(total (K i))) ∧ ∀ x, |(p i x).expect t - f x| ≤ ε

namespace SmallScores

theorem constant (hs : Tendsto (fun i => total (K i)) atTop atTop) (c : ℝ) :
    SmallScores K p (fun _ => c) := by
  intro ε hε
  have ht := (tendsto_sqrt_atTop.comp hs).const_mul_atTop hε
  filter_upwards [ht.eventually (eventually_ge_atTop |c|)] with i h
  exact ⟨fun _ => c, fun _ => h, fun x => by simp [hε.le]⟩

theorem add (hf : SmallScores K p f) (hg : SmallScores K p g) :
    SmallScores K p (fun x => f x + g x) := by
  intro ε hε
  filter_upwards [hf _ (half_pos hε), hg _ (half_pos hε)] with i hi hj
  obtain ⟨s, hs, hu⟩ := hi
  obtain ⟨t, ht, hv⟩ := hj
  refine ⟨fun w => s w + t w, fun w => (abs_add_le _ _).trans ?_, fun x => ?_⟩
  · linarith only [hs w, ht w]
  rw [ProbDist.expect_add, add_sub_add_comm]
  exact (abs_add_le _ _).trans (by linarith only [hu x, hv x])

theorem mul_const (hf : SmallScores K p f) (c : ℝ) :
    SmallScores K p (fun x => f x * c) := by
  intro ε hε
  let δ := ε / (1 + |c|)
  have hd : 0 < δ := by unfold δ; positivity
  have h : δ * |c| ≤ ε :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hd.le).trans_eq
      (div_mul_cancel₀ _ (by positivity))
  filter_upwards [hf δ hd] with i hi
  obtain ⟨t, ht, hv⟩ := hi
  refine ⟨fun w => t w * c, fun w => ?_, fun x => ?_⟩
  · rw [abs_mul]
    apply (mul_le_mul_of_nonneg_right (ht w) (abs_nonneg c)).trans
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right h (sqrt_nonneg _)
  rw [ProbDist.expect_mul_const, ← sub_mul, abs_mul]
  exact (mul_le_mul_of_nonneg_right (hv x) (abs_nonneg c)).trans h

theorem sum {I : Type*} [Fintype I] {u : I → Θ → ℝ} (hu : ∀ i, SmallScores K p (u i))
    (hs : Tendsto (fun i => total (K i)) atTop atTop) :
    SmallScores K p (fun x => ∑ i, u i x) := by
  classical
  suffices ∀ s : Finset I, SmallScores K p (fun x => ∑ i ∈ s, u i x) from this _
  intro s
  induction s using Finset.induction with
  | empty => simpa using constant (p := p) hs 0
  | @insert i s hi ih => simpa [hi] using (hu i).add ih

theorem approx (h : ∀ ε > 0, ∃ g, SmallScores K p g ∧ ∀ x, |g x - f x| ≤ ε) :
    SmallScores K p f := by
  intro ε hε
  obtain ⟨g, hg, hu⟩ := h _ (half_pos hε)
  filter_upwards [hg _ (half_pos hε)] with i hi
  obtain ⟨t, ht, hv⟩ := hi
  exact ⟨t, fun w => (ht w).trans (mul_le_mul_of_nonneg_right (half_le_self hε.le)
    (sqrt_nonneg _)), fun x => (abs_sub_le _ (g x) _).trans (by linarith only [hv x, hu x])⟩

/-- A signed bit divided by its known scale is one such score. -/
theorem of_bias (h : Calibrated K p f) : SmallScores K p f := by
  intro ε hε
  filter_upwards [h ε hε (ε⁻¹ ^ 2) (by positivity)] with i hi
  obtain ⟨b, a, ha, he, hu⟩ := hi
  have hp := ha.1
  let v (z : Bool) : ℝ := if z then 1 else -1
  have hz : a⁻¹ ≤ ε * √(total (K i)) := by
    have e := le_sqrt_of_sq_le he
    rw [sqrt_mul (total_nonneg _), sqrt_sq hp.le] at e
    rw [inv_le_iff_one_le_mul₀ hp, mul_assoc, mul_comm ε]
    exact (inv_le_iff_one_le_mul₀ hε).mp e
  refine ⟨fun w => v (b w) * a⁻¹, fun w => ?_, fun x => ?_⟩
  · cases h : b w <;> simpa [h, v, abs_of_pos hp] using hz
  rw [ProbDist.expect_mul_const, ← ProbDist.expect_map b (p i x) v]
  have hv (q : ProbDist Bool ℝ) : q.expect v = 2 * q true - 1 := by
    have e := q.sum_eq_one
    simp only [Fintype.sum_bool] at e
    simp [ProbDist.expect, v]
    linarith
  rw [hv, ← div_eq_mul_inv]
  exact hu x

end SmallScores

end Rati.Learning.BinaryLink

/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.JointFrequency

/-! # Uniformly rare sets of times

The parameter indexing the set can depend on the entire record.
Negligible initial segments and finite unions preserve uniformity.
-/

noncomputable section
namespace Rati.Learning.Occupation
open Filter Set Finset
open scoped Topology

variable {w T Z : ℕ → ℝ} {p : ℕ → Prop} {i k n : ℕ} {x y z ε δ : ℝ}
variable {A B : Type*} {v : ℕ → ℝ} {P : A → ℕ → Prop} {Q : B → ℕ → Prop}

open Classical in
def amount (w : ℕ → ℝ) (p : ℕ → Prop) (n : ℕ) :=
  ∑ i ∈ Finset.range n, w i * if p i then 1 else 0

theorem fraction_eq (w : ℕ → ℝ) (p : ℕ → Prop) (n : ℕ) :
    fraction w p n = amount w p n / mass w n := rfl

theorem amount_zero (w : ℕ → ℝ) (p : ℕ → Prop) : amount w p 0 = 0 := by simp [amount]

theorem amount_step (w : ℕ → ℝ) (h : p i) :
    amount w p (i + 1) - amount w p i = w i := by
  simp [amount, sum_range_succ, h]

theorem amount_idle (w : ℕ → ℝ) (h : ¬p i) :
    amount w p (i + 1) - amount w p i = 0 := by
  simp [amount, sum_range_succ, h]

def UniformRare (w : ℕ → ℝ) (P : A → ℕ → Prop) :=
  ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ a, fraction w (P a) n < ε

namespace UniformRare

theorem map (h : UniformRare w P) (f : B → A) :
    UniformRare w (fun b => P (f b)) := fun _ he => (h _ he).mono fun _ hn b => hn (f b)

theorem limit (h : UniformRare w P) (hw : Weights w) (a : A) :
    Tendsto (fraction w (P a)) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun _ hb => Eventually.of_forall fun n =>
    hb.trans_le (fraction_mem hw.nonneg _ n).1, fun _ hb => ?_⟩
  exact (h _ hb).mono fun _ hn => hn a

theorem union {Q : A → ℕ → Prop} (h : UniformRare w P) (hw : Weights w)
    (h' : UniformRare w Q) : UniformRare w (fun a i => P a i ∨ Q a i) := by
  intro ε he
  filter_upwards [h _ (half_pos he), h' _ (half_pos he)] with n hn hn' a
  have hu : fraction w (fun i => P a i ∨ Q a i) n - fraction w (P a) n ≤ fraction w (Q a) n :=
    fraction_sub_le hw.nonneg (fun _ hh hp => hh.resolve_left hp) n
  linarith only [hn a, hn' a, hu]

theorem eventually_mono {Q : A → ℕ → Prop} (h : UniformRare w P) (hw : Weights w)
    (he : ∀ᶠ i in atTop, ∀ a, Q a i → P a i) : UniformRare w Q := by
  obtain ⟨k, hk⟩ := eventually_atTop.mp he
  have hu : Tendsto (fraction w (fun i => i < k)) atTop (𝓝 0) := by
    apply hw.mean_zero
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop k] with i hi
    simp only [hi.not_gt, ite_false]
  intro ε hε
  filter_upwards [h _ (half_pos hε), hu.eventually (gt_mem_nhds (half_pos hε))] with n hn hh a
  have hl : fraction w (Q a) n - fraction w (fun i => i < k) n ≤ fraction w (P a) n :=
    fraction_sub_le hw.nonneg (fun i hq hi => hk i (not_lt.mp hi) a hq) n
  linarith only [hn a, hh, hl]

private theorem compare (hw : 0 < mass w n) (hv : 0 < mass v n)
    (h : ∀ i < n, v i * mass w n ≤ x * (w i * mass v n)) (p : ℕ → Prop) :
    fraction v p n ≤ x * fraction w p n := by
  rw [fraction_eq, fraction_eq, ← mul_div_assoc, div_le_div_iff₀ hv hw]
  unfold amount
  rw [sum_mul, mul_sum, sum_mul]
  apply sum_le_sum
  intro i hi
  split
  · simp only [mul_one, mul_assoc]
    exact h i (Finset.mem_range.mp hi)
  simp

theorem transfer (h : UniformRare w P) (hw : Weights w) (hv : Weights v)
    (hx : 0 < x) (he : ∀ᶠ n in atTop, ∀ i < n, v i * mass w n ≤ x * (w i * mass v n)) :
    UniformRare v P := by
  intro ε hε
  filter_upwards [h _ (div_pos hε hx), hw.positive, hv.positive, he] with n hn hw' hv' hh a
  exact (compare hw' hv' hh _).trans_lt ((lt_div_iff₀' hx).mp (hn a))

end UniformRare
end Rati.Learning.Occupation

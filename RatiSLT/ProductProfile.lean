/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ProductAtom

/-! # Relative errors for posterior costs with changing odds

Keep one term positive in each sum. Any number of additional terms
can receive variable nonnegative weights, including zero and weights
diverging to infinity. The relative error stays between the most
extreme individual errors.
-/

noncomputable section
namespace Rati.SLT.ProductModel
open Filter
open scoped Topology

/-- The Bayes factor in favor of the null against the direct model. -/
def nullFactor (F : ℝ → ℝ) := F 0 / direct F 1

theorem withNull_eq {F : ℝ → ℝ} (hF : Continuous F) (hf : ∀ x, 0 < F x) (r ρ : ℝ) :
    withNull r ρ F = (directCost F + ρ / 2 * (1 - directCost F)) /
      (1 + r * nullFactor F + ρ * factor F) := by
  have hd := direct_pos hF hf
  have he : latent F (fun x => x ^ 2) = (direct F 1 - direct F (fun x => x ^ 2)) / 2 := by
    linarith only [square_identity hF]
  simp only [withNull, mixture, Pi.one_apply, he, directCost, nullFactor, factor]
  rw [← div_div_div_cancel_right₀ hd.ne' (direct F (fun x => x ^ 2) + _)
    (r * F 0 + _)]
  congr 1
  · field_simp
  · field_simp
    ring

variable {α : Type*} {L : Filter α} {X Y A B R : α → ℝ}

theorem weighted_ratio (ha : ∀ᶠ i in L, 0 < A i) (hb : ∀ᶠ i in L, 0 < B i)
    (hr : ∀ᶠ i in L, 0 ≤ R i)
    (hx : Tendsto (fun i => X i / A i) L (𝓝 1))
    (hy : Tendsto (fun i => Y i / B i) L (𝓝 1)) :
    Tendsto (fun i => (X i + R i * Y i) / (A i + R i * B i)) L (𝓝 1) := by
  have hl := hx.min hy
  have hu := hx.max hy
  rw [min_self] at hl
  rw [max_self] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu ?_ ?_
  · filter_upwards [ha, hb, hr] with i hai hbi hri
    rw [le_div_iff₀ (by positivity), mul_add, mul_left_comm _ (R i)]
    exact add_le_add ((le_div_iff₀ hai).mp (min_le_left _ _))
      (mul_le_mul_of_nonneg_left ((le_div_iff₀ hbi).mp (min_le_right _ _)) hri)
  filter_upwards [ha, hb, hr] with i hai hbi hri
  rw [div_le_iff₀ (by positivity), mul_add, mul_left_comm _ (R i)]
  exact add_le_add ((div_le_iff₀ hai).mp (le_max_left _ _))
    (mul_le_mul_of_nonneg_left ((div_le_iff₀ hbi).mp (le_max_right _ _)) hri)

variable {F : α → ℝ → ℝ} {C S : α → ℝ}

/-- Relative accuracy for simultaneous changes of both prior odds.
A, B, C approximate the conditional direct cost, the null Bayes
factor and the latent Bayes factor respectively. -/
theorem withNull_profile (hc : ∀ i, Continuous (F i)) (hp : ∀ i x, 0 < F i x)
    (hr : ∀ᶠ i in L, 0 ≤ R i) (hs : ∀ᶠ i in L, 0 ≤ S i)
    (ha : ∀ᶠ i in L, 0 < A i) (hb : ∀ᶠ i in L, 0 < B i) (hk : ∀ᶠ i in L, 0 < C i)
    (hd : Tendsto (fun i => directCost (F i)) L (𝓝 0))
    (hd' : Tendsto (fun i => directCost (F i) / A i) L (𝓝 1))
    (hn : Tendsto (fun i => nullFactor (F i) / B i) L (𝓝 1))
    (hf : Tendsto (fun i => factor (F i) / C i) L (𝓝 1)) :
    Tendsto (fun i => withNull (R i) (S i) (F i) /
      ((A i + S i / 2) / (1 + R i * B i + S i * C i))) L (𝓝 1) := by
  have ho : ∀ᶠ _ in L, (0 : ℝ) < 1 := Eventually.of_forall fun _ => zero_lt_one
  have he : Tendsto (fun _ => (1 : ℝ) / 1) L (𝓝 1) := by simp [tendsto_const_nhds]
  have hh := weighted_ratio ho hb hr he hn
  have hu := weighted_ratio (A := fun i => 1 + R i * B i)
    (by filter_upwards [hr, hb] with i hi hi'; positivity) hk hs hh hf
  have hx : Tendsto (fun i => (1 - directCost (F i)) / 1) L (𝓝 1) := by
    simpa only [sub_zero, div_one] using hd.const_sub 1
  have hy := weighted_ratio ha ho (R := fun i => S i / 2)
    (hs.mono fun _ h => div_nonneg h zero_le_two) hd' hx
  have ht := hy.div hu one_ne_zero
  rw [div_one] at ht
  refine ht.congr fun i => ?_
  rw [Pi.div_apply, mul_one, withNull_eq (hc i) (hp i), div_div_div_comm]

end Rati.SLT.ProductModel

/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.SecondSign

/-! # A price tolerance for every retained-panel design

Divide mean uncertainty by spread uncertainty. This gives the
boundary for changing prices, including irregular schedules where
neither component has a simple power-law rate.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Polynomial
open scoped ENNReal Topology

variable {S : Schedule} {c α : ℝ} {k m : ℕ}
variable {N : ℕ → ℕ} {d : ℕ → ℝ} {n : ℕ}
variable {C : ℕ → ℝ}
open Asymptotics Rati.Math
variable {β : ℝ}

/-- The price imbalance that makes the spread contribution
comparable to mean uncertainty. -/
def tolerance (S : Schedule) (n : ℕ) :=
  S.modulus n (moment 1) / S.modulus n (moment 2)

theorem tolerance_pos (S : Schedule) (n : ℕ) : 0 < tolerance S n :=
  div_pos (S.moment_modulus_pos _ (by decide)) (S.moment_modulus_pos _ (by decide))

theorem equal_price_rate (S : Schedule) :
    (fun n => risk S n 1) =Θ[atTop] fun n => S.modulus n (moment 1) := by
  simpa only [sub_self, abs_zero, zero_mul, add_zero] using moving_moment_rate (C := fun _ => 1)
    S (.of_forall fun _ => by constructor <;> norm_num)

/-- Preserve the order of equal-price regret exactly when the
imbalance stays within a bounded multiple of the tolerance. -/
theorem tolerance_iff (S : Schedule) (hc : ∀ᶠ n in atTop, C n ∈ Icc (1 / 2 : ℝ) 2) :
    ((fun n => risk S n (C n)) =Θ[atTop] fun n => risk S n 1) ↔
      (fun n => |C n - 1|) =O[atTop] tolerance S := by
  let t (n) := S.modulus n (moment 1)
  let u (n) := S.modulus n (moment 2)
  have ht (n) : 0 < t n := S.moment_modulus_pos n (by decide)
  have hu (n) : 0 < u n := S.moment_modulus_pos n (by decide)
  have hb : ∀ᶠ n in atTop, 0 ≤ t n := .of_forall fun n => (ht n).le
  have hl (n) : 0 ≤ |C n - 1| * u n := mul_nonneg (abs_nonneg _) (hu n).le
  have hs : ∀ᶠ n in atTop, 0 ≤ t n + |C n - 1| * u n :=
    .of_forall fun n => add_nonneg (ht n).le (hl n)
  rw [bigO_nonneg_iff (.of_forall fun _ => abs_nonneg _)
    (.of_forall fun n => (tolerance_pos S n).le)]
  constructor
  · intro h
    have hh := ((moving_moment_rate S hc).symm.trans (h.trans (equal_price_rate S))).1
    obtain ⟨K, hK⟩ := (bigO_nonneg_iff hs hb).mp hh
    refine ⟨K, hK.mono fun n hn => ?_⟩
    change _ ≤ K * (t n / u n)
    rw [← mul_div_assoc, le_div_iff₀ (hu n)]
    exact (le_add_of_nonneg_left (ht n).le).trans hn
  rintro ⟨K, hK⟩
  apply (moving_moment_rate S hc).trans
  apply IsTheta.trans _ (equal_price_rate S).symm
  apply theta_bounds hs hb (a := 1 + K) (b := 1)
  filter_upwards [hK] with n hn
  change _ ≤ K * (t n / u n) at hn
  rw [← mul_div_assoc, le_div_iff₀ (hu n)] at hn
  rw [add_mul, one_mul, one_mul]
  exact ⟨add_le_add le_rfl hn, le_add_of_nonneg_right (hl n)⟩

theorem tolerance_dominated (S : Schedule)
    (hc : ∀ᶠ n in atTop, C n ∈ Icc (1 / 2 : ℝ) 2) :
    Tendsto (fun n => risk S n 1 / risk S n (C n)) atTop (𝓝 0) ↔
      Tendsto (fun n => |C n - 1| / tolerance S n) atTop atTop := by
  rw [((equal_price_rate S).div (moving_moment_rate S hc)).tendsto_zero_iff]
  have he := fraction_vanishes
    (δ := fun n => |C n - 1| * S.modulus n (moment 2))
    (fun n => mul_nonneg (abs_nonneg _) (S.modulus_nonneg n (continuous_moment 2)))
    (.of_forall fun n => S.moment_modulus_pos n (by decide : 0 < 1))
  simp only [tolerance, div_div_eq_mul_div]
  simpa only [add_comm] using he

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction

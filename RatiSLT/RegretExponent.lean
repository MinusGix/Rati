/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.CrossoverScale

/-! # Regret exponents and asymptotic loss budgets

An exponent a requires decay faster than every strictly
smaller power. Boundary logarithms are permitted, and a
loss that is occasionally zero needs no logarithm.
-/

noncomputable section
namespace Rati.SLT.Switch
open Set Filter Real Asymptotics
open scoped Topology

variable {B R S : ℕ → ℝ} {a s w t K : ℝ}

def PowerDecay (B R : ℕ → ℝ) (a : ℝ) : Prop :=
  ∀ t : ℝ, t < a → Tendsto (fun n => B n ^ t * R n) atTop (𝓝 0)

def LossBudget (R : ℕ → ℝ) (w : ℝ) : Prop :=
  ∀ t : ℝ, w < t → ∀ᶠ n in atTop, R n ≤ t

theorem PowerDecay.weaken (h : PowerDecay B R a) (ht : t ≤ a) : PowerDecay B R t :=
  fun _ hu => h _ (hu.trans_le ht)

theorem PowerDecay.smaller (h : PowerDecay B R a)
    (hb : ∀ᶠ n in atTop, 0 < B n) (hs : ∀ᶠ n in atTop, 0 ≤ S n)
    (hr : ∀ᶠ n in atTop, S n ≤ K * R n) :
    PowerDecay B S a := by
  intro t ht
  have hh := (h t ht).const_mul K
  rw [mul_zero] at hh
  refine squeeze_zero' ((hb.and hs).mono fun _ hn =>
    mul_nonneg (rpow_pos_of_pos hn.1 _).le hn.2) ?_ hh
  filter_upwards [hb, hr] with n hn he
  rw [mul_left_comm K]
  exact mul_le_mul_of_nonneg_left he (rpow_pos_of_pos hn _).le

theorem PowerDecay.add (h : PowerDecay B R a) (h' : PowerDecay B S a) :
    PowerDecay B (fun n => R n + S n) a := by
  intro t ht
  simpa only [zero_add, mul_add] using (h t ht).add (h' t ht)

theorem PowerDecay.const_mul (h : PowerDecay B R a) (c : ℝ) :
    PowerDecay B (fun n => c * R n) a := by
  intro t ht
  simpa only [mul_zero, mul_left_comm c] using (h t ht).const_mul c

theorem PowerDecay.log_factor (hb : Tendsto B atTop atTop) (a : ℝ) :
    PowerDecay B (fun n => log (B n) / B n ^ a) a := by
  intro t ht
  refine ((isLittleO_log_rpow_atTop (sub_pos.mpr ht)).tendsto_div_nhds_zero.comp hb).congr' ?_
  filter_upwards [hb.eventually (eventually_gt_atTop 0)] with n hn
  simp only [Function.comp_apply, rpow_sub hn]
  rw [div_div_eq_mul_div]
  ring

theorem LossBudget.of_limit (h : Tendsto R atTop (𝓝 w)) : LossBudget R w :=
  fun _ ht => h.eventually (ge_mem_nhds ht)

theorem LossBudget.no_larger (h : LossBudget R w)
    (hs : Tendsto S atTop (𝓝 s)) (hr : ∀ᶠ n in atTop, S n ≤ R n) : s ≤ w := by
  by_contra! hh
  obtain ⟨t, ht, ht'⟩ := exists_between hh
  obtain ⟨n, hn, hn', hn''⟩ := (hr.and ((h t ht).and
    (hs.eventually (lt_mem_nhds ht')))).exists
  exact hn''.not_ge (hn.trans hn')

end Rati.SLT.Switch

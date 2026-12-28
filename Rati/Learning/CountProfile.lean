/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.ClockChange
import Rati.Learning.HarmonicOrder

/-! # Path support on the scale of an observation count

On the log-count clock, a bounded interval can cover all but an
arbitrarily small initial fraction of a prefix. Prescribing a path
on this interval prescribes a profile in relative observation time.
-/

noncomputable section
namespace Rati.Learning.Tube
open Filter Set Real
open scoped Topology

variable {Y S T D U V W Z : ℕ → ℝ} {p q : ℕ → Prop} {a b c x y ε : ℝ}
variable {R : ℕ → ℝ} {C K L t u d s : ℝ} {f : ℝ → ℝ}
open Occupation
variable {δ : ℝ} {n i j m : ℕ}

def countClock (n : ℕ) := 2 + log (n + 1 : ℝ)

theorem countClock_step (n : ℕ) :
    (1 : ℝ) / 2 ≤ (n + 1 : ℝ) * (countClock (n + 1) - countClock n) ∧
    (n + 1 : ℝ) * (countClock (n + 1) - countClock n) ≤ 1 := by
  rw [countClock, countClock, Nat.cast_succ, add_sub_add_left_eq_sub, ← log_div
    (by positivity) (by positivity)]
  generalize hx : (n + 1 : ℝ) = x
  have h1 : 1 ≤ x := hx ▸ le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hp := zero_lt_one.trans_le h1
  have hy : 0 < (x + 1) / x := by positivity
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos hy) hp.le)
    rw [inv_div, show 1 - x / (x + 1) = 1 / (x + 1) by field_simp; ring]
    field_simp
    linarith only [h1]
  refine (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hy) hp.le).trans_eq ?_
  field_simp
  ring

theorem countClock_mono : Monotone countClock := by
  intro i j hij
  exact add_le_add_right (log_le_log (by positivity)
    (add_le_add_left (Nat.cast_le.mpr hij) _)) _

theorem countClock_bounds {w : ℕ → ℝ} (hw : HarmonicOrder w)
    (ht : ∀ n, T (n + 1) = T n + w n) :
    ClockBound countClock T ∧ ClockBound T countClock := by
  obtain ⟨l, hl, u, hu, he⟩ := hw
  constructor
  · refine ⟨l⁻¹, by positivity, ?_⟩
    filter_upwards [he] with n hn
    rw [ht, add_sub_cancel_left, ← div_eq_inv_mul]
    apply (mul_le_mul_iff_right₀ (by positivity : (0 : ℝ) < n + 1)).mp
    rw [← mul_div_assoc]
    exact (countClock_step n).2.trans ((one_le_div hl).mpr hn.1)
  refine ⟨2 * u, by positivity, ?_⟩
  filter_upwards [he] with n hn
  rw [ht, add_sub_cancel_left]
  apply (mul_le_mul_iff_right₀ (by positivity : (0 : ℝ) < n + 1)).mp
  linarith only [hn.2, mul_le_mul_of_nonneg_left (countClock_step n).1 hu.le]

def relativeIndex (j n : ℕ) := (j + 1 : ℝ) / n

def PrefixSupport (Y : ℕ → ℝ) :=
  ∀ f : ℝ → ℝ, ContinuousOn f (Icc 0 1) → ∀ δ > (0 : ℝ), ∀ ε > (0 : ℝ),
    ∃ᶠ n in atTop, ∀ j < n, δ ≤ relativeIndex j n → |Y j - f (relativeIndex j n)| < ε

theorem LocalSupport.prefix (h : LocalSupport Y countClock) : PrefixSupport Y := by
  intro f hf δ hd ε he
  obtain ⟨k, hk⟩ := exists_nat_gt (max (1 : ℝ) (1 / δ))
  have hl := (max_lt_iff.mp hk).1
  have hp := zero_lt_one.trans hl
  have hk' : (1 : ℝ) < k * δ := (div_lt_iff₀ hd).mp (max_lt_iff.mp hk).2
  let g := fun t => f (exp t / k)
  have hg : ContinuousOn g (Icc 0 (log k)) := by
    apply hf.comp (f := fun t => exp t / k) (by fun_prop)
    intro t ht
    exact ⟨by positivity, (div_le_one hp).mpr ((exp_le_exp.mpr ht.2).trans_eq (exp_log hp))⟩
  have ht : Tendsto (fun i : ℕ => k * (i + 1)) atTop atTop := by
    have hn : 0 < k := by exact_mod_cast hp
    exact tendsto_atTop_mono (fun i => i.le_succ.trans (Nat.le_mul_of_pos_left _ hn))
      tendsto_id
  apply ht.frequently
  refine (h _ (log_pos hl) g hg _ he).mono fun i hi j hj hh => ?_
  rw [relativeIndex, Nat.cast_mul, Nat.cast_add_one] at hh ⊢
  have hu : (j + 1 : ℝ) ≤ k * (i + 1 : ℝ) := by exact_mod_cast hj
  have hj' : i ≤ j := by
    have hh' := (le_div_iff₀ (by positivity)).mp hh
    have hv := mul_lt_mul_of_pos_right hk' (by positivity : (0 : ℝ) < i + 1)
    have hi' : (i + 1 : ℝ) ≤ j + 1 := by linarith only [hh', hv]
    exact_mod_cast (show (i : ℝ) ≤ j by linarith only [hi'])
  have hq : 0 < (j + 1 : ℝ) / (i + 1 : ℝ) := by positivity
  have heq : countClock j - countClock i = log ((j + 1 : ℝ) / (i + 1 : ℝ)) := by
    rw [countClock, countClock, add_sub_add_left_eq_sub, log_div (by positivity) (by positivity)]
  have ht' := hi j hj' (sub_le_iff_le_add'.mp (heq.trans_le
    (log_le_log hq ((div_le_iff₀ (by positivity)).mpr hu))))
  unfold g at ht'
  rwa [heq, exp_log hq, show (j + 1 : ℝ) / (i + 1 : ℝ) / k =
    (j + 1 : ℝ) / (k * (i + 1 : ℝ)) by field_simp] at ht'

end Rati.Learning.Tube

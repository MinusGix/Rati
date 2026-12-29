/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.LogOffset

/-! # The first correction to a half-power decay rate

Like a power exponent, the correction asks for convergence
at every strictly smaller index. It admits sequences with
zeros and makes no requirement at the boundary itself.
-/

noncomputable section
namespace Rati.SLT.Switch
open Real Set MeasureTheory Rati.Learning LawFamily Filter Asymptotics
open scoped Topology

variable {B X Y Z : ℕ → ℝ} {r s v u a b k : ℝ}

def OffsetDecay (B Z : ℕ → ℝ) (v : ℝ) : Prop :=
  ∀ r : ℝ, r < v → Tendsto (fun n => offsetWeight B r n * Z n) atTop (𝓝 0)

theorem LogOffset.force_decay (h : LogOffset B X v) (hb : Tendsto B atTop atTop)
    (hz : ∀ᶠ n in atTop, 0 ≤ Z n) (hk : ∀ᶠ n in atTop, X n * Z n ≤ k) :
    OffsetDecay B Z v := by
  intro r hr
  have ht := ((LogOffset.standard hb r).smaller h hb hr).mul_const k
  rw [zero_mul] at ht
  refine squeeze_zero' (hz.mono fun _ hn => mul_nonneg (exp_pos _).le hn) ?_ ht
  filter_upwards [hk, h.positive] with n hn hx
  have hh := mul_le_mul_of_nonneg_left hn
    (div_pos (show 0 < offsetWeight B r n from exp_pos _) hx).le
  simpa only [← mul_assoc, div_mul_cancel₀ _ hx.ne', offsetWeight] using
    (show offsetWeight B r n / X n * (X n * Z n) ≤ _ from hh)

theorem OffsetDecay.negligible (h : OffsetDecay B Z v) (hb : Tendsto B atTop atTop)
    (hx : LogOffset B X u) (hu : u < v) :
    Tendsto (fun n => X n * Z n) atTop (𝓝 0) := by
  obtain ⟨r, hr, hr'⟩ := exists_between hu
  have he := (hx.smaller (.standard hb r) hb hr).mul (h r hr')
  rw [zero_mul] at he
  refine he.congr (fun n => ?_)
  rw [← mul_assoc, div_mul_cancel₀ _ (by unfold offsetWeight; positivity)]

theorem LogOffset.amplify (h : LogOffset B X v) (hb : Tendsto B atTop atTop)
    (hy : LogOffset B Y u) (hu : u < v)
    (hk : 0 < k) (he : ∀ᶠ n in atTop, k ≤ Y n * Z n) :
    Tendsto (fun n => X n * Z n) atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ ((h.dominates hy hb hu).atTop_mul_const hk)
  filter_upwards [he, h.positive, hy.positive] with n hn hx hh
  refine (mul_le_mul_of_nonneg_left hn (div_pos hx hh).le).trans_eq ?_
  rw [← mul_assoc, div_mul_cancel₀ _ hh.ne']

end Rati.SLT.Switch

/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.TubePath

/-! # Long intervals of nearly constant standardized score

Measure the length of the interval in information. Its starting
clock can be arbitrarily small compared with its ending clock.
-/

noncomputable section
namespace Rati.Learning.Tube
open Real Filter Set
open scoped Topology

variable {x y z u v K B a b h d r : ℝ}

variable {f : ℝ → ℝ} {s t : ℝ}
open LogEpoch
variable {S T : ℕ → ℝ} {ε δ C : ℝ}
variable {Z : ℕ → ℝ} {i n k : ℕ}

def Windows (Z T : ℕ → ℝ) (z : ℝ) :=
  ∀ ε > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ᶠ k in atTop,
    ∃ i ≤ k, T i ≤ δ * T k ∧ ∀ n ∈ Ico i k, |Z n - z| < ε

structure Clock (T : ℕ → ℝ) : Prop where
  pos : ∀ n, 0 < T n
  mono : Monotone T
  step : ∀ n, T (n + 1) ≤ T n + 1
  grow : Tendsto T atTop atTop

theorem rescale_score (hr : 0 < r) (hd : 0 < δ) (he : 0 < ε) (ht : δ * r ^ 2 ≤ t)
    (hh : |s / r - z * √(t / r ^ 2)| < ε * √δ) : |s / √t - z| < ε := by
  have hp := (show 0 < δ * r ^ 2 by positivity).trans_le ht
  have hu := Real.sqrt_le_sqrt ht
  rw [Real.sqrt_mul hd.le, Real.sqrt_sq hr.le] at hu
  rw [Real.sqrt_div hp.le, Real.sqrt_sq hr.le, ← mul_div_assoc, ← sub_div,
    abs_div, abs_of_pos hr, div_lt_iff₀ hr, mul_assoc] at hh
  rw [div_sub' (by positivity : √t ≠ 0), mul_comm (√t), abs_div,
    abs_of_pos (Real.sqrt_pos.mpr hp), div_lt_iff₀ (Real.sqrt_pos.mpr hp)]
  exact hh.trans_le (mul_le_mul_of_nonneg_left hu he.le)

theorem Clock.split (h : Clock T) (hd' : δ ≤ 1)
    (hk : T 0 + 1 < δ * T k) :
    ∃ i ≤ k, T i ≤ 2 * δ * T k ∧ δ * T k ≤ T i := by
  have he : ∃ i, δ * T k ≤ T i :=
    ⟨k, mul_le_of_le_one_left (h.pos k).le hd'⟩
  refine ⟨Nat.find he, Nat.find_min' he (mul_le_of_le_one_left (h.pos k).le hd'),
    ?_, Nat.find_spec he⟩
  generalize hi : Nat.find he = i
  cases i with
  | zero => linarith only [hk, h.pos 0]
  | succ i =>
    have hu := lt_of_not_ge (Nat.find_min he (show i < Nat.find he by omega))
    linarith only [hu, h.step i, hk, h.pos 0]

theorem Universal.windows (h : Universal S T) (hc : Clock T) (z : ℝ) :
    Windows (fun n => S n / √(T n)) T z := by
  intro ε he δ hd
  let d := min 1 (δ / 2)
  have hp : 0 < d := by unfold d; positivity
  have hx := h (fun x => z * √x) (by fun_prop) (by simp) (ε * √d) (by positivity)
  have ht : Tendsto (fun j => start j ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp start_top
  refine frequently_atTop.mpr fun m => ?_
  obtain ⟨j, hj, h₁, h₂⟩ := (hx.and_eventually
    ((ht.eventually (eventually_gt_atTop (T m))).and
      ((ht.const_mul_atTop hp).eventually (eventually_gt_atTop (T 0 + 1))))).exists
  have hu := (hc.grow.eventually (eventually_ge_atTop (start j ^ 2))).exists
  let k := Nat.find hu
  have hk : start j ^ 2 ≤ T k := Nat.find_spec hu
  have hm : m ≤ k := le_of_not_gt fun hl => (h₁.trans_le hk).not_ge (hc.mono hl.le)
  obtain ⟨i, hi, hil, hir⟩ := hc.split (min_le_left _ _)
    (h₂.trans_le (mul_le_mul_of_nonneg_left hk hp.le))
  have hd' : 2 * d ≤ δ := by linarith only [show d ≤ δ / 2 from min_le_right _ _]
  refine ⟨k, hm, i, hi, hil.trans (mul_le_mul_of_nonneg_right hd' (hc.pos _).le), fun n hn => ?_⟩
  have hn' : T n < start j ^ 2 := lt_of_not_ge (Nat.find_min hu hn.2)
  apply rescale_score (zero_lt_two.trans_le (start_ge j)) hp he _ (hj n hn')
  exact (mul_le_mul_of_nonneg_left hk hp.le).trans (hir.trans (hc.mono hn.1))

end Rati.Learning.Tube

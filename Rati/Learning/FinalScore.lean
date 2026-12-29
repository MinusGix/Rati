/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.PowerProfile
import Rati.Learning.ShareLimits
import Rati.Learning.JointFrequency
import Rati.Learning.FractionPath

/-! # Attaching a prescribed last score to a prefix profile

An arbitrarily short final interval suffices to move a continuous
profile to a prescribed final value. Omitting that interval changes
the approximate threshold counts by at most another three times
its relative length.
-/

noncomputable section
namespace Rati.Learning.Tube
open Real Filter Set
open scoped Topology

variable {S T Y Z : ℕ → ℝ} {x y c β ε δ r : ℝ} {f : ℝ → ℝ}
  {i j n m : ℕ}
open Occupation
variable {p : ℕ → Prop}

theorem count_middle (hx : x ∈ Icc (0 : ℝ) 1) (hd : 0 < δ) (hn : 1 < δ * n)
    (hl : ∀ j < n, δ ≤ relativeIndex j n → relativeIndex j n ≤ x - δ → p j)
    (hu : ∀ j < n, x + δ ≤ relativeIndex j n → relativeIndex j n ≤ 1 - δ → ¬p j) :
    |fraction count p n - x| < 6 * δ := by
  let A := fun j => relativeIndex j n ≤ 1 - δ
  let B := fun j => p j ∧ A j
  have hb : |fraction count B n - x| < 3 * δ :=
    count_approximation hx hd hn
      (fun j hj h h' => ⟨hl j hj h h', h'.trans (sub_le_sub hx.2 le_rfl)⟩)
      (fun j hj h h' => hu j hj h h'.2 h'.1)
  have ha : |fraction count A n - 1| < 3 * δ := by
    apply count_approximation (right_mem_Icc.mpr zero_le_one) hd hn (fun _ _ _ h => h)
    intro j hj h
    exact ((lt_add_of_pos_right 1 hd).not_ge (h.trans (relative_mem hj).2)).elim
  have hs := fraction_sub_le count_weights.nonneg (p := p) (q := B) (r := fun j => ¬ A j)
    (fun _ hp hb ha => hb ⟨hp, ha⟩) n
  have hm : 0 < mass count n := by
    rw [mass_count]
    exact pos_of_mul_pos_right (zero_lt_one.trans hn) hd.le
  rw [fraction_compl hm] at hs
  have ht := fraction_mono count_weights.nonneg (p := B) (q := p) (fun _ h => h.1) n
  rw [abs_lt]
  exact ⟨by linarith only [(abs_lt.mp hb).1, ht, hd],
    by linarith only [(abs_lt.mp hb).2, (abs_lt.mp ha).1, hs]⟩

theorem PrefixSupport.final_score (h : PrefixSupport Y) (hf : Continuous f)
    (hd : 0 < δ) (hd' : δ ≤ 1) (he : 0 < ε) (x : ℝ) :
    ∃ᶠ n in atTop, |Y (n - 1) - x| < ε ∧
      ∀ j < n, δ ≤ relativeIndex j n → relativeIndex j n ≤ 1 - δ →
        |Y j - f (relativeIndex j n)| < ε := by
  let g := fun t => f t + max 0 (t - (1 - δ)) / δ * (x - f t)
  have hg : Continuous g := by unfold g; fun_prop
  have hg' : g 1 = x := by
    simp only [g, sub_sub_cancel, max_eq_right hd.le, div_self hd.ne', one_mul]
    ring
  refine ((h g hg.continuousOn δ hd ε he).and_eventually (eventually_gt_atTop 0)).mono
    fun n hn => ⟨?_, fun j hj h₀ h₁ => ?_⟩
  · have hi : relativeIndex (n - 1) n = 1 := by
      rw [relativeIndex, ← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hn.2,
        div_self]
      exact_mod_cast hn.2.ne'
    have hh := hn.1 _ (Nat.sub_lt hn.2 one_pos) (hi ▸ hd')
    rwa [hi, hg'] at hh
  have hh := hn.1 j hj h₀
  rwa [show g (relativeIndex j n) = f (relativeIndex j n) by
    simp [g, max_eq_left (sub_nonpos.mpr h₁)]] at hh

end Rati.Learning.Tube

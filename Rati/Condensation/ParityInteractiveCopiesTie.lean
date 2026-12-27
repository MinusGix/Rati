/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveCopiesFraction

/-!
# The sharp threshold for restoration of the late tie
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive.Copies
open Real Set Priority Priority.Diagonal TwoReader

open Disclosure Rati.Learning
namespace Uncertain

variable {n m : Noise} {c : ℝ}

/-- The supremum of all tie thresholds in the last phase. -/
def ceiling := tieFraction heavy.limit

theorem ceiling_eq : ceiling = (1-heavy.limit.p)/(3-heavy.limit.p) := by
  have h : balanced heavy.limit = heavy.limit.p := sub_eq_zero.mp heavy.zero
  have a : 0 < 3-heavy.limit.p := by linarith only [heavy.limit.small]
  rw [ceiling,tieFraction,div_eq_div_iff (zero_lt_one.trans (denominator _)).ne' a.ne',h]
  ring

theorem ceiling_bracket :
    ceiling ∈ Ioo (0.299571611925838046 : ℝ) 0.299571611925838049 := by
  have h := Disclosure.heavy.bracket
  norm_num [Disclosure.lo,Disclosure.hi] at h
  have a : 0 < 3-heavy.limit.p := by linarith only [heavy.limit.small]
  rw [ceiling_eq,mem_Ioo,lt_div_iff₀ a,div_lt_iff₀ a]
  constructor <;> linarith only [h.1,h.2]

/-- Every positive contamination below the ceiling has a unique
late noise at which both informative marks become minimizers. -/
theorem exists_unique (x : 0 < c) (y : c < ceiling) :
    ∃! n : Noise, heavy.limit.p < n.p ∧ tieFraction n = c := by
  have t := ceiling_bracket
  have b : heavy.limit.p < 1 / 4 := heavy.bracket.2.trans (by norm_num [Disclosure.hi])
  let m : Noise := ⟨(1-c/4)/2,by linarith only [y,t.2],by linarith only [x]⟩
  have k : heavy.limit.p < m.p := by
    change heavy.limit.p < (1-c/4)/2
    linarith only [y,t.2,b]
  have a : tieFraction m < c := (fraction_bound k).trans (by
    change 2*(1-2*((1-c/4)/2)) < c
    linarith only [x])
  obtain ⟨n,h,r⟩ := Noise.meet (fun _ => c) tieFraction k y a
    (fun f u _ => ⟨continuous_const,continuous_fraction f u⟩)
  refine ⟨n,⟨h.1,r.symm⟩,fun z e => ?_⟩
  rcases lt_trichotomy z.p n.p with l|l|l
  · exact ((fraction_strict l).ne (r.symm.trans e.2.symm)).elim
  · exact Noise.p_injective l
  exact ((fraction_strict l).ne (e.2.trans r)).elim

theorem always_tied (y : ceiling ≤ c) (x : heavy.limit.p < n.p) : tieFraction n < c :=
  (fraction_strict x).trans_le y

/-- In the last phase the rare disagreement reply is always
minimax. The simultaneous marks join it at exactly the critical
fraction, with equality included. -/
theorem late_policy {μ : Law Bool} {i : Binary.Report} (e : μ.p i.2 = rate n)
    (x : heavy.limit.p < n.p) (h : c ∈ Icc (0 : ℝ) 1) :
    let W := contamination n c
    let loss := rareCap (rate n) (total c) (disagreement n c)
    IsLeast {u | ∃ m, Protects n μ i W m u} loss ∧
      ∀ m, Protects n μ i W m loss ↔ m = .rare ∨ m = .both ∧ tieFraction n ≤ c := by
  have r := order_limits.2.2.1.trans x
  have b := (order_limits.1.trans (order_limits.2.1.trans r)).le
  have v := minimax (contaminated n i h) e b
  have a : Repeats n .rare := ⟨by decide,allowed_iff.mpr b⟩
  have f : Repeats n .both := ⟨by decide,allowed_iff.mpr b⟩
  have z : total c / (2-rate n) ≤ disagreement n c ↔ tieFraction n ≤ c := by
    rw [late x,tie_iff]
  simp only [regret,Robust,ite_eq_right r.not_ge,ite_eq_right x.not_ge,z] at v
  refine ⟨v.1,fun m => (v.2 m).trans ⟨And.right,fun u => ⟨?_,u⟩⟩⟩
  rcases u with rfl|⟨rfl,_⟩ <;> assumption

end Uncertain

end Rati.Condensation.NoisyParity.Masks.Interactive.Copies

/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.OrderedSwitch

/-! # A monotone operating characteristic for any optimal rule

The rule can resolve ties arbitrarily. It cannot predict low
at a record and high at another giving strictly more evidence
of a larger contamination fraction.
-/

noncomputable section
namespace Rati.SLT.Switch
open Real Set MeasureTheory Rati.Learning LawFamily Filter Asymptotics
open scoped Topology

variable {A : Type*} [Fintype A] {P : unitInterval → ProbDist A ℝ}
    {B k L U t w z r a b c K T : ℝ} {x y : unitInterval} {f : A → Bool} {g : A → Bool}
variable {i j : A}
open LikelihoodOrder

theorem Optimal.ordered (hf : Optimal P f B U w) (hc : ∀ i, Continuous fun u => P u i)
    (hb : 0 < B) (hu : 0 ≤ U) (hw : w ∈ Ioc (0 : ℝ) 1)
    (h : Before P i j) (hi : f i = false) : f j = false := by
  let x : unitInterval := ⟨w, hw.1.le, hw.2⟩
  have he : P x i * gain P B U w j < P x j * gain P B U w i :=
    gain_order hc h hb hu (x := x) hw.1
  cases hj : f j with
  | false => rfl
  | true =>
    have h₁ := mul_nonpos_of_nonneg_of_nonpos ((P x).nonneg j) ((hf.gain_sign hc i).1 hi)
    have h₂ := mul_nonneg ((P x).nonneg i) ((hf.gain_sign hc j).2 hj)
    exact False.elim (he.not_ge (h₁.trans h₂))

theorem Optimal.miss_mono (hf : Optimal P f B U w) (hc : ∀ i, Continuous fun u => P u i)
    (hb : 0 < B) (hu : 0 ≤ U) (hw : w ∈ Ioc (0 : ℝ) 1) (ho : Ordered P) :
    Monotone fun v => miss (P v) f := by
  refine ho (fun i => if f i then 0 else 1) (fun i j h => ?_)
  cases hi : f i with
  | false => simp [hf.ordered hc hb hu hw h hi]
  | true => simp; split <;> norm_num

theorem Optimal.accept_anti (hf : Optimal P f B U w) (hc : ∀ i, Continuous fun u => P u i)
    (hb : 0 < B) (hu : 0 ≤ U) (hw : w ∈ Ioc (0 : ℝ) 1) (ho : Ordered P) :
    Antitone fun v => accept (P v) f := by
  intro u v h
  have he : miss (P u) f ≤ miss (P v) f := hf.miss_mono hc hb hu hw ho h
  linarith only [he, accept_add_miss (P u) f, accept_add_miss (P v) f]

end Rati.SLT.Switch

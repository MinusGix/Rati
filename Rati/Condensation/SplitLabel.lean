/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.BinaryRecord

/-!
# Splitting one shared label by a second reader's test

Suppose one label exactly identifies one value of the first report.
Splitting that label by any binary test of the second report increases
the message entropy and the first conditional entropy by the same
amount. The other conditional entropy and the joint cost stay fixed.
-/

noncomputable section
namespace Rati.Condensation.Law
open Real Set Rati.Learning

variable {E S X Y A : Type} [Fintype E] (μ : Law E)

/-- A binary test can fire only at one conditioning value. -/
theorem given_one_fiber [Finite X] {t : E → Bool} {x : E → X} {i : X} {q : ℝ}
    (only : ∀ w, t w = true → x w = i) (hit : μ.mass t true = μ.mass x i * q) :
    μ.given t x = μ.mass x i * binEntropy q := by
  classical
  let := Fintype.ofFinite X
  let rate (a : X) := if a = i then q else 0
  have h (a : X) : μ.mass (fun w => (t w,x w)) (true,a) = μ.mass x a * rate a := by
    by_cases e : a = i
    · subst a
      rw [show rate i = q from ite_eq_left rfl,← hit]
      apply Finset.sum_congr rfl
      intro w _
      by_cases b : t w = true
      · simp [b,only w b]
      simp [b]
    rw [show rate a = 0 from ite_eq_right e,mul_zero]
    exact Finset.sum_eq_zero fun w _ => ite_eq_right fun b =>
      e ((Prod.mk.inj b).2.symm.trans (only w (Prod.mk.inj b).1))
  rw [μ.given_binary t x rate h,Finset.sum_eq_single i]
  · simp [rate]
  · intro a _ ne
    simp [rate,ne]
  simp

/-- A refinement whose only changing label is an entire fiber of
one report. The test is recoverable from the old label and the
opposite report. This lemma permits unused labels. -/
theorem split_label [Finite S] [Finite X] {x : E → X} {y : E → Y}
    {s : E → S} {a : E → A} {t : E → Bool} {k : S} {i : X} {q : ℝ}
    (fiber : ∀ w, s w = k ↔ x w = i)
    (only : ∀ w, t w = true → x w = i)
    (hit : μ.mass t true = μ.mass x i * q)
    (reads : Function.FactorsThrough t (fun w => (s w, y w)))
    (part : ∀ u v, a u = a v ↔ s u = s v ∧ t u = t v) :
    μ.H a = μ.H s + μ.mass x i * binEntropy q ∧
    μ.given a x = μ.given s x + μ.mass x i * binEntropy q ∧
    μ.given a y = μ.given s y := by
  classical
  have l : μ.mass s k = μ.mass x i :=
    Finset.sum_congr rfl fun w _ => if_congr (fiber w) rfl rfl
  have r : μ.mass (fun w => (s w,x w)) (k,i) = μ.mass x i := by
    apply Finset.sum_congr rfl
    intro w _
    simp [fiber]
  have one (w) (b : t w = true) := (fiber w).mpr (only w b)
  have u := μ.given_one_fiber one (hit.trans (by rw [l]))
  have v := μ.given_one_fiber (x := fun w => (s w,x w))
    (fun w b => Prod.ext (one w b) (only w b)) (hit.trans (by rw [r]))
  rw [given,l] at u
  rw [given,r] at v
  have a₁ : μ.H a = μ.H (fun w => (t w,s w)) := μ.H_congr (by simp [part,and_comm])
  have a₂ : μ.H (fun w => (a w,x w)) = μ.H (fun w => (t w,s w,x w)) :=
    μ.H_congr (by simp [part,and_assoc,and_left_comm])
  have a₃ : μ.H (fun w => (a w,y w)) = μ.H (fun w => (s w,y w)) := by
    apply μ.H_congr
    simp only [Prod.mk.injEq,part]
    exact fun _ _ => ⟨fun e => ⟨e.1.1,e.2⟩,fun e => ⟨⟨e.1,reads (Prod.ext e.1 e.2)⟩,e.2⟩⟩
  refine ⟨?_,?_,?_⟩
  · rw [a₁]
    linarith only [u]
  · rw [given,given,a₂]
    linarith only [v]
  rw [given,given,a₃]

end Rati.Condensation.Law

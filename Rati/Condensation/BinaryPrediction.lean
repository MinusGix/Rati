/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.BinaryRecord
import Rati.Condensation.Translation

/-!
# Residual entropy and prediction of a binary target

For a binary target the error indicator and the prediction together
recover the target. This is the binary case of Fano's inequality.
-/

noncomputable section
namespace Rati.Condensation.Law
open Real Set Rati.Learning

variable {E X S : Type} [Fintype E] (μ : Law E)

theorem given_le_H (s : E → S) (x : E → X) : μ.given s x ≤ μ.H s := by
  have h := μ.given_le s (f := fun _ => ()) (g := x) (fun _ _ _ => rfl)
  refine h.trans_eq ?_
  rw [given,H_const,sub_zero]
  exact μ.H_congr (by simp)

theorem binary_prediction (x : E → Bool) (s : E → S) (d : S → Bool) :
    μ.given x s ≤ binEntropy (μ.error x s d) := by
  let bad (w : E) : Bool := xor (x w) (d (s w))
  have m : μ.mass bad true = μ.error x s d := by
    apply Finset.sum_congr rfl
    intro w _
    dsimp only [bad]
    by_cases e : x w = d (s w)
    · simp [e]
    have a : xor (x w) (d (s w)) = true := by
      cases h : x w <;> cases u : d (s w) <;> grind
    simp [a,e]
  have same : μ.given x s = μ.given bad s := by
    rw [given,given]
    apply congrArg (· - μ.H s)
    apply μ.H_congr
    intro u v
    by_cases h : s u = s v
    · simp only [Prod.mk.injEq,h,bad]
      cases x u <;> cases x v <;> cases d (s v) <;> simp
    simp [h]
  rw [same,← m,← H_binary]
  exact μ.given_le_H bad s

theorem binary_error_floor (x : E → Bool) (s : E → S) {p : ℝ} (hi : p ≤ 1 / 2)
    (h : binEntropy p ≤ μ.given x s) (d : S → Bool) : p ≤ μ.error x s d := by
  have z : 0 ≤ μ.error x s d := Finset.sum_nonneg
    (fun w _ => mul_nonneg (μ.p.nonneg _) (by dsimp only; split <;> norm_num))
  by_contra! lt
  exact (h.trans (μ.binary_prediction x s d)).not_gt
    (binEntropy_strictMonoOn ⟨z,by linarith only [lt,hi]⟩
      ⟨z.trans lt.le,by linarith only [hi]⟩ lt)

/-- One decision rule attains the best probability of error
for every target in the given family. -/
def Predicts {I : Type} (x : I → E → Bool) (s : E → S) (r : I → ℝ) :=
  ∃ d : S → Bool, ∀ i, μ.error (x i) s d = r i ∧ ∀ f, r i ≤ μ.error (x i) s f

variable {F I Z : Type} [Fintype F] {μ} {x : I → E → Bool} {s : E → S} {r : I → ℝ}

theorem Push.error {ν : Law F} {p : F → E} (h : ν.Push μ p) (b : E → Bool) (s : E → S)
    (d : S → Bool) : ν.error (b ∘ p) (s ∘ p) d = μ.error b s d :=
  h.expect (fun w => @ite ℝ (b w = d (s w)) (Classical.propDecidable _) 0 1)

theorem Predicts.pull {ν : Law F} {p : F → E} (a : μ.Predicts x s r)
    (h : ν.Push μ p) : ν.Predicts (fun i => x i ∘ p) (s ∘ p) r := by
  simpa only [Predicts,h.error] using a

theorem Predicts.same {t : E → Z} (a : μ.Predicts x s r)
    (e : ∀ u v, s u = s v ↔ t u = t v) : μ.Predicts x t r := by
  have change_rule {B C : Type} {b : E → B} {c : E → C}
      (h : Function.FactorsThrough b c) (d : B → Bool) :
      ∃ f : C → Bool, ∀ i, μ.error (x i) c f = μ.error (x i) b d := by
    let f := Function.extend c (d ∘ b) (fun _ => false)
    refine ⟨f,fun i => ?_⟩
    have eq : f ∘ c = d ∘ b := (h.comp_left d).extend_comp _
    change μ.error (x i) (id : E → E) (f ∘ c) = μ.error (x i) id (d ∘ b)
    rw [eq]
  obtain ⟨d,g⟩ := a
  obtain ⟨f,u⟩ := change_rule (b := s) (c := t) (fun _ _ => (e _ _).mpr) d
  refine ⟨f,fun i => ⟨(u i).trans (g i).1,fun k => ?_⟩⟩
  obtain ⟨q,v⟩ := change_rule (b := t) (c := s) (fun _ _ => (e _ _).mp) k
  exact ((g i).2 q).trans_eq (v i)

end Rati.Condensation.Law

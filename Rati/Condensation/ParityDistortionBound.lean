/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityDistortionKernel

/-!
# Lower bounds from pooled private entropy
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Distortion
open Real Set TwoReader Masks Rati.Learning

variable {E B : Type} [Fintype E] {μ : Law E} {z : E → Bool × Bool} {s : E → B}

/-- Twice the mean private entropy given an auxiliary. -/
def privateTotal (μ : Law E) (z : E → Bool × Bool) (s : E → B) :=
  μ.given (read false ∘ z) s + μ.given (read true ∘ z) s

theorem meanHelp_square {n : Noise} (push : μ.Push (square n) z) (s : E → B) :
    meanHelp μ (fun i => read i ∘ z) s =
      privateTotal μ z s / 2 + binEntropy n.p - μ.given z s := by
  rw [meanHelp,help_square push,help_square push,privateTotal]
  ring

/-- The two coordinates headed by a reader give the Fano branch of
the curve without requiring any support calculation. -/
theorem independent_floor {n : Noise} (push : μ.Push (square n) z) (s : E → B) :
    binEntropy n.p - privateTotal μ z s / 2 ≤ meanHelp μ (fun i => read i ∘ z) s := by
  have b : 0 ≤ privateTotal μ z s - μ.given z s :=
    residual_nonneg μ (fun i => read i ∘ z) s
  rw [meanHelp_square push]
  linarith only [b]

namespace Interior

variable (u : Interior)

/-- Every label gives one of the two specified posterior laws. -/
def Matches (μ : Law E) (z : E → Bool × Bool) (s : E → B) : Prop :=
  ∀ a, ∃ b, μ.posterior z s (s a) = (u.table b).p.prob

theorem trial_matches : u.Matches u.trial source label := by
  intro a
  refine ⟨a.1,?_⟩
  have h := (uniform Bool).posterior_compound u.table u.trial source label
    u.trial.push_id (fun _ _ => Iff.rfl) a
  exact h.trans (funext (u.table a.1).push_id)

theorem support (push : μ.Push (square u.n) z) (s : E → B) :
    let bound := u.weight * privateTotal μ z s + (square u.n).p.expect u.certificate.penalty
    μ.given z s ≤ bound ∧ (μ.given z s = bound ↔ u.Matches μ z s) := by
  have h := u.certificate.conditional μ z s u.table u.sides u.fit
  have k : μ.p.expect (u.certificate.penalty ∘ z) =
      (square u.n).p.expect u.certificate.penalty := push.expect _
  rw [k] at h
  exact h

theorem constant :
    2*u.weight*binEntropy u.t.p + (square u.n).p.expect u.certificate.penalty =
      binEntropy u.t.p + binEntropy u.n.p - shared u.n.p u.t.p := by
  have a := (u.support u.push label).2.mpr u.trial_matches
  rw [u.joint,privateTotal,u.private_entropy,u.private_entropy] at a
  linarith only [a]

/-- This support works on both sides of the budget. -/
theorem supporting_line (push : μ.Push (square u.n) z) (s : E → B) :
    shared u.n.p u.t.p + (u.weight - 1/2)*(2 * binEntropy u.t.p-privateTotal μ z s) ≤
      meanHelp μ (fun i => read i ∘ z) s := by
  rw [meanHelp_square push]
  linarith only [u.constant,(u.support push s).1]

theorem lower (push : μ.Push (square u.n) z) (h : privateTotal μ z s ≤ 2 * binEntropy u.t.p) :
    shared u.n.p u.t.p ≤ meanHelp μ (fun i => read i ∘ z) s :=
  (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr u.weight_mem.1.le)
    (sub_nonneg.mpr h))).trans (u.supporting_line push s)

/-- The lower bound is rigid. Even with the two entropy budgets
pooled, both marginals and all four conditional masses are forced. -/
theorem equality (push : μ.Push (square u.n) z) (h : privateTotal μ z s ≤ 2 * binEntropy u.t.p)
    (e : meanHelp μ (fun i => read i ∘ z) s ≤ shared u.n.p u.t.p) :
    privateTotal μ z s = 2 * binEntropy u.t.p ∧ u.Matches μ z s := by
  have gap : (u.weight - 1/2)*(2 * binEntropy u.t.p - privateTotal μ z s) ≤ 0 :=
    by linarith only [u.supporting_line push s,e]
  have eq := h.antisymm (sub_nonpos.mp
    (nonpos_of_mul_nonpos_right gap (sub_pos.mpr u.weight_mem.1)))
  refine ⟨eq,(u.support push s).2.mp ?_⟩
  have a := (u.support push s).1
  have b := (meanHelp_square push s).symm.trans_le e
  rw [eq] at a b ⊢
  linarith only [u.constant,a,b]

end Interior

end Rati.Condensation.NoisyParity.Words.Distortion

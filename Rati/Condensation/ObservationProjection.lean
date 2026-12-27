/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.SampledExperiment
import Rati.Condensation.Redraw

/-!
# Equality in law and conditional information under projection
-/

noncomputable section
namespace Rati.Condensation.Law
open Real Set Rati.Learning

variable {F G Z B E : Type} [Fintype F] [Fintype G]
  {ν : Law F} {ρ : Law G} {z : F → Z} {s : F → B} {p : G → Z} {t : G → B}

theorem SameLaw.of_expect (e : ∀ u : Z → ℝ, ν.p.expect (u ∘ z) = ρ.p.expect (u ∘ p)) :
    ν.SameLaw z ρ p := by
  classical
  intro a
  simpa [mass,ProbDist.expect,mul_ite] using e (fun i => if i = a then 1 else 0)

theorem SameLaw.given (e : ν.SameLaw (fun a => (z a, s a)) ρ (fun a => (p a, t a))) :
    ν.given z s = ρ.given p t :=
  congrArg₂ (· - ·) e.entropy (e.map Prod.snd).entropy

theorem SameLaw.observe [Fintype Z] [Fintype B] {μ : Law Z}
    (e : ν.SameLaw (fun a => (z a, s a)) ρ (fun a => (p a, t a)))
    (h : ν.Push μ z) (k : ρ.Push μ p) :
    h.observe s = k.observe t := by
  ext x b
  rw [h.observe_apply,k.observe_apply,e (x,b)]

/-- Forgetting part of the hidden state reduces the conditional
information in a refinement of the signal. -/
theorem given_gap {T : Type} (ν : Law F) {x : F → E} {r : F → T}
    (a : Function.FactorsThrough x z) (b : Function.FactorsThrough r s) :
    ν.given x r - ν.given x s ≤ ν.given z r - ν.given z s := by
  have g {D : Type} (q : F → D) : ν.H (fun w => (z w,x w,q w)) = ν.H (fun w => (z w,q w)) :=
    ν.H_congr fun _ _ => ⟨fun h => Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).2,
      fun h => Prod.ext (Prod.mk.inj h).1 (Prod.ext (a (Prod.mk.inj h).1) (Prod.mk.inj h).2)⟩
  have w := ν.given_le z (f := fun u => (x u,r u)) (g := fun u => (x u,s u))
    (fun _ _ h => Prod.ext (Prod.mk.inj h).1 (b (Prod.mk.inj h).2))
  unfold given at w ⊢
  rw [g,g] at w
  linarith only [w]

end Rati.Condensation.Law

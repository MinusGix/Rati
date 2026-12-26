/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.Correspondence

/-!
# Transport of finite observations and their conditional costs
-/

noncomputable section
namespace Rati.Condensation
open Rati.Learning

namespace Law.Push

variable {E F G S X : Type} [Fintype E] [Fintype F] [Fintype G]
    {μ : Law E} {ν : Law F} {ρ : Law G} {f : E → F} {g : F → G}

theorem comp (a : μ.Push ν f) (b : ν.Push ρ g) : μ.Push ρ (g ∘ f) :=
  fun x => (a.mass g x).trans (b x)

theorem given (a : μ.Push ν f) (s : F → S) (x : F → X) :
    μ.given (s ∘ f) (x ∘ f) = ν.given s x := by
  unfold Law.given
  rw [← a.H (fun w => (s w, x w)), ← a.H x]
  rfl

theorem refine_given (a : μ.Push ν f) (s : F → S) {x : F → X} {Y : Type} {y : E → Y}
    (reads : Function.FactorsThrough (x ∘ f) y) :
    μ.given (s ∘ f) y ≤ ν.given s x :=
  (μ.given_le _ reads).trans_eq (a.given s x)

end Law.Push

namespace Law
variable {E S X : Type} [Fintype E] (μ : Law E)

theorem given_le_H (s : E → S) (x : E → X) : μ.given s x ≤ μ.H s := by
  have h := μ.given_le s (f := fun _ => ()) (g := x) (fun _ _ _ => rfl)
  refine h.trans_eq ?_
  rw [given,H_const,sub_zero]
  exact μ.H_congr (by simp)

end Law

end Rati.Condensation

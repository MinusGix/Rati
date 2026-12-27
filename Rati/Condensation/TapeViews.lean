/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.TapeArray

/-!
# Correct posteriors given the entire table index

Fix the public index, including its component word. Each row has
the prescribed private seed marginals. Projecting a seed in each
chosen position therefore gives a product posterior.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Tape
open Real Set Rati.Learning

variable {E J Z T Q X U : Type} [Fintype E] [Fintype J] [Fintype U]
    {σ : Law J} {μ : Law E} {κ : Law U} {x : J × E → Z} {t : J × E → T}
    {q : J × E → Q} {z : J → E → U → E} {b : J → E → U → Q}
    {n k r : ℕ} {i : Fin k → Fin n} {ε : ℝ}
    {v : (Fin n → J) → Draw (LabelRow E U n)}

variable (σ) (h : Presentation μ κ x t q z b)
    (a : ∀ j, Matched μ (fun _ => κ) r (v j))

include h a

theorem posterior_view (l : Function.Injective i) (c : k ≤ r) (w : Worlds v) (u : Fin k → Z) :
    (law σ v).posterior (view i ∘ word n x ∘ point z v) Sigma.fst w.1 u =
      ∏ d, (σ.prod μ).posterior x t (t (label v w.1 (i d))) (u d) := by
  let j := w.1.1
  let m := w.1.2
  let y := (row v w.1).1
  let f := fun d => sectionAt x (j (i d)) ∘ z (j (i d)) (y (i d))
  have o := (book σ v).posterior_compound (fun e => (row v e).2.law) (law σ v)
    (view i ∘ word n x ∘ point z v) Sigma.fst (law σ v).push_id (fun _ _ => Iff.rfl) w
  have s := selected ((a j).row m) l c
  refine (congrFun o u).trans ((s.mass (applyWord f) u).trans ?_)
  rw [mass]
  exact Finset.prod_congr rfl fun d _ =>
    congrFun (h.posterior σ (j (i d)) (y (i d))) _

variable [Fintype Z] [Fintype T] {ρ : Law Z}

theorem exact_views (p : (σ.prod μ).Push ρ x) (d : ∀ j, Exact μ z j (v j)) :
    ((push σ d).comp (p.iid n)).ExactViews Sigma.fst
      (word n t ∘ label v ∘ Sigma.fst) (p.observe t) r := by
  apply (Push.exact_iff_posterior _ p (fun _ _ e => congrArg (word n t ∘ label v) e)).mpr
  intro k i l c
  exact ⟨(label_law σ a l c).map (word k t),posterior_view σ h a l c⟩

end Rati.Condensation.Law.Marginal.Tape

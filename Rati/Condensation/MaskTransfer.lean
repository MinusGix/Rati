/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.MaskFrontier

/-!
# Private decision regions are unchanged by further private refinement
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Private
open Real Set Rati.Learning Law

variable {E D X Y U V J A S : Type} [Fintype E] [Fintype D] [Fintype U] [Fintype V]
  {μ : Law E} {ν : Law D} {p : D → E} {x : Bool → E → X} {y : Bool → D → Y}

variable (push : ν.Push μ p)
  (reads : ∀ i, Function.FactorsThrough (x i ∘ p) (y i)) (same : info ν y ≤ info μ x)
  {loss : J → X × X → A → ℝ} {test : J → Y × Y → A → ℝ}
  (eq : ∀ j w a, test j (reports y w) a = loss j (reports x (p w)) a)
  {v : ℝ} {t : J → ℝ}

include push reads same

/-- The original deterministic plan can use the same two independent
masks on any finer source at the original information. -/
theorem transfer (α : Law U) (β : Law V) (s : E × U × V → S) :
    let q := Prod.map p (id : U × V → U × V)
    objective (ν.prod (α.prod β)) (masked y) (s ∘ q) ≤
      objective (μ.prod (α.prod β)) (masked x) s := by
  have law := push.prod_right (α.prod β)
  refine (objective_refinement law (x := masked x) (y := masked y) ?_ ?_ _).trans_eq
    (objective_pull law _ s)
  · intro i u w h
    have snd := congrArg Prod.snd h
    exact Prod.ext (reads i (congrArg Prod.fst h)) snd
  rwa [info_masked,info_masked]

include eq

/-- A second refinement at the same information is still admissible. -/
theorem forget (ok : Meets ν y test v t) : Meets μ x loss v t := by
  obtain ⟨F,Z,_,ρ,q,z,W,a,d,h,small,le,dec,c,g⟩ := ok
  refine ⟨F,Z,inferInstance,ρ,p ∘ q,z,W,a,d,h.comp push,
    fun i _ _ k => reads i (small i k),le.trans same,dec,c,fun j => ?_⟩
  simpa only [eq,Function.comp_apply] using g j

/-- Once arbitrary private detail is allowed, *all* attainable budgets
and decision losses for the original reports are invariant under any
further refinement preserving mutual information. This is a finite
statement with no slack. -/
theorem meets_refinement_iff [Finite J] :
    Meets ν y test v t ↔ Meets μ x loss v t := by
  let := Fintype.ofFinite J
  refine ⟨forget push reads same eq,fun ok => ?_⟩
  obtain ⟨_,b,_,_,_,_,α,β,_,s,d,_,_,c,g⟩ := ok.small
  refine of_mask α β _ d ((transfer push reads same α β s).trans (c.trans_le b)) (fun j => ?_)
  refine Eq.trans ?_ (((push.prod_right (α.prod β)).expect
    (fun w => loss j (reports x w.1) (d (s w)))).trans (g j))
  apply ProbDist.expect_congr
  intro w
  exact eq j w.1 _

end Rati.Condensation.TwoReader.Private

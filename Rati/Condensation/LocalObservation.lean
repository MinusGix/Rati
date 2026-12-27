/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.PublishedSource
import Rati.Condensation.RowPosterior
import Rati.Condensation.PosteriorBound
import Rati.Condensation.PosteriorValue
import Rati.Condensation.AgreementEntropy

/-!
# Exact posteriors for every small subword of the state

The message determines a whole word of labels. On the requested positions
its posterior is a product depending only on those labels.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal
open Real Set Rati.Learning

variable {E F D : Type} [Fintype E] [Fintype F] {n r : ℕ}
    {w : Law F} {P : F → Law E} {μ : Law E} {t : F → D} {d : Draw (RowData F E n)}
    {k : ℕ} {j : Fin k → Fin n}

open Record Function

variable (h : PublishedRows w P μ t r d)

open Classical in
private def indicator {X : Type} (z x : X) : ℝ := if x = z then 1 else 0

private theorem indicator_mean {X A : Type} [Fintype A] (σ : Law A) (u : A → X) (z : X) :
    σ.p.expect (fun i => indicator z (u i)) = σ.mass u z := by
  simp [indicator,ProbDist.expect,mul_ite,mass]

include h

theorem PublishedRows.read :
    FactorsThrough (word n t ∘ hidden d) (@Sigma.fst _ (fun i => (pair d i).Ω)) := by
  rintro ⟨i,a⟩ ⟨i',b⟩ (e : i = i')
  subst i'
  exact (h.row i).1.read a.1 b.1

theorem PublishedRows.posterior_tuple (p : Injective j) (b : k ≤ r)
    (v : Worlds d) (z : Fin k → E) :
    (law d).posterior (view j ∘ state d) Sigma.fst v.1 z =
      ∏ l, atLabel w t (t (hidden d v (j l))) (fun a => (P a).p (z l)) := by
  classical
  let i := v.1
  let g (x : Fin n → E) := indicator z (view j x)
  have a (y : Fin n → F) : ((d.get i).2 y).eval g = ∏ l, (P (y (j l))).p (z l) := by
    have e := (h.row i).2 y ((view_card j).trans b) g
      ((uses_view j).comp (indicator z))
    refine e.trans ?_
    change (tensor (P ∘ y)).p.expect g = _
    exact (indicator_mean _ (view j) z).trans (tensor_view (P ∘ y) p z)
  have m := d.law.posterior_compound (fun i => (pair d i).law) (law d)
    (view j ∘ state d) Sigma.fst (law d).push_id (fun _ _ => Iff.rfl) v
  refine (congrFun m z).trans ?_
  have e : (pair d i).eval (g ∘ Prod.snd) =
      (d.get i).1.eval (fun y => ((d.get i).2 y).eval g) :=
    Draw.bind_eval (d.get i).1 (fun y => ((d.get i).2 y).map (fun x => (y,x))) (g ∘ Prod.snd)
  refine Eq.trans ?_ (e.trans ?_)
  · exact (indicator_mean (pair d i).law (fun a => view j (state d ⟨i,a⟩)) z).symm
  simp_rw [a]
  exact (h.row i).1.average b p v.2.1 (fun l a => (P a).p (z l))

theorem PublishedRows.sufficient (p : Injective j) (b : k ≤ r) :
    (law d).given (view j ∘ state d) Sigma.fst =
      (law d).given (view j ∘ state d) (view j ∘ word n t ∘ hidden d) := by
  apply (law d).given_eq_of_read _ (fun _ _ e => congrArg (view j) (h.read e))
  intro z a c e
  refine (h.posterior_tuple p b a z).trans (Eq.trans ?_ (h.posterior_tuple p b c z).symm)
  refine Finset.prod_congr rfl fun l _ => ?_
  exact congrArg (fun y => atLabel w t y (fun i => (P i).p (z l))) (congrFun e l)

theorem PublishedRows.subword (p : Injective j) :
    (law d).Push (μ.iid k) (view j ∘ state d) :=
  h.push.comp (tensor_view (fun _ => μ) p)

theorem PublishedRows.recover [Fintype D] (p : Injective j) (b : k ≤ r) :
    ((h.subword p).observe (view j ∘ word n t ∘ hidden d)).BlackwellDominates
      ((h.subword p).observe Sigma.fst) := by
  apply (h.subword p).dominates_of_posterior
  intro a
  funext z
  exact ((law d).given_eq_iff_posterior _ (fun _ _ e => congrArg (view j) (h.read e))).mp
    (h.sufficient p b) a z

end Rati.Condensation.Law.Marginal

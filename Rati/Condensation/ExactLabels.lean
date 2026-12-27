/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.SparseLabels
import Rati.Condensation.Replay
import Rati.Condensation.ExactPosterior
import Rati.Condensation.ExactFull
import Rati.Condensation.ExactRefinement

/-!
# Turning a coupling of labels and posteriors into an exact code

The desired labels need only exist jointly with the old message.
They need not be readable from it. Thin the joint law, announce a
sparse index, and replay the source conditional on the old message.
The posterior of the entire source word is unchanged.
-/

noncomputable section
namespace Rati.Condensation.Law
open Real Set Rati.Learning

open Marginal Function
variable {E F G A U S X D : Type} [Fintype E] [Fintype F] [Fintype G] [Fintype A]
    [Fintype U] [Fintype S] [Fintype D]
    {μ : Law E} {ν : Law F} {ρ : Law G} {κ : Law U} {δ : Law A}
    {n k r : ℕ} {z : F → Fin n → E} {s : F → S} {y : F → Fin n → D}
    {p : G → E} {t : G → D} {x : Bool → F → X} {v : ℝ}

/-- The tuple conditions for an exact view without the decoder. -/
def LabelCoupling (ν : Law F) (z : F → Fin n → E) (s : F → S) (y : F → Fin n → D)
    (ρ : Law G) (p : G → E) (t : G → D) (r : ℕ) :=
  ∀ ⦃k : ℕ⦄ ⦃j : Fin k → Fin n⦄, Injective j → k ≤ r →
    ν.SameLaw (view j ∘ y) (ρ.iid k) (word k t) ∧
    ∀ w u, ν.posterior (view j ∘ z) s (s w) u =
      ∏ i, ρ.posterior p t (y w (j i)) (u i)

omit [Fintype S] in
theorem Push.posterior_pull {Z : Type} {u : A → F} (h : δ.Push ν u) (q : F → Z) (s : F → S)
    (b : S) : δ.posterior (q ∘ u) (s ∘ u) b = ν.posterior q s b := by
  funext a
  rw [posterior,posterior,h.mass,← h.mass (fun w => (q w,s w))]
  rfl

open TwoReader TwoReader.Experiment

omit [Fintype S] in
theorem LabelCoupling.code [Finite S] (a : LabelCoupling ν z s y ρ p t r)
    (h : ν.Push (μ.iid n) z) (g : ρ.Push μ p) (B : ℝ)
    (b : objective ν x s +
      (listSize (Fintype.card D) n r * exp (-B) + ν.shortfall s B) ≤ n * v) :
    ExactCodeOn h x (g.observe t) r v := by
  let _ := Fintype.ofFinite S
  obtain ⟨d,l,q,u⟩ := sparse_labels ν s y r
  obtain ⟨U,_,κ,f,e,c,m⟩ := l.replay
  let w := d.law.prod κ
  let s' : d.Ω × U → d.Ω := Prod.fst
  have read : FactorsThrough (s ∘ f) s' := fun i j z =>
    (c i).trans ((congrArg (s ∘ d.get) z).trans (c j).symm)
  have post {Z : Type} (p' : F → Z) (i : d.Ω × U) :
      w.posterior (p' ∘ f) s' (s' i) = ν.posterior p' s (s (d.get i.1)) := by
    have k := (w.given_eq_iff_posterior (p' ∘ f) read).mp
      ((m p').trans (e.given p' s).symm) i
    exact (funext k).trans ((e.posterior_pull p' s _).trans
      (congrArg (ν.posterior p' s) (c i)))
  have de : (e.observe s').decisions = (ν.push_id.observe s).decisions := by
    apply Push.decisions_iff_posterior.mpr
    have same : w.SameLaw ((s ∘ d.get) ∘ s') ν s := fun j =>
      ((d.law.prod_fst κ).mass (s ∘ d.get) j).trans (l j)
    rw [show w.posterior f s' ∘ s' = ν.posterior id s ∘ ((s ∘ d.get) ∘ s')
      from funext (post id)]
    exact same.map _
  refine ⟨_,_,inferInstance,inferInstance,w,f,s',y ∘ d.get ∘ s',e,?_,?_⟩
  · rw [objective_difference x de,
      show w.H s' = d.law.H id from (d.law.prod_fst κ).H id]
    exact (add_le_add le_rfl (u B)).trans b
  apply ((e.comp h).exact_iff_posterior g (fun _ _ l => congrArg (y ∘ d.get) l)).mpr
  intro k j i r'
  obtain ⟨lh,ph⟩ := a i r'
  exact ⟨fun b => ((d.law.prod_fst κ).mass (view j ∘ y ∘ d.get) b).trans
    ((q j r' b).trans (lh b)),fun a v => (congrFun (post (view j ∘ z) a) v).trans
      (ph (d.get a.1) v)⟩

end Rati.Condensation.Law

/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityBlockDecoder
import Rati.Condensation.BlockDecision

/-!
# All decision problems at the optimal binary block rate
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words
open Real Set TwoReader Masks Rati.Learning

variable {A J : Type} (n : Noise) (loss : J → Bool × Bool → A → ℝ) (t : J → ℝ)

/-- A fair bit b and a randomized action given b. The pair is drawn
from the corresponding posterior independently of the action given b.
K can encode any finite joint law of the bit and the action. -/
def ViaBit : Prop :=
  ∃ (K : Type) (_ : Fintype K) (w : Law K) (b : K → Bool) (a : K → A),
    w.Push (uniform Bool) b ∧
    ∀ j, w.p.expect (fun k => (raised n (b k)).p.expect (fun z => loss j z (a k))) = t j

/-- This identifies the entire decision region at the limiting cost,
including auxiliary randomization and multiple tests at once. -/
theorem feasible_via_bit :
    Feasible (square n) read loss (binaryRate n.p) t ↔ ViaBit n loss t := by
  constructor
  · rintro ⟨F,_,ν,z,B,q,d,push,c,h⟩
    obtain ⟨lo,iff⟩ := optimum_iff n push q
    obtain ⟨f,law,post,_⟩ := (iff.mp (c.antisymm lo)).representation push
    obtain ⟨K,_,w,G,_,σ,u,p,same,_⟩ := ν.decompose q
    let l := fun k => q (u ⟨k,Classical.choice (σ k).nonempty⟩)
    have tag (k) (v : G k) : q (u ⟨k,v⟩) = l k := (same _ _).mpr rfl
    have branch (k) : (σ k).Push (raised n (f (l k))) (fun v => z (u ⟨k,v⟩)) := by
      obtain ⟨v⟩ := (σ k).nonempty
      have e := post (u ⟨k,v⟩)
      rw [w.posterior_compound σ ν z q p same,tag] at e
      exact congrFun e
    refine ⟨K,inferInstance,w,f ∘ l,d ∘ l,?_,fun j => ?_⟩
    · have a : ν.Push (uniform Bool) (f ∘ q) :=
        law.comp ((uniform Bool).compound_fst (raised n))
      intro i
      rw [← (w.compound_fst σ).mass (f ∘ l),← (p.comp a) i]
      apply congrArg (fun g => (w.compound σ).mass g i)
      funext k
      exact (congrArg f (tag k.1 k.2)).symm
    refine Eq.trans ?_ (h j)
    rw [← (w.compound_mixture σ p) (fun a => loss j (reports read (z a)) (d (q a)))]
    apply ProbDist.expect_congr
    intro k
    refine ((branch k).expect (fun v => loss j v (d (l k)))).symm.trans ?_
    apply ProbDist.expect_congr
    intro v
    dsimp only [Function.comp_apply]
    rw [tag]
    rfl
  rintro ⟨K,_,w,b,a,h,c⟩
  let σ := fun k => raised n (b k)
  let ν := w.compound σ
  let z := fun e : (Σ _ : K, Bool × Bool) => e.2
  have push : ν.Push (square n) z := by
    intro v
    rw [Law.compound_mass,← triple_push n v,triple,Law.compound_mass]
    exact h.expect (fun r => (raised n r).mass id v)
  have ok : Extremal n ν z Sigma.fst := by
    intro e
    exact ⟨b e.1,(w.posterior_compound σ ν z Sigma.fst ν.push_id (fun _ _ => Iff.rfl) e).trans
      (funext (σ e.1).push_id)⟩
  refine ⟨_,_,ν,z,K,Sigma.fst,a,push,((optimum_iff n push _).2.mpr ok).le,fun j => ?_⟩
  rw [Law.compound_expect]
  exact c j

/-- For finite actions and finite lists of tests the auxiliary formula
is equivalent to an operational claim about long words. -/
theorem playable_via_bit [Finite A] [Finite J] :
    Playable (square n) read loss (binaryRate n.p) t ↔ ViaBit n loss t :=
  playable_iff.trans (feasible_via_bit n loss t)

end Rati.Condensation.NoisyParity.Words

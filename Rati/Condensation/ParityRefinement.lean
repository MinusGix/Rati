/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.PrivateMasks
import Rati.Condensation.ParityBlockLink

/-!
# Finer parity reports at the original mutual information
-/

noncomputable section
namespace Rati.Condensation
open Real Set Law

namespace NoisyParity.Refined
open NoisyParity.Masks NoisyParity.Words TwoReader

variable {E X : Type} [Fintype E] {n : Noise} {μ : Law E}
  {x : Bool → E → X} {b : E → Bool × Bool}

/-- Arbitrary finite reports, each retaining its original bit. Extra
distinctions between reports do not increase mutual information. -/
structure Experiment (n : Noise) (μ : Law E) (x : Bool → E → X)
    (b : E → Bool × Bool) : Prop where
  push : μ.Push (square n) b
  reads : ∀ i, Function.FactorsThrough (read i ∘ b) (x i)
  same : info μ x ≤ log 2 - binEntropy n.p

theorem Experiment.pull {D : Type} [Fintype D] {ρ : Law D} {a : D → E}
    (h : Experiment n μ x b) (p : ρ.Push μ a) :
    Experiment n ρ (fun i => x i ∘ a) (b ∘ a) :=
  ⟨p.comp h.push,fun i _ _ e => h.reads i e,(info_pull p x).trans_le h.same⟩

variable {U D : Type} [Fintype U] [Fintype D]

/-- Put the two private draws in the order used in the parity problem. -/
def arrange (w : (Bool × Bool) × (Bool → U)) : Masks.World U U :=
  ((w.1.1,w.2 false),(w.1.2,w.2 true))

theorem arrange_push (n : Noise) (α : Law U) :
    ((square n).prod (piLaw (fun _ : Bool => α))).Push (Masks.law n α α) arrange := by
  rintro ⟨⟨a,u⟩,c,v⟩
  let k : Bool → U := fun i => if i then v else u
  rw [mass,Finset.sum_eq_single ((a,c),k)]
  · have hit : arrange ((a,c),k) = ((a,u),(c,v)) := rfl
    simp only [hit,↓reduceIte,Law.prod_apply,piLaw_apply,Fintype.prod_bool,law_apply]
    change cell n a c * (α.p v * α.p u) = _
    ring
  · rintro ⟨⟨s,t⟩,f⟩ _ ne
    refine ite_eq_right fun e => ne ?_
    simp only [arrange,Prod.mk.injEq] at e
    refine Prod.ext (Prod.ext e.1.1 e.2.1) (funext ?_)
    rintro (_|_)
    · exact e.1.2
    exact e.2.2
  simp

/-- The old experiment and a product-mask experiment live on the
same extension. Every signal has the same two entropy costs. -/
structure Model (n : Noise) (μ : Law E) (x : Bool → E → X)
    (b : E → Bool × Bool) (α : Law U) (ρ : Law D)
    (proj : D → Masks.World U U) (q : D → E) : Prop where
  push : ρ.Push (Masks.law n α α) proj
  lift : ρ.Push μ q
  agree : ∀ w, bits (proj w) = b (q w)
  reports : ∀ i, Function.FactorsThrough (x i ∘ q) (Masks.obs i ∘ proj)
  signal : ∀ {S : Type} (s : E → S) (i : Bool),
    ρ.given (s ∘ q) (Masks.obs i ∘ proj) = μ.given s (x i)

theorem Experiment.total (e : Experiment n μ x b) :
    μ.totalCorrelation x = (square n).totalCorrelation read := by
  refine le_antisymm ?_ (totalCorrelation_le e.push e.reads)
  rw [← info_eq_totalCorrelation,← info_eq_totalCorrelation,square_info]
  exact e.same

theorem Experiment.model (e : Experiment n μ x b) :
    ∃ (U D : Type) (_ : Fintype U) (_ : Fintype D) (α : Law U) (ρ : Law D)
      (proj : D → Masks.World U U) (q : D → E), Model n μ x b α ρ proj q := by
  obtain ⟨U,T,_,_,α,τ,q,h,hit⟩ := (private_masks_iff e.push e.reads).mp e.total
  let σ := (square n).prod (piLaw (fun _ : Bool => α))
  let proj := arrange (U := U) ∘ (Prod.fst : ((Bool × Bool) × (Bool → U)) × T → _)
  have eq (i) (w v) : (Masks.obs i ∘ proj) w = (Masks.obs i ∘ proj) v ↔
      (withMask read i ∘ Prod.fst) w = (withMask read i ∘ Prod.fst) v := by
    cases i <;> simp [proj,arrange,withMask,Words.read,Masks.obs]
  refine ⟨U,_,inferInstance,inferInstance,α,σ.prod τ,proj,q,
    (σ.prod_fst τ).comp (arrange_push n α),h.push,?_,?_,?_⟩
  · exact fun w => Prod.ext (hit w false).symm (hit w true).symm
  · exact fun i w v t => h.reads i ((eq i w v).mp t)
  intro S s i
  exact ((σ.prod τ).given_congr _ (eq i)).trans (h.signal s i)

variable {α : Law U} {ρ : Law D} {proj : D → Masks.World U U} {q : D → E}

/-- Transport the minimization problem exactly, with the original
shared alphabet and the same joint law of the bits and the signal. -/
theorem Model.cost (h : Model n μ x b α ρ proj q) (e : Experiment n μ x b)
    {S : Type} (s : E → S) :
    objective ρ (fun i => Masks.obs i ∘ proj) (s ∘ q) = objective μ x s := by
  have a := e.total
  rw [← info_eq_totalCorrelation,← info_eq_totalCorrelation,square_info] at a
  rw [objective,objective,h.signal,h.signal,h.lift.H,info_reports h.push,a]

end NoisyParity.Refined

end Rati.Condensation

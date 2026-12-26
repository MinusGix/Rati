/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.PrivateView
import Rati.Condensation.ObservationSeed

/-!
# Independent simulation of the extra detail in each report
-/

noncomputable section
namespace Rati.Condensation.Law
open Real Set Rati.Learning

variable {I E F : Type} [Fintype E] [Fintype F]
  {X Y K : I → Type} [∀ i, Fintype (K i)]
  {μ : Law E} {ν : Law F} {p : F → E}
  {x : (i : I) → E → X i} {y : (i : I) → F → Y i}
  {κ : ∀ i, Law (K i)} {r : (i : I) → E → K i → Y i}

/-- A collection of independent private draws. Each table uses the
local coarse input alone and draws from the correct conditional law. -/
structure LocalDraws (μ : Law E) (x : (i : I) → E → X i)
    (ν : Law F) (p : F → E) (y : (i : I) → F → Y i)
    (κ : ∀ i, Law (K i)) (r : (i : I) → E → K i → Y i) : Prop where
  push : ν.Push μ p
  reads : ∀ i, Function.FactorsThrough (x i ∘ p) (y i)
  uses : ∀ i, Function.FactorsThrough (r i) (x i)
  supported : ∀ i w k, ∃ v, y i v = r i w k ∧ x i (p v) = x i w
  row : ∀ i w v, x i w = x i (p v) →
    (κ i).mass (r i w) (y i v) = ν.mass (y i) (y i v) / μ.mass (x i) (x i w)

theorem local_draws (push : ν.Push μ p)
    (reads : ∀ i, Function.FactorsThrough (x i ∘ p) (y i)) :
    ∃ (T : I → Type) (_ : ∀ i, Fintype (T i)) (τ : ∀ i, Law (T i))
      (t : (i : I) → E → T i → Y i), LocalDraws μ x ν p y τ t := by
  have h (i : I) : μ.SameLaw (x i) ν (x i ∘ p) :=
    fun b => (push.mass (x i) b).symm
  choose T inst τ t use supp mass using fun i => (h i).refine (reads i)
  refine ⟨T,inst,τ,t,push,reads,use,supp,?_⟩
  intro i w v e
  rw [mass i w v e,push.mass,e]
  rfl

/-- Simultaneous local draws as a tuple of refined reports. -/
def drawAll (r : (i : I) → E → K i → Y i) (a : E × ((i : I) → K i)) (i : I) :=
  r i a.1 (a.2 i)

namespace LocalDraws

variable (d : LocalDraws μ x ν p y κ r)
include d

theorem local_read (i : I) : Function.FactorsThrough (fun w => drawAll r w i)
    (privateView x i) := by
  rintro ⟨u,b⟩ ⟨v,c⟩ h
  obtain ⟨e,t⟩ := Prod.mk.inj h
  change r i u (b i) = r i v (c i)
  exact congr (d.uses i e) t

theorem coarse (a : E × ((i : I) → K i)) (v : F) (i : I)
    (e : drawAll r a i = y i v) : x i a.1 = x i (p v) := by
  obtain ⟨u,hu,eq⟩ := d.supported i a.1 (a.2 i)
  exact eq.symm.trans (d.reads i (hu.trans e))

variable [Fintype I] [DecidableEq I]

/-- Joint probability assigned by the independent simulation, evaluated
at each tuple in the original support. -/
theorem weight (v : F) :
    (μ.prod (piLaw κ)).mass (drawAll r) (readings y v) =
      μ.mass (readings x) (readings x (p v)) *
        ∏ i, ν.mass (y i) (y i v) / μ.mass (x i) (x i (p v)) := by
  classical
  let price := ∏ i, ν.mass (y i) (y i v) / μ.mass (x i) (x i (p v))
  rw [mass,Fintype.sum_prod_type,mass,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro w _
  by_cases hit : readings x w = readings x (p v)
  · simp only [hit,↓reduceIte]
    have h (i) : x i w = x i (p v) := congrFun hit i
    have e : (piLaw κ).mass (fun u i => r i w (u i)) (readings y v) = price := by
      rw [piLaw_mass κ (fun i => r i w)]
      refine Finset.prod_congr rfl fun i _ => ?_
      exact (d.row i w v (h i)).trans (by rw [h])
    rw [show (∏ i, ν.mass (y i) (y i v) / μ.mass (x i) (x i (p v))) =
      (piLaw κ).mass (fun u i => r i w (u i)) (readings y v) from e.symm]
    simp only [mass,Finset.mul_sum,prod_apply,mul_ite,mul_zero]
    apply Finset.sum_congr rfl
    intro u _
    have a : drawAll r (w,u) = fun i => r i w (u i) := rfl
    by_cases b : (fun i => r i w (u i)) = readings y v <;> simp [a,b]
  have miss (u) : drawAll r (w,u) ≠ readings y v := fun e =>
    hit (funext fun i => d.coarse (w,u) v i (congrFun e i))
  simp [miss,hit]

end LocalDraws

end Rati.Condensation.Law

/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.ExperimentPrice

/-!
# The three separate rates for a single draw

The indices some i and none denote reader i and the union.
Each entry includes the common information rate and the private
conditional entropies, less the entropy of the original report.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

variable {E X F B : Type} [Fintype E] [Fintype F]
    {μ : Law E} {ν : Law F} {p : F → E} {x : Bool → E → X} {v : ℝ}

def costs (x : Bool → E → X) (_ : ν.Push μ p) (q : F → B) : Option Bool → ℝ
  | some i => ν.given (x i ∘ p) q + (μ.H id - ν.given p q) - μ.H (x i)
  | none => ν.given (x false ∘ p) q + ν.given (x true ∘ p) q +
      (μ.H id - ν.given p q) - μ.H (reports x)

theorem costs_le (h : ν.Push μ p) (q : F → B) :
    costs x h q ≤ (fun _ => v) ↔ price x h q ≤ v := by
  rw [price_iff]
  constructor
  · exact fun a => ⟨a (some false),a (some true),a none⟩
  rintro ⟨l,k,j⟩ (_|(_|_))
  · exact j
  · exact l
  exact k

theorem max_costs (x : Bool → E → X) (h : ν.Push μ p) (q : F → B) :
    price x h q = max (max (costs x h q (some false)) (costs x h q (some true)))
      (costs x h q none) := price_rates x h q

variable {D : Type} [Fintype D]

def Allocated (μ : Law E) (x : Bool → E → X) (K : Channel E D ℝ)
    (r : Option Bool → ℝ) : Prop :=
  ∃ (F B : Type) (_ : Fintype F) (_ : Fintype B) (ν : Law F)
      (p : F → E) (q : F → B) (h : ν.Push μ p),
    costs x h q ≤ r ∧ (h.observe q).BlackwellDominates K

/-- Component budgets for delivering the target to tolerance t. -/
def Budgets (μ : Law E) (x : Bool → E → X) (K : Channel E D ℝ) (t : ℝ) :
    Set (Option Bool → ℝ) :=
  {p | ∃ L, Allocated μ x L p ∧ ∀ z, tvDist (K z) (L z) ≤ t}

variable {K : Channel E D ℝ} {r : Option Bool → ℝ} {t : ℝ}

theorem budgets_design :
    r ∈ Budgets μ x K t ↔
      ∃ (F B : Type) (_ : Fintype F) (_ : Fintype B) (ν : Law F)
        (p : F → E) (q : F → B) (h : ν.Push μ p),
        costs x h q ≤ r ∧ (h.observe q).Simulates K t := by
  constructor
  · rintro ⟨_,⟨F,B,i,j,ν,p,q,h,b,G,rfl⟩,k⟩
    exact ⟨_,_,i,j,ν,p,q,h,b,G,k⟩
  rintro ⟨F,B,i,j,ν,p,q,h,b,G,k⟩
  exact ⟨_,⟨_,_,i,j,ν,p,q,h,b,G,rfl⟩,k⟩

theorem budgets_mono {s : Option Bool → ℝ} (a : r ∈ Budgets μ x K t) (h : r ≤ s) :
    s ∈ Budgets μ x K t := by
  obtain ⟨_,_,i,j,ν,p,q,g,b,l⟩ := budgets_design.mp a
  exact budgets_design.mpr ⟨_,_,i,j,ν,p,q,g,b.trans h,l⟩

end Rati.Condensation.TwoReader.Experiment

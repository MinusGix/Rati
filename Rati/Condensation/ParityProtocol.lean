/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityLocalRule

/-!
# Shared and private records under a communication restriction
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks
open Local TwoReader

/-- A restriction on which shared partitions the senders can compute.
The extension and private records are always free to vary. -/
structure Protocol where
  accepts : ∀ {U V E S : Type}, (E → World U V) → (E → S) → Prop
  rename : ∀ {U V E S T : Type} {π : E → World U V} {s : E → S} {t : E → T},
    accepts π s → (∀ i j, t i = t j ↔ s i = s j) → accepts π t

namespace Protocol

variable (P : Protocol) {U V E S : Type} [Fintype U] [Fintype V] [Fintype E]
  {n : Noise} {μ : Law U} {ν : Law V} {ρ : Law E} {proj : E → World U V}
  {Y : Finset Bool → Type} {a : (D : Finset Bool) → E → Y D} {z : ℝ × ℝ × ℝ}

/-- Exact excesses for fixed mask laws. -/
def available (n : Noise) (μ : Law U) (ν : Law V) : Set (ℝ × ℝ × ℝ) :=
  {z | ∃ (E : Type) (_ : Fintype E) (ρ : Law E) (proj : E → World U V)
      (Y : Finset Bool → Type) (a : (D : Finset Bool) → E → Y D),
    ρ.Push (law n μ ν) proj ∧ Decodes (fun i => obs i ∘ proj) a ∧
    P.accepts proj (a Finset.univ) ∧ excesses ρ (fun i => obs i ∘ proj) a = z}

/-- Exact excesses when the independent private laws may be chosen. -/
def attainable (n : Noise) : Set (ℝ × ℝ × ℝ) :=
  {z | ∃ (U V : Type) (_ : Fintype U) (_ : Fintype V) (μ : Law U) (ν : Law V),
    z ∈ P.available n μ ν}

/-- Simultaneous feasibility of three possibly unequal budgets. -/
def feasible (n : Noise) (t : ℝ × ℝ × ℝ) : Prop := ∃ z ∈ P.attainable n, z ≤ t

theorem of_available (h : z ∈ P.available n μ ν) : z ∈ P.attainable n :=
  ⟨U,V,inferInstance,inferInstance,μ,ν,h⟩

/-- Any admissible transcript is achievable with raw private reports. -/
theorem sent (n : Noise) (μ : Law U) (ν : Law V) (s : World U V → S)
    (h : P.accepts id s) :
    tableCosts n (Axis.ofMask μ) (Axis.ofMask ν) s ∈ P.available n μ ν := by
  let τ := law n μ ν
  refine ⟨_,inferInstance,τ,id,_,raw obs s,τ.push_id,raw_decodes obs s,?_,?_⟩
  · exact P.rename h (by simp [raw])
  exact (raw_excesses τ obs s).trans (sharedCosts_eq τ.push_id (f := s) (fun _ _ => Iff.rfl))

/-- A lower bound independent of the chosen decodable private records. -/
theorem table_le (push : ρ.Push (law n μ ν) proj) (dec : Decodes (fun i => obs i ∘ proj) a)
    {s : World U V → S} (same : ∀ i j, a Finset.univ i = a Finset.univ j ↔
      s (proj i) = s (proj j)) :
    tableCosts n (Axis.ofMask μ) (Axis.ofMask ν) s ≤ excesses ρ (fun i => obs i ∘ proj) a :=
  (sharedCosts_eq push same).symm.trans_le (sharedCosts_le ρ dec)

/-- Allowing more shared partitions preserves all attainable costs. -/
theorem monotone {P Q : Protocol}
    (h : ∀ {U V E S : Type} {π : E → World U V} {s : E → S}, P.accepts π s → Q.accepts π s) :
    P.available n μ ν ⊆ Q.available n μ ν := by
  rintro _ ⟨E,i,ρ,π,Y,a,p,d,k,e⟩
  exact ⟨E,i,ρ,π,Y,a,p,d,h k,e⟩

end Protocol

end Rati.Condensation.NoisyParity.Masks

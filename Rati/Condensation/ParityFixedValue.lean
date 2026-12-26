/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParitySolution
import Rati.Condensation.ParityFixedMasks
import Rati.Condensation.ParityCommonMask
import Rati.Condensation.TwoReaderMinimum

/-!
# The exact scope of a prescribed pair of mask laws

An arbitrary finite hidden extension can be optimized away with two
extra worlds. Failure of the event test above the crossing therefore
gives a strictly positive gap for the fixed pair of laws.
-/

noncomputable section
namespace Rati.Condensation
open TwoReader

namespace NoisyParity.Masks
open Priority

variable {U V E : Type} [Fintype U] [Fintype V] [Fintype E]
  {n : Noise} {μ : Law U} {ν : Law V} {ρ : Law E} {proj : E → World U V}
  {Y : Finset Bool → Type} {a : (B : Finset Bool) → E → Y B}

/-- The optimum for two prescribed independent private mask laws.
All finite hidden extensions and decodable records are still allowed. -/
def fixedValue (n : Noise) (μ : Law U) (ν : Law V) := (law n μ ν).bestExcess obs

theorem fixed_le (push : ρ.Push (law n μ ν) proj) (dec : Decodes (fun i => obs i ∘ proj) a) :
    fixedValue n μ ν ≤ worst ρ (fun i => obs i ∘ proj) a :=
  TwoReader.best_le push dec

theorem fixed_minimum (n : Noise) (μ : Law U) (ν : Law V) :
    ∃ (F : Type) (_ : Fintype F) (ρ : Law F) (p : F → World U V) (S : Type) (s : F → S),
      Fintype.card F ≤ 4 * Fintype.card U * Fintype.card V + 2 ∧
      ρ.Push (law n μ ν) p ∧ Decodes (fun i => obs i ∘ p) (raw (fun i => obs i ∘ p) s) ∧
      worst ρ (fun i => obs i ∘ p) (raw (fun i => obs i ∘ p) s) = fixedValue n μ ν := by
  obtain ⟨F,inst,ρ,p,S,s,card,h⟩ := TwoReader.minimum (law n μ ν) obs
  refine ⟨F,inst,ρ,p,S,s,card.trans_eq ?_,h⟩
  simp only [World,Fintype.card_prod,Fintype.card_bool]
  ring

theorem fixed_bounds (n : Noise) (μ : Law U) (ν : Law V) :
    optimum n ≤ fixedValue n μ ν ∧ fixedValue n μ ν ≤ n.target := by
  obtain ⟨_,_,_,_,_,_,_,push,d,eq⟩ := fixed_minimum n μ ν
  obtain ⟨_,_,dec,base⟩ := attainable n μ ν
  exact ⟨(optimum_le push d).trans_eq eq,(fixed_le (law n μ ν).push_id dec).trans_eq base⟩

/-- The event test also decides whether a fixed pair of laws can
approach the unrestricted optimum arbitrarily closely. -/
theorem fixed_eq_iff :
    fixedValue n μ ν = optimum n ↔ n.p ≤ star.p ∨ Weak.Fits n μ ν := by
  rw [← attains_iff]
  constructor
  · intro h
    obtain ⟨F,inst,ρ,p,_,_,_,push,d,eq⟩ := fixed_minimum n μ ν
    exact ⟨F,inst,ρ,p,_,_,push,d,eq.trans h⟩
  rintro ⟨_,_,_,_,_,_,push,d,eq⟩
  exact le_antisymm ((fixed_le push d).trans_eq eq) (fixed_bounds n μ ν).1

theorem fixed_lt_iff : fixedValue n μ ν < n.target ↔ Weak.CanSave n μ ν := by
  constructor
  · intro h
    obtain ⟨F,inst,ρ,p,_,_,_,push,d,eq⟩ := fixed_minimum n μ ν
    exact ⟨F,inst,ρ,p,_,_,push,d,eq.trans_lt h⟩
  rintro ⟨_,_,_,_,_,_,push,d,lt⟩
  exact (fixed_le push d).trans_lt lt

theorem fixed_strict (high : star.p < n.p) (μ : Law U) (size : Fintype.card U ≤ 2) :
    optimum n < fixedValue n μ μ := by
  apply (fixed_bounds n μ μ).1.lt_of_ne
  intro eq
  obtain lo|fit := fixed_eq_iff.mp eq.symm
  · exact high.not_ge lo
  have := fit.identical_lower (pinScore_pinned n high.le)
  omega

end NoisyParity.Masks

end Rati.Condensation

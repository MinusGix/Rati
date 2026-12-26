/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityFlagSlots

/-!
# Which mask laws attain the pin?

The two mask laws need to supply just two event probabilities in the
correct order. Neither a larger shared alphabet nor hidden randomness
can compensate for a missing probability.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak
open Real Set Rati.Learning Cells

open Priority TwoReader

variable {n : Noise} {U V S : Type} [Fintype U] [Fintype V] {μ : Law U} {ν : Law V} {q r : ℝ}

/-- The mask law has a subset of probability q. -/
def HasEvent (μ : Law U) (q : ℝ) : Prop := ∃ u : U → Bool, μ.mass u true = q

/-- The mask laws supply the two rates, in either priority order. -/
def Fits (n : Noise) (μ : Law U) (ν : Law V) : Prop :=
  let q := firstMark n (pinScore n)
  let r := secondMark n (pinScore n)
  (HasEvent μ q ∧ HasEvent ν r) ∨ (HasEvent ν q ∧ HasEvent μ r)

/-- Can this particular pair of laws achieve the unrestricted optimum?
All finite extensions and all decodable slot systems are allowed. -/
def Attains (n : Noise) (μ : Law U) (ν : Law V) : Prop :=
  ∃ (E : Type) (_ : Fintype E) (ρ : Law E) (proj : E → World U V)
    (Y : Finset Bool → Type) (a : (B : Finset Bool) → E → Y B),
    ρ.Push (law n μ ν) proj ∧ Decodes (fun i => obs i ∘ proj) a ∧
      worst ρ (fun i => obs i ∘ proj) a = optimum n

theorem InOrder.events {s : World U V → S}
    (o : InOrder n (Axis.ofMask μ) (Axis.ofMask ν) s) :
    HasEvent μ (firstMark n (pinScore n)) ∧ HasEvent ν (secondMark n (pinScore n)) := by
  obtain ⟨u,v,rates,_⟩ := o
  simp only [Local.rate_ofMask] at rates
  rcases rates with ⟨_,q,_,r⟩ | ⟨_,q,_,r⟩
  · exact ⟨⟨fun i => u (true, i),q⟩,⟨fun j => v (true, j),r⟩⟩
  · exact ⟨⟨fun i => u (false, i),q⟩,⟨fun j => v (false, j),r⟩⟩

private theorem make_flags (a : HasEvent μ (firstMark n (pinScore n)))
    (b : HasEvent ν (secondMark n (pinScore n))) :
    ∃ s : World U V → Bool × Bool, InOrder n (Axis.ofMask μ) (Axis.ofMask ν) s := by
  obtain ⟨u,hu⟩ := a
  obtain ⟨v,hv⟩ := b
  let f : Bool × U → Bool := fun i => i.1 && u i.2
  let g : Bool × V → Bool := fun j => j.1 && v j.2
  refine ⟨Local.flags f g,f,g,Or.inl ?_,fun _ _ => Iff.rfl⟩
  simp only [Local.rate_ofMask,Local.onBit,f,g,Bool.false_and,Bool.true_and,hu,hv]
  simp [Law.mass]

theorem PinnedShared.fits {E : Type} {proj : E → World U V} {s : E → S}
    (p : PinnedShared n μ ν proj s) : Fits n μ ν := by
  obtain ⟨_,form,_⟩ := p
  rcases form with l|r
  · exact Or.inl l.events
  · exact Or.inr r.events

theorem High.masks_necessary (h : High n) (a : Attains n μ ν) : Fits n μ ν := by
  obtain ⟨_,_,_,_,_,_,push,dec,opt⟩ := a
  rw [h.exact] at opt
  exact ((h.optimal_iff push dec).mp opt).1.fits

theorem Fits.table (fit : Fits n μ ν) :
    ∃ s : World U V → Bool × Bool, PinnedTable n (Axis.ofMask μ) (Axis.ofMask ν) s := by
  rcases fit with ⟨a,b⟩|⟨a,b⟩
  · obtain ⟨s,o⟩ := make_flags a b
    exact ⟨s,Or.inl o⟩
  · obtain ⟨s,o⟩ := make_flags a b
    exact ⟨s ∘ Prod.swap,Or.inr o⟩

/-- When the test passes, a deterministic three-label record with raw
private reports suffices, on the original pair of mask laws. -/
theorem High.realize (h : High n) (fit : Fits n μ ν) :
    ∃ s : World U V → Bool × Bool,
      worst (law n μ ν) obs (raw obs s) = optimum n := by
  obtain ⟨s,form⟩ := fit.table
  refine ⟨s,?_⟩
  rw [raw_worst,h.exact]
  exact (h.shared_iff (law n μ ν).push_id).mpr ⟨s,form,rfl⟩

/-- Exact test on the original masks. The quantifiers over extensions
and slots reduce to two subset probabilities. -/
theorem High.mask_iff (h : High n) : Attains n μ ν ↔ Fits n μ ν := by
  refine ⟨h.masks_necessary,fun fit => ?_⟩
  obtain ⟨s,cost⟩ := h.realize fit
  exact ⟨_,_,law n μ ν,id,_,raw obs s,(law n μ ν).push_id,raw_decodes obs s,cost⟩

end Rati.Condensation.NoisyParity.Masks.Weak

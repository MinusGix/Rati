/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveOrder
import Rati.Condensation.TwoReaderSaturation

/-!
# Classification of all optimal public and private records
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive
open Real Set Priority Local Parallel Dialogue TwoReader

variable {U V E S : Type} [Fintype U] [Fintype V] [Fintype E]
  {n : Noise} {μ : Law U} {ν : Law V} {ρ : Law E} {proj : E → World U V}
  {Y : Finset Bool → Type} {a : (D : Finset Bool) → E → Y D} {d : ℕ}

/-- The shared record is an ordered optimum, allowing either sender
first and any names for the labels on the extension. -/
def OptimalShared (n : Noise) (μ : Law U) (ν : Law V) (proj : E → World U V) (s : E → S) :=
  ∃ (T : Type) (f : World U V → T), EitherOrder n (Axis.ofMask μ) (Axis.ofMask ν) f ∧
    ∀ w z, s w = s z ↔ f (proj w) = f (proj z)

omit [Fintype E] in
theorem OptimalShared.two {s : E → S} (h : OptimalShared n μ ν proj s) : Public 2 proj s := by
  obtain ⟨T,f,k,e⟩ := h
  exact ⟨T,f,k.two,e⟩

/-- Equality classification for finite retained conversations on
extensions. The shared label must preserve precisely the three
outcomes of an optimal exchange. Private records have no surplus. -/
theorem optimal_records_iff (push : ρ.Push (law n μ ν) proj)
    (dec : Decodes (fun i => obs i ∘ proj) a) (sent : Public d proj (a Finset.univ)) :
    worst ρ (fun i => obs i ∘ proj) a = Dialogue.value n ↔
      OptimalShared n μ ν proj (a Finset.univ) ∧
      ∀ i, Function.FactorsThrough (a {i}) (fun w => (a Finset.univ w,obs i (proj w))) := by
  apply optimal_of_saturation (x := fun i => obs i ∘ proj) dec
  · intro e
    obtain ⟨T,f,k,m⟩ := sent
    rw [objective_eq_maxExcess,sharedCosts_eq push m] at e
    have g : Public d id f := ⟨_,f,k,fun _ _ => Iff.rfl⟩
    have z := (protocol d).sent n μ ν f g
    have l := (exact_minimum n).2 ⟨_,mem_iUnion.mpr ⟨d,(protocol d).of_available z⟩,rfl⟩
    exact ⟨T,f,(optimal_iff k).mp (e.antisymm l),m⟩
  rintro ⟨T,f,k,m⟩
  rw [saturated_iff,sharedCosts_eq push m]
  obtain ⟨j,_,c⟩ := k.costs
  exact ⟨k.price,by rw [c]; exact .inl ⟨rfl,rfl⟩⟩

/-- The private records, the mask laws and the shared partition
can all be kept unchanged when reducing an optimum to two messages. -/
theorem compress_optimal (push : ρ.Push (law n μ ν) proj)
    (dec : Decodes (fun i => obs i ∘ proj) a) (sent : Public d proj (a Finset.univ))
    (opt : worst ρ (fun i => obs i ∘ proj) a = Dialogue.value n) :
    Public 2 proj (a Finset.univ) :=
  ((optimal_records_iff push dec sent).mp opt).1.two

end Rati.Condensation.NoisyParity.Masks.Interactive

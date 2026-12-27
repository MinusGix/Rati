/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveOneOrder

/-!
# When a single message on prescribed masks attains the free-law optimum
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive.OneWay
open Real Set Priority Priority.Diagonal Local Parallel TwoReader

variable {U V E S : Type} [Fintype U] [Fintype V] [Fintype E]
  {n : Noise} {μ : Law U} {ν : Law V} {ρ : Law E} {proj : E → World U V}
  {Y : Finset Bool → Type} {a : (D : Finset Bool) → E → Y D} {q : ℝ}

omit [Fintype V] in
theorem Test.event {s : World U V → S} (t : Test (Axis.ofMask μ) s q) : Weak.HasEvent μ q := by
  obtain ⟨u,h,_⟩ := t
  rcases h with ⟨_,l⟩|⟨_,l⟩
  · exact ⟨fun i => u (true,i),(rate_ofMask _ _ _).symm.trans l⟩
  exact ⟨fun i => u (false,i),(rate_ofMask _ _ _).symm.trans l⟩

omit [Fintype V] in
theorem exists_test (V : Type) (h : Weak.HasEvent μ q) :
    ∃ s : World U V → Bool, Test (Axis.ofMask μ) s q := by
  obtain ⟨a,k⟩ := h
  let u := fun i : Bool × U => i.1 && a i.2
  refine ⟨u ∘ Prod.fst,u,Or.inl ?_,fun _ _ => Iff.rfl⟩
  simp only [rate_ofMask,onBit,u,Bool.false_and,Bool.true_and,k]
  simp [Law.mass]

/-- Even when the record lives on an extension, the best public
message induces a best partition on the original source. -/
theorem shared (push : ρ.Push (law n μ ν) proj)
    (dec : Decodes (fun i => obs i ∘ proj) a) {f : World U V → S}
    (k : Transcript 1 f) (m : ∀ w z, a Finset.univ w = a Finset.univ z ↔ f (proj w) = f (proj z))
    (e : maxExcess (excesses ρ (fun i => obs i ∘ proj) a) = Interactive.price n 1) :
    ∃ q, Best n q ∧ (Test (Axis.ofMask μ) f q ∨ Test (Axis.ofMask ν) (f ∘ Prod.swap) q) := by
  apply (optimal_iff k).mp
  have z := (Interactive.protocol 1).sent n μ ν f ⟨_,_,k,fun _ _ => Iff.rfl⟩
  exact ((maxExcess_mono (Protocol.table_le push dec m)).trans_eq e).antisymm
    ((Interactive.minimum n 1).2 ⟨_,(Interactive.protocol 1).of_available z,rfl⟩)

/-- Above the switch a single event on either side suffices.
At equality one can always fall back on the full bit. -/
theorem events_iff :
    (∃ z ∈ (Interactive.protocol 1).available n μ ν, maxExcess z = Interactive.price n 1) ↔
      n.p ≤ switchNoise.p ∨ Weak.HasEvent μ (mark n) ∨ Weak.HasEvent ν (mark n) := by
  constructor
  · rintro ⟨_,⟨_,_,_,_,_,_,push,dec,⟨S,f,k,m⟩,rfl⟩,e⟩
    obtain ⟨q,b,t⟩ := shared push dec k m e
    rcases b with ⟨lo,_⟩|⟨_,rfl⟩
    · exact Or.inl lo
    exact Or.inr (t.imp Test.event Test.event)
  intro h
  have w : ∃ q, Best n q ∧ (Weak.HasEvent μ q ∨ Weak.HasEvent ν q) := by
    rcases le_or_gt n.p switchNoise.p with l|l
    · exact ⟨1,.inl ⟨l,rfl⟩,.inl (Weak.HasEvent.full μ)⟩
    exact ⟨_,.inr ⟨l.le,rfl⟩,h.resolve_left l.not_ge⟩
  obtain ⟨q,b,l|r⟩ := w
  · exact ⟨_,send_mark n ν l,(cost_eq n b.mem).trans ((rates b.mem).mpr b)⟩
  obtain ⟨f,t⟩ := exists_test U r
  exact ⟨_,(Interactive.protocol 1).sent n μ ν (f ∘ Prod.swap)
    ⟨_,_,t.one.swap,fun _ _ => Iff.rfl⟩,(Axis.cost_swap n _ _ f).trans (t.price b _)⟩

end Rati.Condensation.NoisyParity.Masks.Interactive.OneWay

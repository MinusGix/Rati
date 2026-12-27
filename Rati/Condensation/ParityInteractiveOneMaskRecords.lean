/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveOneMaskExact
import Rati.Condensation.TwoReaderSaturation

/-!
# Private records and the exact mask requirement at one active mask
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive.OneMask
open Real Set Priority Priority.Diagonal Parallel TwoReader

open Local

variable {U E S : Type} [Fintype U] [Fintype E] {n : Noise} {d : ℕ}
  {μ : Law U} {ρ : Law E} {proj : E → World U Unit}
  {Y : Finset Bool → Type} {a : (D : Finset Bool) → E → Y D}
  {s : World U Unit → S}

/-- The original transcript is kept up to a relabeling. Neither
private slot may contain any extra uncertainty. -/
theorem records_iff (push : ρ.Push (law n μ (uniform Unit)) proj)
    (dec : Decodes (fun i => obs i ∘ proj) a) (h : Transcript d s)
    (e : ∀ w z, a Finset.univ w = a Finset.univ z ↔ s (proj w) = s (proj z)) :
    worst ρ (fun i => obs i ∘ proj) a = value n ↔
      Form n μ s ∧ ∀ i, Function.FactorsThrough (a {i})
        (fun w => (a Finset.univ w,obs i (proj w))) := by
  apply optimal_of_saturation (x := fun i => obs i ∘ proj) dec
  · rw [objective_eq_maxExcess,sharedCosts_eq push e]
    exact of_rectangle h.rectangular
  intro f
  rw [saturated_iff,sharedCosts_eq push e]
  obtain ⟨_,k,b⟩ := f.costs
  exact ⟨f.price,b.imp (fun l => ⟨l,k⟩) id⟩

theorem compress (push : ρ.Push (law n μ (uniform Unit)) proj)
    (dec : Decodes (fun i => obs i ∘ proj) a) (sent : Public d proj (a Finset.univ))
    (opt : worst ρ (fun i => obs i ∘ proj) a = value n) : Public 2 proj (a Finset.univ) := by
  obtain ⟨T,s,h,e⟩ := sent
  exact ⟨T,s,((records_iff push dec h e).mp opt).1.two,e⟩

theorem has_form (n : Noise) (w : Weak.HasEvent μ (width n))
    {b c} (p : Allowed n b c) :
    ∃ u : Bool × U → Bool, Form n μ (record u b c) := by
  obtain ⟨z,k⟩ := w
  let u := fun i : Bool × U => i.1 && z i.2
  refine ⟨u,u,b,c,Or.inl ?_,p,fun _ _ => Iff.rfl⟩
  simp only [rate_ofMask,onBit,u,Bool.false_and,Bool.true_and,k]
  simp [Law.mass]

theorem events_iff :
    (∃ z ∈ (Interactive.protocol 2).available n μ (uniform Unit), maxExcess z = value n) ↔
      Weak.HasEvent μ (width n) := by
  constructor
  · rintro ⟨_,⟨_,_,_,_,_,_,push,dec,⟨S,f,k,e⟩,rfl⟩,opt⟩
    exact ((records_iff push dec k e).mp opt).1.event
  intro a
  have h : ∃ b c, Allowed n b c := by
    rcases le_total n.p switchNoise.p with l|l
    · exact ⟨true,false,.inl ⟨l,rfl,rfl⟩⟩
    exact ⟨false,false,.inr ⟨l,rfl⟩⟩
  obtain ⟨b,c,p⟩ := h
  obtain ⟨u,t⟩ := has_form n a p
  exact ⟨_,(Interactive.protocol 2).sent n μ (uniform Unit) _
    ⟨_,_,t.two,fun _ _ => Iff.rfl⟩,t.price⟩

/-- A binary mask and the prescribed unmasked second reader suffice. -/
theorem binary (n : Noise) :
    ∃ μ : Law Bool, ∃ z ∈ (Interactive.protocol 2).available n μ (uniform Unit),
      maxExcess z = value n := by
  obtain ⟨μ,h⟩ := Weak.HasEvent.binary (width_unit_mem n)
  exact ⟨μ,events_iff.mpr h⟩

/-- On a prescribed law the only requirements are one event and
enough turns. At the switch the stop option already attains the price. -/
theorem attains_iff :
    (∃ z ∈ (Interactive.protocol d).available n μ (uniform Unit), maxExcess z = value n) ↔
      Weak.HasEvent μ (width n) ∧ (2 ≤ d ∨ 1 ≤ d ∧ switchNoise.p ≤ n.p) := by
  constructor
  · rintro ⟨z,k,v⟩
    have low := ((Interactive.minimum n d).2
      ⟨_,(Interactive.protocol d).of_available k,rfl⟩).trans_eq v
    obtain ⟨_,_,_,_,_,_,push,dec,⟨_,_,h,e⟩,rfl⟩ := k
    refine ⟨((records_iff push dec h e).mp v).1.event,?_⟩
    match d with
    | 0 => exact False.elim ((OneWay.gain n).not_ge (low.trans
        ((formula n).trans_le (min_le_right _ _))))
    | 1 => exact .inr ⟨le_rfl,le_of_not_gt fun l => ((helps n).mpr l).not_ge low⟩
    | _+2 => exact .inl (by omega)
  rintro ⟨w,h|⟨h,l⟩⟩
  · obtain ⟨z,k,e⟩ := events_iff.mpr w
    exact ⟨z,Protocol.monotone (P := Interactive.protocol 2)
      (fun a => Public.mono a h) k,e⟩
  refine ⟨_,Protocol.monotone (P := Interactive.protocol 1) (fun a => Public.mono a h)
    (OneWay.send_mark n (uniform Unit) w),?_⟩
  rw [OneWay.cost_eq n (width_unit_mem n),value,after l,OneWay.mark_cost]

end Rati.Condensation.NoisyParity.Masks.Interactive.OneMask

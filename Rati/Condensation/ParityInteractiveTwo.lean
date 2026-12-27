/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.TwoReaderReply
import Rati.Condensation.ParityInteractiveMinimum
import Rati.Condensation.ParityDialogueComparison

/-!
# Exact two-message price
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive
open Real Set Priority TwoReader

variable (n : Noise) {I J S : Type} [Fintype I] [Fintype J] {s : I × J → S}

/-- A one-reply partition on an abstract table is bounded below by
the same dialogue minimum, by sampling that table from the reports. -/
theorem reply_lower (x : Axis I) (y : Axis J) (h : Transcript.Reply s) :
    Dialogue.value n ≤ Axis.cost n x y s := by
  obtain ⟨U,V,_,_,μ,ν,l,r,a,_⟩ := Axis.realize n x y
  obtain ⟨A,B,_,_,f,g,k⟩ := h
  let t := s ∘ Prod.map l r
  have e : Dialogue.Exchange id t :=
    ⟨A,B,inferInstance,inferInstance,f ∘ l,fun z => g z ∘ r,fun w z => k _ _⟩
  have j := Dialogue.protocol.of_available (Dialogue.protocol.sent n μ ν t e)
  have b := (Dialogue.minimum n).2 ⟨_,j,rfl⟩
  rw [← Local.sharedCosts_eq (law n μ ν).push_id (s := t) (f := t) (fun _ _ => Iff.rfl),
    ← objective_eq_maxExcess] at b
  exact b.trans (Axis.cost_of_sampling s a)

/-- The choice of initial sender, early stopping and repeated
messages from the same side do not change the two-message price. -/
theorem two : price n 2 = Dialogue.value n := by
  apply le_antisymm
  · obtain ⟨z,⟨U,V,_,_,μ,ν,h⟩,e⟩ := (Dialogue.minimum n).1
    have a := Protocol.monotone (P := Dialogue.protocol) (Q := protocol 2)
      (fun k => exchange k) h
    exact ((minimum n 2).2 ⟨z,(protocol 2).of_available a,rfl⟩).trans_eq e
  obtain ⟨A,B,_,_,x,y,s,_,_,k,e⟩ := (bounded 2).small_table n
  rw [price,← e]
  rcases Transcript.two.mp k with h|h
  · exact reply_lower n x y h
  exact (reply_lower n y x h).trans_eq (Axis.cost_swap n y x s)

theorem upper : value n ≤ Dialogue.value n :=
  (lower_price n 2).trans_eq (two n)

theorem one_lower : Parallel.value n ≤ price n 1 := by
  obtain ⟨z,⟨U,V,_,_,μ,ν,h⟩,e⟩ := (minimum n 1).1
  obtain ⟨E,i,ρ,proj,Y,f,p,dec,k,r⟩ := h
  have a : z ∈ Parallel.available n μ ν :=
    ⟨E,i,ρ,proj,Y,f,p,dec,Public.single k le_rfl,r⟩
  exact (Parallel.lower n (Parallel.of_available n a)).trans_eq e

theorem reply_gain : price n 2 < price n 1 :=
  (two n).trans_lt ((Dialogue.beats_separate n).trans_le (one_lower n))

end Rati.Condensation.NoisyParity.Masks.Interactive

/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.TwoReaderBinaryCosts
import Rati.Condensation.ParityInteractiveMinimum

/-!
# One reply suffices for every budget when only one reader has a mask
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive
open Local TwoReader

variable {U V S : Type} [Fintype U] [Fintype V] {n : Noise}
  {μ : Law U} {ν : Law V} {z : ℝ × ℝ × ℝ} {d : ℕ}

/-- Replacing a rectangular record by the single pooled question
leaves both the first and the joint charge exactly unchanged. -/
theorem ask_costs {I J : Type} [Fintype I] [Fintype J] (n : Noise) (x : Axis I) (y : Axis J)
    {f : I × J → S} (h : Rectangular f) (a : Rectangular.Resolves f) :
    let old := tableCosts n x y f
    let new := tableCosts n x y (Rectangular.ask f)
    new.1 = old.1 ∧ new.2.1 ≤ old.2.1 ∧ new.2.2 = old.2.2 := by
  obtain ⟨l,e,r⟩ := h.costs (Axis.table n x y) a
  refine ⟨l,r,?_⟩
  dsimp only [tableCosts]
  linarith only [e,l]

private theorem two_columns (V : Type) [Fintype V] [Subsingleton V] :
    Fintype.card (Bool × V) ≤ 2 := by
  rw [Fintype.card_prod,Fintype.card_bool]
  have k := Fintype.card_le_one_iff_subsingleton.mpr (inferInstance : Subsingleton V)
  omega

/-- Any rectangular record can be implemented with at most three
messages when the right report has at most two values. -/
theorem three_exact [Subsingleton V] :
    rectangles.protocol.available n μ ν = (protocol 3).available n μ ν := by
  have card := two_columns V
  ext z
  constructor
  · rintro ⟨E,i,ρ,π,Y,a,p,g,⟨T,f,k,e⟩,b⟩
    exact ⟨E,i,ρ,π,Y,a,p,g,⟨T,f,(Rectangular.iff_three card).mp k,e⟩,b⟩
  rintro ⟨E,i,ρ,π,Y,a,p,g,⟨T,f,k,e⟩,b⟩
  exact ⟨E,i,ρ,π,Y,a,p,g,⟨T,f,Transcript.rectangular k,e⟩,b⟩

/-- Under the same hypothesis, one reply suffices for every budget
triple. No change of either law or of the noise is needed. -/
theorem rectangle_budgets [Subsingleton V] :
    (∃ w ∈ rectangles.protocol.available n μ ν, w ≤ z) ↔
      ∃ w ∈ Dialogue.available n μ ν, w ≤ z := by
  constructor
  · rintro ⟨_,⟨_,_,_,_,_,_,push,dec,⟨S,f,h,m⟩,rfl⟩,b⟩
    have card := two_columns V
    obtain ⟨l,r,j⟩ := ask_costs n (Axis.ofMask μ) (Axis.ofMask ν) h (Rectangular.small card f)
    have ex : Dialogue.Exchange id (Rectangular.ask f) := Rectangular.ask_reply f
    exact ⟨_,Dialogue.protocol.sent n μ ν _ ex,
      le_trans ⟨l.le,r,j.le⟩ ((Protocol.table_le push dec m).trans b)⟩
  rintro ⟨_,⟨E,i,ρ,π,Y,a,p,g,h,e⟩,b⟩
  obtain ⟨T,f,k,m⟩ := exchange h
  exact ⟨_,⟨E,i,ρ,π,Y,a,p,g,⟨T,f,k.rectangular,m⟩,e⟩,b⟩

theorem one_mask [Subsingleton V] (lo : 2 ≤ d) :
    (∃ w ∈ (protocol d).available n μ ν, w ≤ z) ↔
      ∃ w ∈ Dialogue.available n μ ν, w ≤ z := by
  constructor
  · rintro ⟨_,⟨E,i,ρ,π,Y,a,p,g,⟨T,f,k,e⟩,v⟩,b⟩
    exact rectangle_budgets.mp ⟨_,⟨E,i,ρ,π,Y,a,p,g,⟨T,f,Transcript.rectangular k,e⟩,v⟩,b⟩
  rintro ⟨_,⟨E,i,ρ,π,Y,a,p,g,h,e⟩,b⟩
  exact ⟨_,⟨E,i,ρ,π,Y,a,p,g,(exchange h).mono lo,e⟩,b⟩

end Rati.Condensation.NoisyParity.Masks.Interactive

/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.RepeatableParts

/-!
# Comparing sources by repeatable bits

Inclusion of the scalar probability sets is precisely inclusion
of all the classes of repeatable finite tags.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Marginal Marginal.Arithmetic
variable {E J D : Type} [Fintype E] [Fintype J] [Fintype D]
    {σ : Law E} {τ : Law J} {κ : Law D}

theorem finite_tag_split_iff [Nontrivial D] :
    FreeFraction (ExactCode σ (fun _ => id) (withTag σ id κ)) ↔
      ∀ d, κ.p d ∈ splitValues σ := by
  refine ⟨fun h d => ⟨⟨κ.pos d,letter_lt_one κ d⟩,fun r => ?_⟩,fun a => ?_⟩
  · obtain ⟨n,_,v⟩ := tag_isolated_iff.mp h.orders r
    exact ⟨n,row_event v d⟩
  obtain ⟨d⟩ := κ.nonempty
  have v (i) := (recurring_iff (a i).1).mp (a i).2
  exact finite_tag_arithmetic_iff.mpr ⟨(v d).1,fun i => ⟨(v i).2.1,(v i).2.2.1⟩⟩

theorem supply_le_iff :
    splitValues σ ⊆ splitValues τ ↔ ∀ (D : Type) [Fintype D] (κ : Law D),
      FreeFraction (ExactCode σ (fun _ => id) (withTag σ id κ)) →
      FreeFraction (ExactCode τ (fun _ => id) (withTag τ id κ)) := by
  constructor
  · intro a D _ κ h
    rcases subsingleton_or_nontrivial D with k|k
    · exact short_fraction short_of_subsingleton
    exact finite_tag_split_iff.mpr fun d => a (finite_tag_split_iff.mp h d)
  rintro b q ⟨u,t⟩
  exact ⟨u,(recurring_tag_iff u).mpr (b Bool (toss q u) ((recurring_tag_iff u).mp t))⟩

end Rati.Condensation.TwoReader.Experiment

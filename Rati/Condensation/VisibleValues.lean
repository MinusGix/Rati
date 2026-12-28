/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.RecurringValue
import Rati.Condensation.RealPlaces

/-!
# The open interval at the visible real embeddings

All repeatable event probabilities and all repeatable finite
tag laws use the same list of real embeddings.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Marginal Marginal.Arithmetic
variable {E D : Type} [Fintype E] [Fintype D] {σ : Law E} {q : ℝ} {κ : Law D}

theorem recurring_places_iff (h : q ∈ Ioo (0 : ℝ) 1) :
    Recurring σ q ↔ Mixed σ ∧ q ∈ sourceRing σ ∧
      ∃ a : q ∈ sourceField σ, ∀ ι ∈ places σ, ι ⟨q,a⟩ ∈ Ioo (0 : ℝ) 1 := by
  rw [recurring_iff h]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · rintro ⟨a,b,c⟩
    refine ⟨b.mem,a,fun ι e => ⟨((positive_iff_places a).mp b).2 ι e,?_⟩⟩
    have v : 0 < ι (1 - ⟨q,a⟩) := ((positive_iff_places (sub_mem (one_mem _) a)).mp c).2 ι e
    rwa [map_sub,map_one,sub_pos] at v
  rintro ⟨b,a,t⟩
  refine ⟨a,(positive_iff_places a).mpr ⟨b,fun ι e => (t ι e).1⟩,
    (positive_iff_places (sub_mem (one_mem _) a)).mpr ⟨sub_mem (one_mem _) b,fun ι e => ?_⟩⟩
  change 0 < ι (1 - ⟨q,a⟩)
  rw [map_sub,map_one,sub_pos]
  exact (t ι e).2

theorem finite_tag_places_iff [Nontrivial D] :
    FreeFraction (ExactCode σ (fun _ => id) (withTag σ id κ)) ↔ Mixed σ ∧
      ∀ d, κ.p d ∈ sourceRing σ ∧ ∃ a : κ.p d ∈ sourceField σ,
        ∀ ι ∈ places σ, 0 < ι ⟨κ.p d,a⟩ := by
  rw [finite_tag_arithmetic_iff]
  refine and_congr_right fun _ => forall_congr' fun d => ⟨?_,?_⟩
  · rintro ⟨a,b⟩
    exact ⟨b.mem,a,((positive_iff_places a).mp b).2⟩
  rintro ⟨b,a,t⟩
  exact ⟨a,(positive_iff_places a).mpr ⟨b,t⟩⟩

end Rati.Condensation.TwoReader.Experiment

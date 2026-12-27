/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.JointDraws

/-!
# Count the blocks in which a test exceeds the independence order
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal
open Real Set Function Rati.Learning

open Function
variable {E D F : Type} [Fintype E] [Fintype D] [Fintype F]
    {μ : Law E} {κ : Law D} {ν : Law F}
    {n m k r s : ℕ} {f : (Fin m → E) → D}
    {j : Fin m → Fin n} {A : Finset (Fin n)}
variable {ι : Fin k → Fin m → Fin n}

/-- Inputs are grouped into disjoint blocks. These are the
blocks in which more than r coordinates have been exposed. -/
def exposed (ι : Fin k → Fin m → Fin n) (r : ℕ) (A : Finset (Fin n)) :=
  Finset.univ.filter (fun i => r < (touched (ι i) A).card)

theorem exposed_card (u : Injective (uncurry ι)) :
    (exposed ι r A).card * (r + 1) ≤ A.card := by
  let S := exposed ι r A
  let B (i : S) := touched (ι i) A
  let f (w : Σ i : S, B i) : A :=
    ⟨ι w.1 w.2, (mem_touched _).mp w.2.property⟩
  have t : Injective f := by
    rintro ⟨i, a⟩ ⟨j, b⟩ e
    have d : (i.val, a.val) = (j.val, b.val) :=
      u (congrArg Subtype.val e)
    have c : i = j := Subtype.ext (Prod.mk.inj d).1
    subst j
    rw [show a = b from Subtype.ext (Prod.mk.inj d).2]
  calc
    _ = ∑ _ : S, (r + 1) := by simp [S]
    _ ≤ ∑ i : S, (B i).card :=
      Finset.sum_le_sum fun i _ => (Finset.mem_filter.mp i.property).2
    _ ≤ A.card := by
      simpa only [Fintype.card_sigma, Fintype.card_coe] using Fintype.card_le_of_injective f t

theorem disjoint_touched (u : Injective (uncurry ι))
    {i : Fin k} {T : Finset (Fin k)} (p : i ∉ T) :
    touched (ι i) (A ∪ zone ι T) ⊆ touched (ι i) A := by
  intro x h
  rw [mem_touched, Finset.mem_union, mem_zone] at h
  rcases h with h | ⟨j, b, y, z⟩
  · exact (mem_touched _).mpr h
  have e : (j, y) = (i, x) := u z
  exact (p ((Prod.mk.inj e).1 ▸ b)).elim

theorem block_injective (u : Injective (uncurry ι)) (i : Fin k) : Injective (ι i) := by
  intro x y e
  exact (Prod.mk.inj (show (i, x) = (i, y) from u e)).2

end Rati.Condensation.Law.Marginal

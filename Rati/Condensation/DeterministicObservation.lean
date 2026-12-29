/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.QueryObservation

/-!
# A deterministic file for every decision on a reference experiment

Keep the joint probabilities of the state of interest and the
simulated reference signal. This costs one constraint per cell,
independent of the number of public queries or later decisions.
The new file may be more informative than the reference.
-/

noncomputable section
namespace Rati.Condensation.Law
open Real Set Rati.Learning Function

variable {E F X I S D : Type} [Fintype E] [Fintype F] [Fintype X]
    [Fintype I] [Fintype S] [Fintype D] {μ : Law X} {ν : Law F}
    {θ : Law E} {τ : Law I} {x : F → X} {z : X × I → E}

def announcementCost (j n d : ℕ) := log (j + n * d + 1 : ℝ)

theorem Push.deterministic_observation {J : Type} [Fintype J] {Y : J → Type}
    (p : ν.Push μ x) (a : (μ.prod τ).Push θ z) (s : F → S) (y : (i : J) → X → Y i)
    {K : Channel E D ℝ} (r : (p.queried a s).BlackwellDominates K) :
    ∃ f : X → S ⊕ X,
      μ.H f ≤ ν.H s + announcementCost (Fintype.card J) (Fintype.card E) (Fintype.card D) ∧
      (∀ i, μ.given (y i) f ≤ ν.given (y i ∘ x) s) ∧
      (μ.push_id.queried a f).BlackwellDominates K := by
  obtain ⟨d,rfl⟩ := r
  let cost (j : J ⊕ E × D) := j.elim (fun i => ν.charge (y i ∘ x) s) (cellScore τ z x s d)
  obtain ⟨L,_,ρ,e,c,h,u,v⟩ := p.sparse_rows s cost
  obtain ⟨f,b,ok⟩ := h.announce_exceptions (s ∘ e) c
  rw [Fintype.card_sum,Fintype.card_prod,Nat.cast_add,Nat.cast_mul] at b
  refine ⟨f,b.trans (add_le_add u le_rfl),fun i => ?_,(h.announcement a _ _ ok).trans ⟨d,?_⟩⟩
  · rw [← h.given]
    refine (given_announcement ρ _ _ _ _ ok).trans
      ((ν.given_le_charge ρ e (y i ∘ x) s).trans_eq ?_)
    exact (v (.inl i)).trans (ν.expect_charge _ _)
  ext t j
  apply mul_left_cancel₀ (θ.pos t).ne'
  rw [h.queried_cell,p.queried_cell]
  exact v (.inr (t,j))

end Rati.Condensation.Law

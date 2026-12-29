/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RatiSLT.DiffuseOdds

/-!
# A strict value gap for every fixed alphabet

Even one introductory outcome with unequal follow-up amplitudes
prevents any bounded number of forecast labels from retaining all
values. This is compatible with a constant answer sufficing for
every reliable choice.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning MeasureTheory Set Filter BinaryEvidence
open Channel JointOverlap
open scoped Topology

open Forecast

variable {Θ : Type} [Fintype Θ] {k : ℕ} {r : ℕ → ℝ}
  {π : ProbDist Θ ℝ} (F : Θ → ProbePlan) {d : Row k → Θ → ℝ}
  (b : (fixed r).Bounded) (g : ∀ s, ¬ (fixed r).Growing coord s)
  (v : ∃ᶠ m in atTop, r m ≠ 0)

include b g v

/-- On an informative prefix, even a countable list misses the
limiting posterior almost surely. -/
theorem outside {A : Type} [Countable A] (d : Row k → Θ → ℝ) (p : ∀ i, 0 < π i)
    (z : Θ) (C : A → ProbDist Θ ℝ) :
    let H := followupFamily F (fixed r) d
    ∀ᵐ s ∂(H z).actionLaw 1, ∀ i j, d (history coord k s) i ≠ d (history coord k s) j →
      ∀ a, limitPosterior π H (fun _ => 1) z (p z) s ≠ C a := by
  intro H
  refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
  filter_upwards [ae_all_iff.mpr fun a => diffuse_odds F d b g v p z i j (logOdds i j (C a))]
    with s hs e a h
  exact hs a e (congrArg (logOdds i j) h)

theorem finite_forces_equal {M : Type} [Countable M] (p : ∀ i, 0 < π i)
    {C : M → ProbDist Θ ℝ} (h : ∀ z (hz : 0 < π z),
      ∀ᵐ s ∂(followupFamily F (fixed r) d z).actionLaw 1, ∃ m,
        limitPosterior π (followupFamily F (fixed r) d) (fun _ => 1) z hz s = C m) :
    ∀ a i j, d a i = d a j := by
  let z := π.exists_pos.choose
  apply (ae_prefix_iff (followupFamily F (fixed r) d z) 1
    (fun a => ∀ i j, d a i = d a j)).mp
  filter_upwards [h z (p z), outside F b g v d p z C] with s hs e i j
  obtain ⟨m, u⟩ := hs
  exact by_contra fun a => e i j a m u

theorem residual_gap [Nonempty Θ] {M : Type} [Fintype M] [Nonempty M]
    (a : ∃ y i j, d y i ≠ d y j) :
    let K := followupRecords F (fixed r) d
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in atTop, ∀ G : Channel (Row n) M ℝ,
      ε ≤ (G.comp (K n)).deficiency (K n) := by
  have p (i : Θ) : 0 < ProbDist.uniform (R := ℝ) i := by rw [ProbDist.uniform_apply]; positivity
  apply value_gap _ _ ProbDist.uniform
  rintro ⟨C, h⟩
  obtain ⟨y, i, j, e⟩ := a
  exact e (finite_forces_equal F b g v p (C := C) h y i j)

theorem residual_growth [Nonempty Θ] {D : ℕ → Type} [∀ n, Fintype (D n)] [∀ n, Nonempty (D n)]
    (a : ∃ y i j, d y i ≠ d y j) :
    (∃ G : ∀ n, Channel (Row n) (D n) ℝ,
      RetainsValues (followupRecords F (fixed r) d) G) ↔
        Tendsto (fun n => Fintype.card (D n)) atTop atTop := by
  have p (i : Θ) : 0 < ProbDist.uniform (R := ℝ) i := by rw [ProbDist.uniform_apply]; positivity
  apply value_growth _ _ ProbDist.uniform
  rintro m ⟨C, h⟩
  obtain ⟨y, i, j, e⟩ := a
  exact e (finite_forces_equal F b g v p (C := C) h y i j)

end Rati.SLT.DiscountProbe.ProbePlan

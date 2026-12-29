/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.DesignTable
import Rati.Condensation.QueryProjection
import Rati.Condensation.HistogramArchive

/-!
# The same readout for every source, including missing letters

The archive serves two experiments. A shuffle reproduces the iid
sample law exactly. A fixed reader uses the public file and the
marked position to simulate the target on the actual state there.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Histogram
open Real Set Rati.Learning Law ProbDist Function

open Experiment

variable {E F X D : Type} [Fintype E] [Fintype D] [Fintype F]
    {n : ℕ} [NeZero n] {μ : Law E} {x : Bool → E → X}
    {K : Channel E D ℝ} {t : ℝ}
    {f : Sample E n → Sample E n} {R : Channel (Sample E n × Fin n) D ℝ}

open Filter Topology
variable [Nonempty D] {b : ProbDist E ℝ → Option Bool → ℝ}

open Classical in
theorem DesignTable.reuse [Nonempty E] (h : DesignTable x K t f R b) :
    ((Channel.ofDet f).comp (experiment E n)).BlackwellDominates (experiment E n) := by
  classical
  apply (reuse_iff _).mpr
  apply (retains_det _).mpr
  intro w v eq
  rw [← h.counts_eq w,← h.counts_eq v,eq]

theorem DesignTable.test_image (h : DesignTable x K t f R b) (ν : Law F) (p : F → E)
    (l : E → D → ℝ) (b : K.SafeTest t l) :
    (ν.iid n).p.expect (queryLoss (position n) (uncurry id) f R l ∘ word n p) ≤ 0 := by
  obtain ⟨σ,s⟩ := approximate ν p
  exact le_of_tendsto (expect_limit s n _) (Eventually.of_forall
    fun j => h.tests _ (flat (σ j) n) l b)

theorem DesignTable.test_restrict (h : DesignTable x K t f R b) (ν : Law F) (p : F ↪ E)
    (l : F → D → ℝ) (b : (onStates K p).SafeTest t l) :
    (ν.iid n).p.expect (queryLoss (position n) (uncurry id) (f ∘ word n p) R l) ≤ 0 := by
  classical
  let g := extend p l (fun _ _ => 0)
  have eq (a) : g (p a) = l a := p.injective.extend_apply _ _ a
  have c : K.SafeTest t g := by
    intro e P k
    by_cases r : ∃ a, p a = e
    · obtain ⟨a,rfl⟩ := r
      rw [eq]
      exact b a P k
    simp [g,r,expect_const]
  have d := h.test_image ν p g c
  refine le_trans (le_of_eq ?_) d
  apply expect_congr
  intro w
  apply expect_congr
  intro i
  exact congrArg (R (f (word n p w),i)).expect (eq (w i)).symm

/-- The quantifier on the decoder is outside the choice of source
and of any hidden refinement of its letters. -/
theorem DesignTable.read (h : DesignTable x K t f R b) (ν : Law F) (p : F → E) (a : F) :
    tvDist (K (p a)) (R.comp ((ν.iid n).push_id.withIndex (f ∘ word n p)) a) ≤ t := by
  classical
  refine (query_iff (ν.iid n).push_id.atPosition (f ∘ word n p) R (onStates K p) t).mp ?_ a
  intro l b
  obtain ⟨κ,m⟩ := ν.to_range p
  let e : range p ↪ E := ⟨Subtype.val,Subtype.val_injective⟩
  have q : (onStates (onStates K e) (rangeFactorization p)).SafeTest t l := b
  exact (m.project_query (f ∘ word n e) R l).trans_le
    (h.test_restrict κ e _ (m.safe_projection q))

end Rati.Condensation.TwoReader.Histogram

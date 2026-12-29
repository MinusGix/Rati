/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.DeterministicPublication
import Rati.Condensation.CoalitionWords

/-!
# One deterministic table is sufficient for all later decisions

Even if the separate tasks were solved using randomization,
the simultaneous guarantee needs no random seed at storage time.
This gives the forward loss bound at each positive length.
There is no reverse comparison of the public observation here.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Filter Topology
variable {E X D : Type} [Fintype E] [Fintype D] [Nonempty D]
    {μ : Law E} {x : Bool → E → X} {K : Channel E D ℝ} {v t : ℝ}

theorem publicationCost_small (N d : ℕ) {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, publicationCost N d n < n * ε := by
  filter_upwards [overhead_small (supportSize N d) (Nat.succ_pos (N*d+1)) (half_pos e),
    tendsto_natCast_atTop_atTop.eventually
      (eventually_gt_atTop (announcementCost 2 N d / (ε/2)))] with n l u
  unfold publicationCost
  linarith only [l,(div_lt_iff₀ (half_pos e)).mp u]

def Serves (μ : Law E) (x : Bool → E → X) (K : Channel E D ℝ) (v t : ℝ)
    (n : ℕ) [NeZero n] : Prop :=
  ∃ f : PublicTable E (Alphabet E D) n,
    objective (μ.iid n) (words n x) f ≤ n * v +
      publicationCost (Fintype.card E) (Fintype.card D) n ∧
    Protects ((μ.iid n).push_id.withIndex f) K t

theorem Separately.deterministic (h : Separately μ x K v t) (n : ℕ) [NeZero n] :
    Serves μ x K v t n := by
  have r := separately_iff.mp h
  obtain ⟨L,l,s,_⟩ := r.via
  obtain ⟨f,c,d⟩ := l.table n
  exact ⟨f,c,protects_of_simulates r.nonneg.2 (by
    simpa using (Channel.simulates_zero.mpr d).trans s)⟩

theorem deterministic_iff :
    Separately μ x K v t ↔ ∀ n : ℕ, ∀ [NeZero n], Serves μ x K v t n := by
  refine ⟨fun h n _ => h.deterministic n,fun h => separate_blocks_iff.mpr ?_⟩
  intro ε e prior u b
  obtain ⟨k,pos,s⟩ := ((eventually_gt_atTop 0).and
    (publicationCost_small (Fintype.card E) (Fintype.card D) e)).exists
  have : NeZero k := ⟨pos.ne'⟩
  obtain ⟨f,c,p⟩ := h k
  refine ⟨k,_,_,_,_,⟨_,inferInstance,_,_,f,(μ.iid k).push_id,?_,rfl⟩,
    (p prior u b).trans (le_add_of_nonneg_right e.le)⟩
  rw [mul_add]
  exact c.trans (add_le_add le_rfl s.le)

/-- A common certificate for the lower and upper bounds. The lower
bound allows any randomized code and any lossless private files. -/
theorem deterministic_price (μ : Law E) (x : Bool → E → X) (K : Channel E D ℝ) (a : 0 ≤ t) :
    ∃ w, SupportsPrice μ x K t (minimumPrice μ x K t) w ∧
      ∀ n : ℕ, ∀ [NeZero n], Serves μ x K (minimumPrice μ x K t) t n := by
  obtain ⟨w,p⟩ := word_weights μ x K a
  exact ⟨w,p,deterministic_iff.mp (separately_iff.mpr (least_price μ x K a).1)⟩

end Rati.Condensation.TwoReader.Experiment

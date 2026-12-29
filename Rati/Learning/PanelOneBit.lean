/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.PanelFrequencies
import Rati.Learning.PanelLimits

/-!
# One bit from each person preserves consistency

For a compact regular family and a continuous target, the same
public schedule works for every task that is identifiable along
the available record lengths. At every fixed precision it gives
a uniform exponential bound in the number of repetitions.
-/

noncomputable section
namespace Rati.Learning.Panel.OneBit
open Filter Set Classification
open scoped Topology

variable {Θ D : Type*} {E : ℕ → Type*} [∀ n, Fintype (E n)] [∀ n, DecidableEq (E n)]

abbrev Decoder (D : Type*) (N : ℕ → ℕ) := ∀ i, (Fin (N i) → Bool) → D

variable (P : Design Θ E) {n N : ℕ → ℕ}

def read (n : ℕ → ℕ) (d : Decoder D N) : Estimator E D n N :=
  fun i w => d i (messages P w)

variable {P} [TopologicalSpace Θ] [CompactSpace Θ] [Nonempty Θ] {F : Θ → D}

section
variable [PseudoMetricSpace D]

/-- Estimate a table by separate counts and fit a member of the model. -/
def fit (hc : Regular P) (F : Θ → D) {k L B : ℕ} (u : cost E k L ≤ B)
    (bits : Fin B → Bool) : D :=
  F (hc.exists_fit_table k (frequencies u bits)).choose

theorem exponential (h : IdentifiedAlong P F n) (hc : Regular P) (hf : Continuous F)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ k, (∀ᶠ i in atTop, k ≤ n i) ∧ ∃ r ∈ Ioc (0 : ℝ) 1,
      ∀ l ≥ k, ∀ L B : ℕ, 0 < L → ∀ u : cost E k L ≤ B, ∀ x,
        ((P.law l x).iid B).chance
          (fun w => ε ≤ dist (fit hc F u (messages P w)) (F x)) ≤ errorBound (E k) L r := by
  obtain ⟨k, a, r, hr, g⟩ := h.gap hc hf hε
  refine ⟨k, a, r, hr, fun l hl L B hL u x => ?_⟩
  let _ : NeZero L := ⟨hL.ne'⟩
  apply le_trans _ (tail P x hl u hr)
  apply ProbDist.chance_mono
  intro w hw
  by_contra! e
  exact hw.not_gt (hc.fit_close g e)

/-- One decoder sequence for all precisions. Only the yes-or-no
messages are available to it, in public person order. -/
theorem uniform (h : IdentifiedAlong P F n) (hc : Regular P) (hf : Continuous F)
    (hN : Tendsto N atTop atTop) :
    ∃ d : Decoder D N, Uniform P F (read P n d) := by
  let _ : Nonempty D := ⟨F (Classical.arbitrary Θ)⟩
  apply uniform_select (J := fun i => (Fin (N i) → Bool) → D)
    (fun _ d w => d (messages P w))
  intro ε hε
  obtain ⟨k, a, r, hr, e⟩ := exponential h hc hf hε
  obtain ⟨L, hL, b⟩ := ((eventually_gt_atTop 0).and
    ((errorBound_tendsto (E k) hr.1).eventually (gt_mem_nhds hε))).exists
  filter_upwards [a, hN.eventually (eventually_ge_atTop (cost E k L))] with i hi hu
  exact ⟨fit hc F hu, fun x => (e _ hi L _ hL hu x).trans b.le⟩

end

/-- Any pointwise consistent full-data estimator can be replaced by
a uniformly consistent rule using predetermined single-bit tests. -/
theorem full_iff [MetricSpace D] (hc : Regular P) (hf : Continuous F)
    (hN : Tendsto N atTop atTop) :
    (∃ R : Estimator E D n N, Consistent P F R) ↔
      ∃ d : Decoder D N, Uniform P F (read P n d) := by
  refine ⟨fun ⟨R, h⟩ => uniform h.along hc hf hN, ?_⟩
  exact fun ⟨d, h⟩ => ⟨_, h.consistent⟩

end Rati.Learning.Panel.OneBit

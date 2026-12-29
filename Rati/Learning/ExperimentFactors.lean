/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.Experiments

/-!
# Continuous readouts of an estimate

On a compact parameter space, an estimate of one continuous
quantity gives an estimate of every continuous quantity it
determines. Fitting a nearest parameter gives a single decoder
at all error tolerances. Even an uncountable list of continuous
coordinates only needs a countable sublist for separation on
a second-countable space.
-/

noncomputable section
namespace Rati.Learning.Experiments
open Filter Set
open scoped Topology

variable {Θ D E : Type*} [TopologicalSpace Θ]
    {A : ℕ → Type*} [∀ i, Fintype (A i)] {P : Sequence Θ A}

/-- The sublist can depend on the model. The empty product can be
represented by the constant zero sequence. -/
theorem countable_coordinates [SecondCountableTopology Θ] {I : Type*}
    {v : Θ → I → ℝ} (hv : Continuous v) :
    ∃ g : Θ → ℕ → ℝ, Continuous g ∧ ∀ x y, g x = g y ↔ v x = v y := by
  classical
  cases isEmpty_or_nonempty I with
  | inl h =>
    exact ⟨fun _ _ => 0, continuous_const, fun _ _ =>
      ⟨fun _ => funext fun j => isEmptyElim j, fun _ => rfl⟩⟩
  | inr h =>
    let U (j : I) := {p : Θ × Θ | v p.1 j ≠ v p.2 j}
    have hc (j) : Continuous (fun x => v x j) := (continuous_apply _).comp hv
    obtain ⟨s, hs, he⟩ := TopologicalSpace.isOpen_iUnion_countable U fun j =>
      isOpen_ne_fun ((hc j).comp continuous_fst) ((hc j).comp continuous_snd)
    obtain ⟨f, hf⟩ := Set.countable_iff_exists_subset_range.mp hs
    refine ⟨fun x n => v x (f n), continuous_pi fun _ => hc _, fun x y =>
      ⟨fun hxy => ?_, fun hxy => by simp only [hxy]⟩⟩
    funext j
    by_contra hn
    have hp : (x, y) ∈ ⋃ i, U i := mem_iUnion.mpr ⟨j, hn⟩
    rw [← he] at hp
    obtain ⟨i, hi, hu⟩ := mem_iUnion₂.mp hp
    obtain ⟨n, rfl⟩ := hf hi
    exact hu (congrFun hxy n)

variable [CompactSpace Θ] [Nonempty Θ] [MetricSpace D] [PseudoMetricSpace E]
    {F : Θ → D} {G : Θ → E} {T : Rule A D}

/-- A single deterministic readout works at all precisions for
every observation model, even if the estimate can lie outside
the image of the population. -/
theorem factor_readout (hf : Continuous F) (hg : Continuous G)
    (he : ∀ x y, F x = F y → G x = G y) :
    ∃ d : D → E, ∀ ε > 0, ∃ r > 0, ∀ q x, dist q (F x) < r → dist (d q) (G x) < ε := by
  have hex (q : D) : ∃ x, ∀ y, dist (F x) q ≤ dist (F y) q := by
    obtain ⟨x, _, hx⟩ := isCompact_univ.exists_isMinOn univ_nonempty
      (hf.dist (continuous_const (y := q))).continuousOn
    exact ⟨x, fun y => hx (mem_univ y)⟩
  choose fit hfit using hex
  refine ⟨fun q => G (fit q), fun ε hε => ?_⟩
  have hk : IsCompact {p : Θ × Θ | ε ≤ dist (G p.1) (G p.2)} :=
    (isClosed_le continuous_const ((hg.comp continuous_fst).dist
      (hg.comp continuous_snd))).isCompact
  have hc := (hf.comp continuous_fst).dist (hf.comp continuous_snd)
  obtain ⟨r, hr, hb⟩ := hk.exists_forall_le' hc.continuousOn (a := 0) (by
    intro p hp
    exact dist_pos.mpr fun h => hε.not_ge
      (le_trans hp (by simp only [he _ _ h, dist_self, le_refl])))
  refine ⟨r / 2, half_pos hr, fun q x hq => lt_of_not_ge fun hn => ?_⟩
  have hu := (hfit q x).trans_lt ((dist_comm _ _).trans_lt hq)
  have hd := (dist_triangle (F (fit q)) q (F x)).trans_lt
    ((add_lt_add hu hq).trans_eq (add_halves r))
  exact hd.not_ge (hb (fit q, x) hn)

theorem Consistent.factor (h : Consistent P F T) (hf : Continuous F) (hg : Continuous G)
    (he : ∀ x y, F x = F y → G x = G y) : ∃ R, Consistent P G R := by
  obtain ⟨d, hd⟩ := factor_readout hf hg he
  refine ⟨fun i w => d (T i w), fun x ε hε => ?_⟩
  obtain ⟨r, hr, ht⟩ := hd ε hε
  refine squeeze_zero (fun _ => ProbDist.chance_nonneg _ _) (fun i => ?_) (h x r hr)
  exact ProbDist.chance_mono _ fun w hw => le_of_not_gt fun hn => hw.not_gt (ht _ _ hn)

theorem Estimable.factor (h : Estimable P F) (hf : Continuous F) (hg : Continuous G)
    (he : ∀ x y, F x = F y → G x = G y) : Estimable P G := by
  obtain ⟨T, ht⟩ := h
  obtain ⟨d, hd⟩ := factor_readout hf hg he
  refine ⟨fun i w => d (T i w), fun ε hε δ hδ => ?_⟩
  obtain ⟨r, hr, hh⟩ := hd ε hε
  filter_upwards [ht r hr δ hδ] with i hi x
  exact (ProbDist.chance_mono _ (fun _ hw => le_of_not_gt fun hn => hw.not_gt
    (hh _ _ hn))).trans (hi x)

end Rati.Learning.Experiments

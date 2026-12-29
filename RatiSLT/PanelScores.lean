/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PopulationMean

/-! # Population means by averaging a score over demonstrators

Fit one table of scores per design, before seeing any data. Apply
the same table to each record separately and average the scores.
This restricted class achieves every learnable continuous mean.
-/

noncomputable section
namespace Rati.SLT.BinaryEvidence.HistoryModel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter
open LawFamily Classification
open scoped ENNReal Topology

variable {W : Type*} [MetricSpace W] [CompactSpace W] [MeasurableSpace W] [BorelSpace W]
    {M : HistoryModel W} {n N : ℕ → ℕ} {g : W → ℝ} {ε : ℝ}

/-- Sample average, with value zero on the empty panel. -/
def scoreMean {A : Type*} (t : A → ℝ) {m : ℕ} (w : Fin m → A) :=
  (m : ℝ)⁻¹ * ∑ j, t (w j)

/-- A finite table whose mean approximates the target even under
a fixed positive amount of error in all record frequencies. -/
theorem score_robust (hc : M.ContinuousRows) (hg : Continuous g)
    (hi : Panel.IdentifiedAlong M.panel (populationMean g) n) (hε : 0 < ε) :
    ∃ k, (∀ᶠ i in atTop, k ≤ n i) ∧ ∃ r ∈ Ioc (0 : ℝ) 1, ∃ t : Row k → ℝ,
      ∀ μ (q : ProbDist (Row k) ℝ), dist q.prob ((M.rows k).population μ).prob ≤ r →
        |q.expect t - populationMean g μ| < ε := by
  obtain ⟨k, hk, r, hr, hd⟩ :=
    hi.gap hc.regular (continuous_populationMean hg) hε
  have ht : (M.rows k).Resolved g (r / 2) ε := by
    intro μ ν he
    have hh := hd μ ν (show dist ((M.rows k).population μ).prob
      ((M.rows k).population ν).prob < 2 * r by linarith [hr.1])
    rw [Real.dist_eq] at hh
    linarith
  obtain ⟨t, ht⟩ := (robust_statistic_iff (hc k) hg hε).mpr ht
  have hr' : r / 2 ∈ Ioc (0 : ℝ) 1 := ⟨half_pos hr.1, by linarith [hr.2, hr.1]⟩
  exact ⟨k, hk, r / 2, hr', t, ht⟩

/-- At a fixed tolerance we can score a fixed prefix. -/
theorem score_exponential (hc : M.ContinuousRows) (hg : Continuous g)
    (hi : Panel.IdentifiedAlong M.panel (populationMean g) n) (hε : 0 < ε) :
    ∃ k, (∀ᶠ i in atTop, k ≤ n i) ∧
      ∃ r ∈ Ioc (0 : ℝ) 1, ∃ t : Row k → ℝ, ∀ l (h : k ≤ l), ∀ m : ℕ, 0 < m → ∀ μ,
      ((M.panel.law l μ).iid m).chance (fun w =>
        ε ≤ dist (scoreMean (t ∘ takeRow h) w) (populationMean g μ)) ≤ errorBound (Row k) m r := by
  obtain ⟨k, hk, r, hr', t, ht⟩ := score_robust hc hg hi hε
  refine ⟨k, hk, r, hr', t, fun l h m hm μ => ?_⟩
  let _ : NeZero m := ⟨hm.ne'⟩
  have hb := ((M.rows k).population μ).empirical_tail m hr'
  rw [← M.population_truncate h μ, ProbDist.iid_map_chance] at hb
  refine le_trans (ProbDist.chance_mono _ ?_) hb
  intro w hw
  by_contra! he
  rw [M.population_truncate] at he
  have hh := ht μ _ he.le
  rw [ProbDist.empirical_expect] at hh
  rw [Real.dist_eq] at hw
  exact hw.not_gt hh

/-- One predetermined score per record suffices along any adequate
schedule. The score may depend on the design index. -/
theorem score_uniform (hc : M.ContinuousRows) (hg : Continuous g)
    (hi : Panel.IdentifiedAlong M.panel (populationMean g) n)
    (hN : Tendsto N atTop atTop) :
    ∃ t : (i : ℕ) → Row (n i) → ℝ,
      Panel.Uniform (n := n) (N := N) M.panel (populationMean g) (fun i => scoreMean (t i)) := by
  apply Panel.uniform_select (J := fun i => Row (n i) → ℝ) (fun _ t => scoreMean t)
  intro ε hε
  obtain ⟨k, hk, r, hr, t, ht⟩ := score_exponential hc hg hi hε
  have hr' := (errorBound_tendsto (Row k) hr.1).comp hN
  filter_upwards [hk, hN.eventually (eventually_gt_atTop 0),
    hr'.eventually (gt_mem_nhds hε)] with i hi hi' hi''
  exact ⟨t ∘ takeRow hi, fun μ => (ht _ hi _ hi' μ).trans hi''.le⟩

/-- A single trajectory length can appear indefinitely only if it
is already deep enough to represent the target by an unbiased table. -/
theorem mean_along_iff (hc : M.ContinuousRows) (hg : Continuous g) :
    Panel.IdentifiedAlong M.panel (populationMean g) n ↔
      Panel.Identified M.panel (populationMean g) ∧
        ∀ k, (¬ ∃ t : Row k → ℝ, ∀ w, ((M.rows k).law w).expect t = g w) →
          ∀ᶠ i in atTop, k < n i := by
  constructor
  · intro h
    refine ⟨fun μ ν he => h μ ν fun k _ => he k, fun k hk => ?_⟩
    rw [unbiased_iff (hc k) hg] at hk
    push Not at hk
    obtain ⟨μ, ν, he, hn⟩ := hk
    by_contra hv
    refine hn (h μ ν fun l hl => M.panel.earlier ?_ he)
    exact le_of_not_gt fun hlt => hv (hl.mono fun _ h => hlt.trans_le h)
  rintro ⟨hi, ht⟩ μ ν he
  by_contra hn
  refine hn (hi μ ν fun k => ?_)
  induction k with
  | zero => exact he 0 (.of_forall fun _ => Nat.zero_le _)
  | succ k ih =>
    apply he
    apply ht k
    intro hh
    exact hn ((unbiased_iff (hc k) hg).mp hh μ ν ih)

/-- Any pointwise consistent estimator of a nonconstant mean can
be replaced by uniform estimation using just an average of scores. -/
theorem score_complete (hc : M.ContinuousRows) (hg : Continuous g)
    {x y : W} (hne : g x ≠ g y) :
    (∃ R : Panel.Estimator Row ℝ n N, Panel.Consistent M.panel (populationMean g) R) ↔
      ∃ t : (i : ℕ) → Row (n i) → ℝ, Panel.Uniform (n := n) (N := N)
        M.panel (populationMean g) (fun i => scoreMean (t i)) := by
  refine ⟨fun ⟨R, h⟩ => score_uniform hc hg h.along (h.panel_grows ?_),
    fun ⟨_, h⟩ => ⟨_, h.consistent⟩⟩
  let δ (w : W) : ProbabilityMeasure W := ⟨Measure.dirac w, inferInstance⟩
  have hh : populationMean g (δ x) ≠ populationMean g (δ y) := by
    change (∫ w, g w ∂Measure.dirac x) ≠ ∫ w, g w ∂Measure.dirac y
    simpa only [integral_dirac] using hne
  exact M.panel_persistent hh

end Rati.SLT.BinaryEvidence.HistoryModel

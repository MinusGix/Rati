/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.TwoReportScale

/-!
# Exact full-model criterion for a fixed two-action question

The first nonzero contrast chooses one of the first two moments.
The possible decisions are exactly the continuous functions of that
moment, subject to the corresponding budget. A constant decision
always works.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.TwoReports
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence LawFamily
open Experiments Real
open scoped ENNReal Topology

open BinaryLink

variable {N : ℕ → ℕ} {d : ℕ → ℝ} {Y : ℕ → Type*} [∀ i, Fintype (Y i)]
    {L : ∀ i, Fin (N i) → Channel Bool (Y i) ℝ} {Q : Question}
    {D : Type*} [MetricSpace D] {F : Population → D} {μ ν : Population} {k : ℕ}

theorem symmetric_copy (μ : Population) :
    ∃ ν, moment 1 ν = 0 ∧ moment 2 ν = moment 2 μ := by
  have h₀ : 0 ≤ moment 2 μ := integral_nonneg fun x => sq_nonneg x.val
  have h₁ : moment 2 μ ≤ 1 := by
    have e : ∀ x : Signal, ‖power 2 x‖ ≤ 1 := fun x => by
      rw [power, Real.norm_eq_abs, abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (signal_bound x)
    apply (le_abs_self _).trans
    simpa [moment, populationMean] using
      norm_integral_le_of_norm_le_const (μ := (μ : Measure Signal)) (.of_forall e)
  let ν := populationMix (point zeroSignal) extremes (sub_nonneg.mpr h₁) h₀ (sub_add_cancel _ _)
  have eq (j : ℕ) : moment j ν =
      (1 - moment 2 μ) * moment j (point zeroSignal) + moment 2 μ * moment j extremes :=
    populationMean_mix _ _ (sub_nonneg.mpr h₁) h₀ (sub_add_cancel _ _)
      (power_integrable _ _) (power_integrable _ _)
  exact ⟨ν, by simp [eq, point_moment, zeroSignal, extremes_mean],
    by simp [eq, point_moment, zeroSignal, extremes_second]⟩

def Depends (F : Population → D) (k : ℕ) :=
  ∀ μ ν, moment k μ = moment k ν → F μ = F ν

omit [MetricSpace D] in
theorem Depends.witness (h : Depends F k) (hk : k ≤ 2) (hn : F μ ≠ F ν) :
    ∃ x y, MatchBelow k x y ∧ F x ≠ F y := by
  by_cases hk' : k = 2
  · subst k
    obtain ⟨x, hx, hx'⟩ := symmetric_copy μ
    obtain ⟨y, hy, hy'⟩ := symmetric_copy ν
    refine ⟨x, y, fun j hj => ?_, fun e => hn ((h x μ hx').symm.trans (e.trans (h y ν hy')))⟩
    interval_cases j
    · rw [moment_zero, moment_zero]
    exact hx.trans hy.symm
  refine ⟨μ, ν, fun j hj => ?_, hn⟩
  rw [show j = 0 by omega, moment_zero, moment_zero]

/-- The budget is relevant only for a nonconstant decision. -/
def Possible (N : ℕ → ℕ) (d : ℕ → ℝ) {Y : ℕ → Type*} [∀ i, Fintype (Y i)]
    (L : ∀ i, Fin (N i) → Channel Bool (Y i) ℝ) (F : Population → D) (k : ℕ) :=
  (∀ μ ν, F μ = F ν) ∨ Depends F k ∧ LinkEnough (design N d) L k

theorem Tracks.possible (h : Tracks Q k) (hs : Vanishing (design N d)) (hk : 0 < k)
    (hk' : k ≤ 2) (hf : Continuous F) {R} (hc : Consistent (survey L d Q) F R) :
    Possible N d L F k := by
  by_cases e : ∀ μ ν, F μ = F ν
  · exact .inl e
  push Not at e
  obtain ⟨μ, ν, hn⟩ := e
  have hd : Depends F k := fun _ _ => h.determines hs hk hf hc
  obtain ⟨x, y, ha, hne⟩ := hd.witness hk' hn
  have hh : AdaptiveLists (design N d) L F :=
    adaptive_lists (Q := Q) fun e => ⟨R, fun j => hc (e j)⟩
  exact .inr ⟨hd, hh.linkEnough hs (length _ _) hf ha hne⟩

theorem Possible.estimable (hp : Possible N d L F k) (h : Tracks Q k)
    (hs : Vanishing (design N d)) (hk : 0 < k) (hf : Continuous F) :
    Estimable (survey L d Q) F := by
  rcases hp with he | ⟨hu, he⟩
  · refine ⟨fun _ _ => F neutral, fun ε hε δ hδ => .of_forall fun i μ => ?_⟩
    simp [error, he neutral μ, ProbDist.chance, hε.not_ge, ProbDist.expect_const, hδ.le]
  have : Nonempty Population := ⟨neutral⟩
  exact Estimable.of_tests (g := fun _ : Unit => moment k)
    (fun _ => continuous_moment k) (fun _ => h.estimable hs hk he) hf
    fun μ ν e => hu μ ν (e ())

theorem Tracks.consistent_iff (h : Tracks Q k) (hs : Vanishing (design N d))
    (hk : 0 < k) (hk' : k ≤ 2) (hf : Continuous F) :
    (∃ R, Consistent (survey L d Q) F R) ↔ Possible N d L F k := by
  refine ⟨fun ⟨_, hc⟩ => h.possible hs hk hk' hf hc, fun hp => ?_⟩
  obtain ⟨R, hu⟩ := hp.estimable h hs hk hf
  exact ⟨R, hu.consistent⟩

theorem Tracks.estimable_iff (h : Tracks Q k) (hs : Vanishing (design N d))
    (hk : 0 < k) (hk' : k ≤ 2) (hf : Continuous F) :
    Estimable (survey L d Q) F ↔ Possible N d L F k :=
  ⟨fun ⟨_, hu⟩ => h.possible hs hk hk' hf hu.consistent,
    fun hp => hp.estimable h hs hk hf⟩

theorem flat (ha : linear Q = 0) (hb : quadratic Q = 0) {R}
    (h : Consistent (survey L d Q) F R) : ∀ μ ν, F μ = F ν :=
  fun _ _ => collision h.pairwise (fun i => by rw [probability, probability, ha, hb]; ring)

theorem loses_second (ha : linear Q ≠ 0) (hs : Vanishing (design N d)) :
    ¬ ∃ R, Consistent (survey L d Q) (moment 2) R := by
  rintro ⟨R, hc⟩
  have h := (tracks_mean ha).determines hs (by decide) (continuous_moment 2) hc
    (μ := extremes) (ν := point zeroSignal) (by simp [extremes_mean, point_moment, zeroSignal])
  norm_num [point_moment, zeroSignal, extremes_second] at h

end Rati.SLT.DiscountProbe.FreshPanel.TwoReports

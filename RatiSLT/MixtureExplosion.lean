/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.RiskContinuity

/-! # One reweighting witnesses unbounded regret for many rules

If a list of priors converges weakly to a limit, its weights
can be changed by an arbitrarily small fraction to retain
divergent risk along one subsequence. Both the new prior and
the subsequence work for a countable list of decision rules.
-/

noncomputable section
namespace Rati.SLT.LawFamily
open Rati.Learning Rati.Math MeasureTheory Set Filter Experiments
open scoped ENNReal Topology

namespace PricedChoice

variable {W : Type*} [MeasurableSpace W] [TopologicalSpace W] [OpensMeasurableSpace W]
    [CompactSpace W] (D : PricedChoice W)
    {Y : ℕ → Type*} [∀ n, Fintype (Y n)] {P : ∀ n, LawFamily W (Y n)}
    {π : Measure W} [IsProbabilityMeasure π] {C : ℕ → ℝ}
    {d : ∀ n, Y n → ProbDist Bool ℝ} {s : ℝ}
variable {ρ : ℕ → ProbabilityMeasure W} {σ : ProbabilityMeasure W} {t : unitInterval}

theorem mixture_explosion (hP : ∀ n y, Continuous fun w => (P n).law w y)
    (hρ : Tendsto ρ atTop (𝓝 σ)) (ht : 0 < t.val) (C : ℕ → ℝ)
    (q : ℕ → ∀ n, Y n → ProbDist Bool ℝ) :
    ∃ f u : ℕ → ℕ, StrictMono u ∧ ∀ k,
      Tendsto (fun n => D.ruleRisk (P n) (σ : Measure W) (q k n) (C n)) atTop atTop →
      Tendsto (fun j => D.ruleRisk (P (u j)) (reweighted ρ f t : Measure W)
        (q k (u j)) (C (u j))) atTop atTop := by
  let R (k : ℕ) (μ : ProbabilityMeasure W) (n) :=
    D.ruleRisk (P n) (μ : Measure W) (q k n) (C n)
  let w j := t.val * challengeWeight 0 j
  have hw (j) : 0 < w j := mul_pos ht (challengeWeight_pos zero_lt_one _)
  have h (j : ℕ) : ∃ i n, j ≤ n ∧ ∀ k ≤ j,
      Tendsto (R k σ) atTop atTop → (j : ℝ) ≤ w j * R k (ρ i) n := by
    have hu : ∀ᶠ n in atTop, ∀ k ∈ Iic j,
        Tendsto (R k σ) atTop atTop → (j : ℝ) / w j < R k σ n := by
      apply (eventually_all_finite (finite_Iic j)).mpr
      intro k _
      by_cases hd : Tendsto (R k σ) atTop atTop
      · exact (hd.eventually (eventually_gt_atTop _)).mono fun _ hn _ => hn
      exact .of_forall fun _ h => False.elim (hd h)
    obtain ⟨n, hn, hm⟩ := ((eventually_ge_atTop j).and hu).exists
    have hv : ∀ᶠ i in atTop, ∀ k ∈ Iic j,
        Tendsto (R k σ) atTop atTop → (j : ℝ) ≤ w j * R k (ρ i) n := by
      apply (eventually_all_finite (finite_Iic j)).mpr
      intro k hk
      by_cases hd : Tendsto (R k σ) atTop atTop
      · have hg : Tendsto (fun i => R k (ρ i) n) atTop (𝓝 (R k σ n)) :=
          ((D.continuous_ruleRisk (P n) (q k n) (C n) (hP n)).tendsto _).comp hρ
        exact (hg.eventually (lt_mem_nhds (hm k hk hd))).mono fun _ hi _ =>
          ((div_lt_iff₀' (hw j)).mp hi).le
      exact .of_forall fun _ h => False.elim (hd h)
    obtain ⟨i, hi⟩ := hv.exists
    exact ⟨i, n, hn, hi⟩
  choose f u hu hh using h
  obtain ⟨φ, hφ, hsub⟩ := strictMono_subseq_of_id_le hu
  refine ⟨f, u ∘ φ, hsub, fun k hk => ?_⟩
  have hd : Tendsto (R k (reweighted ρ f t) ∘ u) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (tendsto_natCast_atTop_atTop (R := ℝ))
    filter_upwards [eventually_ge_atTop k] with j hj
    exact (hh j k hj hk).trans
      (D.reweighted_risk_lower (P (u j)) (q k (u j)) (C (u j)) ρ f t j)
  exact hd.comp hφ.tendsto_atTop

end PricedChoice

end Rati.SLT.LawFamily

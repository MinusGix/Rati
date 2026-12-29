/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.RiskBudget
import RatiSLT.CountableChallenges

/-! # The cost of a fixed rule under all priors

If its priced use at single states is unbounded, one fixed
prior makes regret unbounded along a subsequence. The mass of
the favorable endpoint can be prescribed in advance.
-/

noncomputable section
namespace Rati.SLT.LawFamily
open Rati.Learning Rati.Math MeasureTheory Set Filter Experiments
open scoped ENNReal Topology

namespace PricedChoice

variable {W : Type*} [MeasurableSpace W] [TopologicalSpace W] [OpensMeasurableSpace W]
    [CompactSpace W] [MeasurableSingletonClass W] (D : PricedChoice W)
    {Y : ℕ → Type*} [∀ n, Fintype (Y n)] {P : ∀ n, LawFamily W (Y n)}
    {π : Measure W} [IsProbabilityMeasure π] {C : ℕ → ℝ}
    {d : ∀ n, Y n → ProbDist Bool ℝ} {s : ℝ}

def expense {A : Type*} [Fintype A] (Q : LawFamily W A) (q : A → ProbDist Bool ℝ)
    (c : ℝ) (w : W) := c * (D.costly w * Q.uptake q w)

def BoundedExpense (P : ∀ n, LawFamily W (Y n))
    (d : ∀ n, Y n → ProbDist Bool ℝ) (C : ℕ → ℝ) : Prop :=
  ∃ M > (0 : ℝ), ∀ᶠ n in atTop, ∀ w, D.expense (P n) (d n) (C n) w ≤ M

section
variable {A : Type*} [Fintype A] (Q : LawFamily W A) (q : A → ProbDist Bool ℝ) {c : ℝ}

omit [CompactSpace W] [MeasurableSingletonClass W] [OpensMeasurableSpace W] in
theorem expense_nonneg (hc : 0 ≤ c) (w : W) : 0 ≤ D.expense Q q c w :=
  mul_nonneg hc (mul_nonneg (D.costly_nonneg w) (Q.uptake_mem q w).1)

omit [CompactSpace W] [MeasurableSingletonClass W] in
theorem expense_integral (π : Measure W) (c : ℝ) :
    (∫ w, D.expense Q q c w ∂π) = c * D.weightedUse Q π q := by
  unfold expense
  rw [integral_const_mul, Q.uptake_integral π q D.costly_continuous.measurable
    D.costly_nonneg]
  rfl

omit [MeasurableSingletonClass W] in
theorem expense_integrable (π : Measure W) [IsProbabilityMeasure π] (c : ℝ) :
    Integrable (D.expense Q q c) π :=
  (Q.uptake_integrable π q _ (.of_continuous D.costly_continuous)).const_mul _

theorem expense_atom (hc : 0 ≤ c) (w : W) :
    π.real {w} * D.expense Q q c w ≤ c * D.weightedUse Q π q := by
  have hh := integral_mono_measure (Measure.restrict_le_self (μ := π) (s := {w}))
    (.of_forall (D.expense_nonneg Q q hc)) (D.expense_integrable Q q π c)
  rwa [integral_singleton, smul_eq_mul, D.expense_integral] at hh

end

/-- A single sequence of expensive states can obstruct a whole family of rules. -/
theorem expense_obstruction_for (hc : Tendsto C atTop atTop)
    (H : ∀ n, (Y n → ProbDist Bool ℝ) → Prop)
    (h : ∀ M > (0 : ℝ), ∀ j : ℕ, ∃ n ≥ j, ∃ w ≠ D.endpoint,
      ∀ q, H n q → M < D.expense (P n) q (C n) w) (hs : s ∈ Ioo (0 : ℝ) 1) :
    ∃ ρ : ProbabilityMeasure W, (ρ : Measure W).real {D.endpoint} = s ∧
      ∃ u : ℕ → ℕ, StrictMono u ∧
        ∀ d : ∀ n, Y n → ProbDist Bool ℝ, (∀ᶠ n in atTop, H n (d n)) →
          Tendsto (fun j => D.ruleRisk (P (u j)) (ρ : Measure W) (d (u j)) (C (u j)))
            atTop atTop := by
  have hq := challengeWeight_pos hs.2
  let M := fun j : ℕ => ((j : ℝ) + 1) / challengeWeight s j
  have hm (j) : 0 < M j := div_pos (by positivity) (hq j)
  choose u hu w hn hw using fun j => h _ (hm j) j
  have ht : Tendsto u atTop atTop := tendsto_atTop_mono hu tendsto_id
  obtain ⟨ρ, he, hp⟩ := countable_challenges hs hn
  let μ : Measure W := ρ
  have hi : IsProbabilityMeasure μ := by unfold μ; infer_instance
  have hb := D.blindTail_limit μ (hc.atTop_div_const zero_lt_two)
  obtain ⟨v, hv, huv⟩ := strictMono_subseq_of_id_le hu
  refine ⟨ρ, he, u ∘ v, huv, fun d hd => ?_⟩
  suffices hh : Tendsto (fun j => D.ruleRisk (P (u j)) μ (d (u j)) (C (u j))) atTop atTop from
    hh.comp hv.tendsto_atTop
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [ht.eventually hd, (hc.comp ht).eventually (eventually_ge_atTop 0),
    (hb.comp ht).eventually (gt_mem_nhds zero_lt_one),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2 * b + 1))]
    with j hj h₀ h₁ h₂
  change 0 ≤ C (u j) at h₀
  have hμ : challengeWeight s j ≤ μ.real {w j} := by
    have h' := ENNReal.toReal_mono (measure_ne_top μ {w j})
      (((le_add_of_nonneg_left bot_le : ENNReal.ofReal (challengeWeight s j) • Measure.dirac (w j) ≤
        ENNReal.ofReal s • Measure.dirac D.endpoint +
        ENNReal.ofReal (challengeWeight s j) • Measure.dirac (w j)).trans (hp j)) {w j})
    simpa only [Measure.real, smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem
      (mem_singleton _), mul_one, ENNReal.toReal_ofReal (hq j).le] using h'
  have hw' := hw j _ hj
  have hl := (div_lt_iff₀' (hq j)).mp hw'
  have hh := hl.trans_le ((mul_le_mul_of_nonneg_right hμ ((hm j).trans hw').le).trans
    ((D.expense_atom (P (u j)) (d (u j)) h₀ _).trans
      (D.weightedUse_bound _ _ _ _)))
  change b ≤ D.ruleRisk (P (u j)) μ (d (u j)) (C (u j))
  change D.blindTail μ (C (u j) / 2) < 1 at h₁
  linarith only [hh, h₁, h₂]

theorem expense_obstruction (hc : Tendsto C atTop atTop)
    (h : ¬ D.BoundedExpense P d C) (hs : s ∈ Ioo (0 : ℝ) 1) :
    ∃ ρ : ProbabilityMeasure W, (ρ : Measure W).real {D.endpoint} = s ∧
      ∃ u : ℕ → ℕ, Tendsto u atTop atTop ∧
        Tendsto (fun j => D.ruleRisk (P (u j)) (ρ : Measure W) (d (u j)) (C (u j)))
          atTop atTop := by
  have hh (M : ℝ) (hm : 0 < M) (j : ℕ) : ∃ n ≥ j, ∃ w ≠ D.endpoint,
      ∀ q, q = d n → M < D.expense (P n) q (C n) w := by
    have hu : ∃ n ≥ j, ∃ w, M < D.expense (P n) (d n) (C n) w := by
      by_contra! hn
      exact h ⟨M, hm, eventually_atTop.mpr ⟨j, hn⟩⟩
    obtain ⟨n, hn, w, hw⟩ := hu
    refine ⟨n, hn, w, ?_, fun q hq => hq.symm ▸ hw⟩
    intro e
    have he := hm.trans hw
    simp [expense, e] at he
  obtain ⟨ρ, he, u, hu, hr⟩ := D.expense_obstruction_for hc (fun n q => q = d n) hh hs
  exact ⟨ρ, he, u, hu.tendsto_atTop, hr d (.of_forall fun _ => rfl)⟩

end PricedChoice

end Rati.SLT.LawFamily

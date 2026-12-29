/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.BatchLimit

/-! # Which population averages do the first moments determine?

A continuous mean determined by the first k-1 moments must have a
polynomial integrand of degree below k on the signal interval.
In particular every new moment can distinguish some new pair.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily
open scoped ENNReal Topology
open Real Experiments

variable {m k j : ℕ} {d : ℝ} {μ ν : Population}

variable {g : Signal → ℝ}

/-- A constant plus a linear combination of powers strictly below k.
For k = 0 this still allows the constants. -/
def Below (k : ℕ) (g : Signal → ℝ) : Prop :=
  ∃ (a : Fin k → ℝ) (c : ℝ), ∀ x, g x = ∑ j, power j.val x * a j + c

theorem continuous_power (k : ℕ) : Continuous (power k) := continuous_subtype_val.pow k

theorem continuous_moment (k : ℕ) : Continuous (moment k) :=
  continuous_populationMean (continuous_power k)

private def pairs (k : ℕ) (g : Signal → ℝ) : Set ((Fin k → ℝ) × ℝ) :=
  range fun μ => (fun j => moment j.val μ, populationMean g μ)

private theorem pairs_compact (k : ℕ) (hg : Continuous g) :
    IsCompact (pairs k g) :=
  isCompact_range ((continuous_pi fun j : Fin k => continuous_moment j.val).prodMk
    (continuous_populationMean hg))

private theorem pairs_convex (k : ℕ) (hg : Continuous g) : Convex ℝ (pairs k g) := by
  rintro _ ⟨μ, rfl⟩ _ ⟨ν, rfl⟩ u v hu hv he
  refine ⟨populationMix μ ν hu hv he, Prod.ext ?_ ?_⟩
  · funext j
    exact populationMean_mix μ ν hu hv he (power_integrable j.val μ) (power_integrable j.val ν)
  exact populationMean_mix μ ν hu hv he
    (hg.integrable_of_hasCompactSupport (.of_compactSpace _))
    (hg.integrable_of_hasCompactSupport (.of_compactSpace _))

theorem Below.equal (hg : Below k g) (h : MatchBelow k μ ν) :
    populationMean g μ = populationMean g ν := by
  obtain ⟨a, c, he⟩ := hg
  have hh (ρ : Population) : populationMean g ρ = ∑ j, moment j.val ρ * a j + c := by
    have hi (j : Fin k) : Integrable (fun x => power j.val x * a j) (ρ : Measure Signal) :=
      (power_integrable j.val ρ).mul_const _
    simp_rw [populationMean, he]
    rw [integral_add (integrable_finsetSum _ fun j _ => hi j) (integrable_const _),
      integral_finsetSum _ (fun j _ => hi j), integral_const, probReal_univ, one_smul]
    simp_rw [integral_mul_const]
    rfl
  rw [hh, hh]
  exact congrArg (· + c) (Finset.sum_congr rfl fun j _ =>
    congrArg (· * a j) (h j.val j.isLt))

theorem below_iff (k : ℕ) (hg : Continuous g) :
    Below k g ↔ ∀ μ ν, MatchBelow k μ ν → populationMean g μ = populationMean g ν := by
  refine ⟨fun h _ _ => h.equal, fun h => ?_⟩
  obtain ⟨L, c, hl⟩ := Math.ScalarRecovery.affine_exact
    (pairs_convex k hg) (pairs_compact k hg) (by
      rintro _ _ _ ⟨μ, he⟩ ⟨ν, he'⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      obtain ⟨heq, rfl⟩ := Prod.mk.inj he'
      exact h μ ν fun j hj => congrFun heq.symm ⟨j, hj⟩)
  refine ⟨fun j => L (Pi.single j 1), c, fun x => ?_⟩
  let δ : Population := ⟨Measure.dirac x, inferInstance⟩
  have hm (f : Signal → ℝ) : populationMean f δ = f x := integral_dirac f x
  have he := hl _ _ ⟨δ, rfl⟩
  simp only [moment, hm] at he
  rw [← he]
  rw [pi_eq_sum_univ' (fun j : Fin k => power j.val x)]
  simp only [map_sum, map_smul, smul_eq_mul]

/-- A power of positive degree cannot agree on the signal
interval with any polynomial of lower degree. -/
theorem power_not_below (hk : 0 < k) : ¬ Below k (power k) := by
  rintro ⟨a, c, he⟩
  let f := fun x : ℝ => ∑ j : Fin k, x ^ j.val * a j
  have hf : AnalyticOnNhd ℝ (fun x => f x + c) univ := by
    intro x _
    have hs : AnalyticAt ℝ f x := by
      unfold f
      exact Finset.analyticAt_fun_sum _ fun j _ =>
        (analyticAt_id.pow j.val).mul analyticAt_const
    exact hs.add analyticAt_const
  have hq : AnalyticOnNhd ℝ (fun x : ℝ => x ^ k) univ := fun _ _ => analyticAt_id.pow _
  have hfg := hq.eq_of_eventuallyEq hf (z₀ := 0) (by
    filter_upwards [Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) zero_lt_one] with x hx
    exact he ⟨x, hx⟩)
  let B := ∑ j, |a j|
  have hb : 0 ≤ B := Finset.sum_nonneg fun j _ => abs_nonneg _
  let x := 1 + B + |c|
  have hx : 1 ≤ x := by unfold x; linarith [abs_nonneg c]
  have hp := one_le_pow₀ hx (n := k - 1)
  have hl : f x ≤ x ^ (k - 1) * B := by
    unfold f B
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    exact (mul_le_mul_of_nonneg_left (le_abs_self (a j)) (pow_nonneg (by linarith) _)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hx (by omega)) (abs_nonneg _))
  have hu : c ≤ x ^ (k - 1) * |c| :=
    (le_abs_self c).trans (le_mul_of_one_le_left (abs_nonneg _) hp)
  have hx' : x ^ (k - 1) * x = x ^ k := by rw [← pow_succ, Nat.sub_add_cancel hk]
  have ht : x ^ k = f x + c := congrFun hfg x
  have hs := mul_lt_mul_of_pos_left (show B + |c| < x by unfold x; linarith)
    (lt_of_lt_of_le zero_lt_one hp)
  linarith

theorem moment_pair (hk : 0 < k) :
    ∃ μ ν, MatchBelow k μ ν ∧ moment k μ ≠ moment k ν := by
  have h := power_not_below hk
  rw [below_iff k (continuous_power k)] at h
  push Not at h
  exact h

/-- Consistency at every population already requires the full
order-k information threshold. The converse is uniform. -/
theorem moment_iff {S : Schedule} (hs : Vanishing S) (hk : 0 < k)
    (hm : ∀ᶠ i in atTop, k ≤ S.m i) :
    (∃ R, Consistent S.experiments (moment k) R) ↔ Enough S k := by
  obtain ⟨_, _, ha, h⟩ := moment_pair hk
  refine ⟨fun ⟨_, hc⟩ => necessary hs (hm.mono fun _ h => hk.trans_le h)
    hc (continuous_moment k) ha h, fun he => ?_⟩
  obtain ⟨_, hu⟩ := estimable_moment hs hk hm he
  exact ⟨_, hu.consistent⟩

theorem moment_uniform_iff {S : Schedule} (hs : Vanishing S) (hk : 0 < k)
    (hm : ∀ᶠ i in atTop, k ≤ S.m i) :
    Estimable S.experiments (moment k) ↔ Enough S k :=
  ⟨fun ⟨_, hu⟩ => (moment_iff hs hk hm).mp ⟨_, hu.consistent⟩, estimable_moment hs hk hm⟩

/-- A strict bound on the variation remaining after fixing the
moments gives a polynomial approximation of half that width. -/
theorem below_approximation (hg : Continuous g) {r : ℝ} (hr : 0 < r)
    (h : ∀ μ ν, MatchBelow k μ ν → |populationMean g μ - populationMean g ν| < 2 * r) :
    ∃ f, Below k f ∧ ∀ x, |g x - f x| < r := by
  obtain ⟨L, c, hl⟩ := Math.ScalarRecovery.affine_of_fibers
    (pairs_convex k hg) (pairs_compact k hg) hr (by
      rintro _ _ _ ⟨μ, he⟩ ⟨ν, he'⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      obtain ⟨heq, rfl⟩ := Prod.mk.inj he'
      exact h μ ν fun j hj => congrFun heq.symm ⟨j, hj⟩)
  refine ⟨fun x => L (fun j : Fin k => power j.val x) + c,
    ⟨fun j => L (Pi.single j 1), c, fun x => ?_⟩, fun x => ?_⟩
  · dsimp only
    rw [pi_eq_sum_univ' (fun j : Fin k => power j.val x)]
    simp only [map_sum, map_smul, smul_eq_mul]
  let δ : Population := ⟨Measure.dirac x, inferInstance⟩
  have hm (f : Signal → ℝ) : populationMean f δ = f x := integral_dirac f x
  have he := hl _ _ ⟨δ, rfl⟩
  rw [abs_sub_comm]
  simpa only [moment, hm] using he

end Rati.SLT.DiscountProbe.FreshPanel

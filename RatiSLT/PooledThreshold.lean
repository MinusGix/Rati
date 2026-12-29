/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.BinaryThreshold
import RatiSLT.PooledMenu

/-! # A binary decision criterion uniform over all changing payoffs

The rate comparison applies to arbitrary sequences of binary
problems. No uniform lower bound on a payoff difference, or
convergence of the payoffs themselves, is needed.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter LawFamily Experiments Panels
open scoped ENNReal Topology

variable {S : Schedule} {n : ℕ} {μ ν : Population} {g : Population → ℝ} {r : ℝ}
variable {u : Population → Bool → ℝ} {U : ℕ → Population → Bool → ℝ}
local instance : Nonempty Population := ⟨neutral⟩
open Asymptotics

def Schedule.crossing (S : Schedule) (n : ℕ) (g : Population → ℝ) :=
  opposition (S.people n) (S.person n) g

theorem Schedule.crossing_nonneg (S : Schedule) (n : ℕ) (hg : Continuous g) :
    0 ≤ S.crossing n g := opposition_nonneg _ (S.person_continuous n) hg

theorem Schedule.crossing_attained (S : Schedule) (n : ℕ) (hg : Continuous g) :
    ∃ μ ν, S.contrast n μ ν ≤ 1 ∧ S.crossing n g = max 0 (min (g μ) (-g ν)) :=
  opposition_attained _ (S.person_continuous n) hg

theorem Schedule.crossing_lt_iff (S : Schedule) (n : ℕ) (hg : Continuous g) (hr : 0 < r) :
    S.crossing n g < r ↔ ∀ μ ν, r ≤ g μ → g ν ≤ -r → 1 < S.contrast n μ ν := by
  constructor
  · intro hh μ ν hx hy
    by_contra! h
    exact hh.not_ge ((le_max_of_le_right (le_min hx (le_neg.mpr hy))).trans
      (stake_le_opposition (S.person_continuous n) hg h))
  intro h
  obtain ⟨μ, ν, hμ, he⟩ := S.crossing_attained n hg
  rw [he, max_lt_iff]
  refine ⟨hr, lt_of_not_ge fun ha => ?_⟩
  exact (h μ ν (le_min_iff.mp ha).1 (le_neg.mp (le_min_iff.mp ha).2)).not_ge hμ

theorem Schedule.binary_bounds (S : Schedule) (n : ℕ)
    (hg : Continuous (payoffGap u true false))
    (hm : (mixtures Signal).Affine (payoffGap u true false)) :
    S.crossing n (payoffGap u true false) / 8 ≤ S.regretRisk n u ∧
    S.regretRisk n u ≤ 2 * S.crossing n (payoffGap u true false) :=
  opposition_bounds (P := S.pooledFamily n) (S.pooled_joint n)
    (S.person_continuous n) (S.person_affine n) hg hm

theorem Schedule.binary_rate (S : Schedule)
    (hg : ∀ n, Continuous (payoffGap (U n) true false))
    (hm : ∀ n, (mixtures Signal).Affine (payoffGap (U n) true false)) :
    (fun n => S.regretRisk n (U n)) =Θ[atTop]
      fun n => S.crossing n (payoffGap (U n) true false) := by
  have h (n) := S.binary_bounds n (hg n) (hm n)
  have hn (n) := S.crossing_nonneg n (hg n)
  have hr (n) : 0 ≤ S.regretRisk n (U n) := by linarith only [hn n, (h n).1]
  constructor
  · refine isBigO_iff.mpr ⟨2, .of_forall fun n => ?_⟩
    simp only [Real.norm_eq_abs, abs_of_nonneg (hn n), abs_of_nonneg (hr n)]
    exact (h n).2
  refine isBigO_iff.mpr ⟨8, .of_forall fun n => ?_⟩
  simp only [Real.norm_eq_abs, abs_of_nonneg (hn n), abs_of_nonneg (hr n)]
  linarith only [(h n).1]

/-- Test whether regret is negligible relative to any given
eventually positive scale. Both competing truths may change as
the sample grows. -/
theorem Schedule.binary_relative (S : Schedule)
    (hg : ∀ n, Continuous (payoffGap (U n) true false))
    (hm : ∀ n, (mixtures Signal).Affine (payoffGap (U n) true false))
    {b : ℕ → ℝ} (hb : ∀ᶠ n in atTop, 0 < b n) :
    Tendsto (fun n => S.regretRisk n (U n) / b n) atTop (𝓝 0) ↔
      ∀ ε > 0, ∀ᶠ n in atTop, ∀ μ ν, ε * b n ≤ payoffGap (U n) true false μ →
        payoffGap (U n) true false ν ≤ -(ε * b n) → 1 < S.contrast n μ ν := by
  rw [((S.binary_rate hg hm).div (isTheta_refl b atTop)).tendsto_zero_iff]
  constructor
  · intro h ε hε
    filter_upwards [hb, (tendsto_order.mp h).2 ε hε] with n hn hr
    exact (S.crossing_lt_iff n (hg n) (mul_pos hε hn)).mp ((div_lt_iff₀ hn).mp hr)
  intro h
  refine tendsto_order.mpr ⟨fun ε hε => ?_, fun ε hε => ?_⟩
  · filter_upwards [hb] with n hn
    exact hε.trans_le (div_nonneg (S.crossing_nonneg n (hg n)) hn.le)
  filter_upwards [hb, h ε hε] with n hn hr
  exact (div_lt_iff₀ hn).mpr ((S.crossing_lt_iff n (hg n) (mul_pos hε hn)).mpr hr)

/-- The same test can demand arbitrarily large separation,
uniformly over opposed truths at each fixed relative margin. -/
theorem Schedule.binary_separation (S : Schedule)
    (hg : ∀ n, Continuous (payoffGap (U n) true false))
    (hm : ∀ n, (mixtures Signal).Affine (payoffGap (U n) true false))
    {b : ℕ → ℝ} (hb : ∀ᶠ n in atTop, 0 < b n) :
    Tendsto (fun n => S.regretRisk n (U n) / b n) atTop (𝓝 0) ↔
      ∀ ε > 0, ∀ K > 0, ∀ᶠ n in atTop, ∀ μ ν, ε * b n ≤ payoffGap (U n) true false μ →
        payoffGap (U n) true false ν ≤ -(ε * b n) → K < S.contrast n μ ν := by
  refine ⟨fun ht ε hε K hk => ?_, fun h =>
    (S.binary_relative hg hm hb).mpr fun ε hε => h ε hε 1 one_pos⟩
  have he := ((S.binary_rate hg hm).div (isTheta_refl b atTop)).tendsto_zero_iff.mp ht
  filter_upwards [hb, (tendsto_order.mp he).2 (ε / (K+1)) (by positivity)]
    with n hn h
  let t := ε / (K+1) * b n
  have h₀ : 0 < t := by unfold t; positivity
  have ha : t * (K+1) = ε * b n := by
    unfold t
    rw [mul_right_comm, div_mul_cancel₀ _ (by positivity)]
  have hl : t ≤ ε * b n := by rw [← ha]; exact le_mul_of_one_le_right h₀.le (by linarith)
  intro μ ν hv hw
  have h₁ : payoffGap (U n) true false μ - payoffGap (U n) true false ν ≤
      2 * t * S.contrast n μ ν :=
    opposed_separation (S.people n) (S.person_continuous n) (S.person_affine n)
      (hg n) (hm n) ((div_lt_iff₀ hn).mp h) (hl.trans hv) (hw.trans (neg_le_neg hl))
  by_contra! hh
  linarith only [h₀, ha, h₁, hv, hw, mul_le_mul_of_nonneg_left hh h₀.le]

theorem pooled_one_sign (N : ℕ → ℕ) (d : ℕ → ℝ) :
    Pooled (oneSign N d) 1 ↔ Tendsto (signBudget N d) atTop atTop := by
  have h := not_summable_iff_tendsto_nat_atTop_of_nonneg
    (f := fun i => (N i : ℝ) * d i ^ 2) (fun _ => by positivity)
  rw [pooled_iff_uncapped]
  unfold signBudget
  simpa [oneSign, width_odd (by decide : Odd 1), info, ← Fin.sum_univ_eq_sum_range]
    using h

end Rati.SLT.DiscountProbe.FreshPanel

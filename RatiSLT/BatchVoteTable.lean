/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.BatchVoteSize

/-!
# One deterministic bit for a population moment

Split a person's actions into k disjoint blocks. Take a majority in
each and send the parity of the negative majorities, using true for
even parity. A known scale recovers the desired moment up to uniform
bias. Its square is bounded below by a constant times the kth power
of the capped information.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence LawFamily
open Experiments Real
open scoped ENNReal Topology

variable {m k s : ℕ} {d u : ℝ}

private theorem block_sign (hs : 0 < s) (k : ℕ) (w : Row (s * k)) :
    ProbDist.blockProduct (fun w => sign (vote hs w)) k w ^ 2 = 1 := by
  induction k with
  | zero => simp [ProbDist.blockProduct]
  | succ k ih =>
    simp only [ProbDist.blockProduct, ProbDist.joinScores, mul_pow, ih, sign_sq, mul_one]

/-- All k votes together cost one bit. -/
theorem parity_table (hs : 0 < s) (hm : s * k ≤ m) :
    ∃ b : Row m → Bool, ∀ p : ProbDist Bool ℝ,
      (p.iid m).expect (fun w => sign (b w)) =
        (p.iid s).expect (fun w => sign (vote hs w)) ^ k := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
  let f := ProbDist.blockProduct (fun w => sign (vote hs w)) k
  let t := ProbDist.joinScores f (fun _ : Row r => 1)
  have e (w : Row (s * k + r)) : sign (decide (t w = 1)) = t w := by
    have h : t w ^ 2 = 1 := by simp only [t, f, ProbDist.joinScores, mul_one, block_sign]
    rcases sq_eq_one_iff.mp h with h | h <;> norm_num [h, DiscountProbe.sign]
  refine ⟨fun w => decide (t w = 1), fun p => ?_⟩
  simp_rw [e]
  unfold t f
  rw [ProbDist.expect_joinScores, ProbDist.expect_const, mul_one, ProbDist.expect_blockProduct]

theorem power_error {a b z : ℝ} (h : |a - b| ≤ z) (hb : |b| ≤ 1)
    (hz : z ≤ 1) (k : ℕ) : |a^k - b^k| ≤ 3^k * z := by
  have hu := (abs_nonneg _).trans h
  have ha : |a| ≤ 2 := by linarith only [abs_sub_abs_le_abs_sub a b, h, hz, hb]
  induction k with
  | zero => simpa using hu
  | succ k ih =>
    have h₁ := mul_le_mul ih ha (abs_nonneg _) (by positivity)
    have h₂ := mul_le_mul (pow_le_one₀ (abs_nonneg _) hb (n := k)) h
      (abs_nonneg _) zero_le_one
    calc
      _ = |(a^k - b^k) * a + b^k * (a - b)| := by congr 1; ring
      _ ≤ _ := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_pow, pow_succ]
        linarith only [h₁, h₂, mul_le_mul_of_nonneg_right
          (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3) (n := k)) hu]

def voteMean (d : ℝ) (b : Row m → Bool) (μ : Population) :=
  2 * ((records m d).population μ).map b true - 1

theorem voteMean_sign (d : ℝ) (b : Row m → Bool) (μ : Population) :
    voteMean d b μ =
      ((records m d).population μ).expect (fun w => DiscountProbe.sign (b w)) := by
  let p := (records m d).population μ
  have hs := (p.map b).sum_eq_one
  change 2 * p.map b true - 1 = p.expect (fun w => DiscountProbe.sign (b w))
  rw [← ProbDist.expect_map b p DiscountProbe.sign, ProbDist.expect, Fintype.sum_bool]
  rw [Fintype.sum_bool] at hs
  norm_num [DiscountProbe.sign] at hs ⊢
  linarith only [hs]

theorem vote_table (hk : 0 < k) (hm : k ≤ m) (hd : 0 < d)
    (hu : u ∈ Ioc (0 : ℝ) (1 / 4)) (h : d ≤ u) :
    ∃ (b : Row m → Bool) (a : ℝ), a ∈ Ioc (0 : ℝ) 1 ∧
      (u ^ 2 / (6 * k)) ^ k * min 1 (info m d) ^ k ≤ a ^ 2 ∧
      ∀ μ : Population, |(2 * ((records m d).population μ).map b true - 1) / a -
        moment k μ| ≤ 3^k * (4 * u) := by
  have hv : u ∈ Ioc (0 : ℝ) 1 := ⟨hu.1, by linarith [hu.2]⟩
  obtain ⟨s, hs, hs', h₁, h₂⟩ := select_block hk hm hd hv h
  obtain ⟨b, hb⟩ := parity_table hs hs'
  have hp := scale_pos hs hd
  let a := scale s d ^ k
  refine ⟨b, a, ⟨pow_pos hp _, pow_le_one₀ hp.le ((scale_le h₁ hu.1.le).trans hv.2)⟩, ?_,
    fun μ => ?_⟩
  · unfold a
    rw [← mul_pow, ← pow_mul, Nat.mul_comm k 2, pow_mul]
    exact pow_le_pow_left₀ (by have := hu.1; unfold info; positivity) h₂ _
  let p := (records m d).population μ
  have e : (2 * p.map b true - 1) / a = p.expect (fun w => a⁻¹ * sign (b w)) := by
    rw [ProbDist.expect_const_mul, div_eq_inv_mul]
    exact congrArg (a⁻¹ * ·) (voteMean_sign d b μ)
  rw [e]
  apply score_bias μ (power_integrable k μ)
  intro x
  rw [ProbDist.expect_const_mul]
  change |a⁻¹ * ((choice (d * x.val)).iid m).expect _ - x.val ^ k| ≤ _
  rw [hb, ← div_eq_inv_mul, show a = scale s d ^ k from rfl, ← div_pow]
  exact power_error (vote_approx hs hd hv h h₁ x) (signal_bound x) (by linarith [hu.2]) k

end Rati.SLT.DiscountProbe.FreshPanel

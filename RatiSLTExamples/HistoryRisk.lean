/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.IntegerHistory

/-!
# Uniform minimax rate with an unknown speed

Two integer summaries achieve order 1/log n on the full rectangle
of rewards and speeds. Even a learner with access to the complete
record and told that α = 1/2 must incur this order of worst-case risk.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Ages

open Rati.Learning BinaryRegression Contrast Filter Set
open scoped Topology

def decode (n : ℕ) (b : Bool → ℤ) :=
  if 4 ≤ logSize n then recover n (fun j => b j) else 0

def rule (n : ℕ) := decode n ∘ encode n

def mse (n : ℕ) (est : (Fin n → Bool) → ℝ) (w : ℝ × ℝ) :=
  (law (predictor n w)).expect fun a => (est a - w.1) ^ 2

variable {n : ℕ} {w : ℝ × ℝ}

theorem mse_nonneg (n : ℕ) (est : (Fin n → Bool) → ℝ) (w : ℝ × ℝ) :
    0 ≤ mse n est w :=
  Finset.sum_nonneg fun _ _ => mul_nonneg ((law _).nonneg _) (sq_nonneg _)

theorem mse_eq (n : ℕ) (est : (Fin n → Bool) → ℝ) (x α : ℝ) :
    mse n est (x, α) = risk (cumulative (decay α) n) est x := rfl

theorem rule_error (hn : 1 ≤ n) (hl : 4 ≤ logSize n) (hw : w ∈ domain) (a : Fin n → Bool) :
    (rule n a - w.1) ^ 2 ≤
      2 * ((∑ j, projection (predictor n w) (weights n j) a ^ 2) + 2) / slope n ^ 2 := by
  rw [rule, Function.comp_apply, decode, ite_eq_left hl]
  simpa only [recover, Fintype.card_bool, Nat.cast_ofNat] using
    (separates hn hl).approx_error (slope_pos hl) hw a (b := fun j => encode n a j)
      (encode_bound hn a)

theorem rule_upper (hn : 1 ≤ n) (hl : 4 ≤ logSize n) (hw : w ∈ domain) :
    mse n (rule n) w ≤ 144 / curvature ^ 2 / logSize n := by
  unfold mse rule decode
  simp only [Function.comp_apply, ite_eq_left hl]
  have h := (separates hn hl).approx_risk (slope_pos hl) hw
    (B := fun a j => encode n a j) (encode_bound hn)
  rw [Fintype.card_bool, Nat.cast_ofNat] at h
  have hs : (∑ j, strength (weights n j)) ≤ 1 + logSize n :=
    (total_strength n).trans (harmonic_upper n)
  have hp : 0 < logSize n := by linarith
  have hc := curvature_pos
  refine h.trans ?_
  unfold slope
  field_simp
  linarith only [hs, hl]

theorem critical_lower (n : ℕ) (hl : 4 ≤ logSize n) :
    ∃ h ∈ Icc (0 : ℝ) 1, ∀ est : (Fin n → Bool) → ℝ,
      1 / 12 / logSize n ≤ max (mse n est (-h, 1 / 2)) (mse n est (h, 1 / 2)) := by
  obtain ⟨h, hh, he⟩ := minimax_lower
    (d := cumulative (decay (1 / 2)) n) (cumulative_bounded (by norm_num) n)
  refine ⟨h, hh, fun est => le_trans ?_ (he est)⟩
  have hp := strength_nonneg (cumulative (decay (1 / 2)) n)
  rw [strength_critical_cumulative] at hp ⊢
  have hl' : 0 < logSize n := by linarith
  field_simp
  linarith only [hl, harmonic_upper n]

theorem minimax (hn : 1 ≤ n) (hl : 4 ≤ logSize n) :
    (∀ est : (Fin n → Bool) → ℝ, ∃ w ∈ domain, 1 / 12 / logSize n ≤ mse n est w) ∧
    (∀ w ∈ domain, mse n (rule n) w ≤ 144 / curvature ^ 2 / logSize n) := by
  refine ⟨fun est => ?_, fun _ hw => rule_upper hn hl hw⟩
  obtain ⟨h, hh, ht⟩ := critical_lower n hl
  obtain ⟨hp, hu⟩ := hh
  rcases le_max_iff.mp (ht est) with he | he
  · exact ⟨(-h, 1 / 2), ⟨⟨by dsimp; linarith, by dsimp; linarith⟩, by norm_num⟩, he⟩
  · exact ⟨(h, 1 / 2), ⟨⟨by dsimp; linarith, hu⟩, by norm_num⟩, he⟩

theorem mse_limit (hw : w ∈ domain) :
    Tendsto (fun n => mse n (rule n) w) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_const_nhds (x := 144 / curvature ^ 2)).div_atTop logSize_atTop)
    (Eventually.of_forall fun _ => mse_nonneg _ _ _) ?_
  filter_upwards [eventually_ge_atTop 1, logSize_atTop.eventually (eventually_ge_atTop 4)]
    with n hn hl using rule_upper hn hl hw

/-- No size or regularity hypothesis on the set of allowed speeds.
Necessity only requires pointwise consistency at each fixed parameter. -/
theorem estimable_iff {S : Set ℝ} (hs : ∀ α ∈ S, 0 ≤ α) :
    (∃ est : (n : ℕ) → (Fin n → Bool) → ℝ, ∀ α ∈ S, ∀ x : ℝ, |x| ≤ 1 →
      Tendsto (fun n => mse n (est n) (x, α)) atTop (𝓝 0)) ↔
      ∀ α ∈ S, α ≤ 1 / 2 := by
  constructor
  · rintro ⟨est, he⟩ α ha
    rw [← cumulative_decay_diverges_iff, ← consistent_estimator_iff _
      (cumulative_bounded (hs α ha))]
    exact ⟨est, he α ha⟩
  · exact fun hu => ⟨rule, fun α ha _ hx =>
      mse_limit ⟨abs_le.mp hx, hs α ha, hu α ha⟩⟩

end Rati.SLT.DiscountProbe.Ages

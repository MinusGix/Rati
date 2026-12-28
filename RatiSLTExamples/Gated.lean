/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.Adaptive

/-!
# Diverging expected strength does not suffice

Start with a perfectly matched action. After true run a fresh batch of
weak probes. After false keep matching exactly. Half the records are
uninformative, even if the expected total strength grows without bound.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe
open Rati.Learning Filter MeasureTheory ProbeRates
open scoped Topology

variable {n : ℕ}

/-- Use the first fair action to decide whether to take the specified
probes. No external random seed is required. -/
def gate (d : Fin n → ℝ) : FeedbackPlan (n + 1) Bool ℝ where
  select x := Fin.cons 0 (if x 0 then d else (0 : Fin n → ℝ))
  causal x y i h := by
    cases i using Fin.cases with
    | zero => simp
    | succ i => simp [h 0 (Fin.succ_pos i)]

private theorem gate_after (d : Fin n → ℝ) (b : Bool) :
    (gate d).after b = FeedbackPlan.fixed (if b then d else 0) := by
  apply FeedbackPlan.ext
  funext x i
  simp [gate, FeedbackPlan.after, FeedbackPlan.fixed]

theorem gate_split (d : Fin n → ℝ) (u : ℝ) (g : (Fin (n + 1) → Bool) → ℝ) :
    ((Protocol.feedback (gate d)).law u).expect g =
      ((probeChannel d u).expect (fun x => g (Fin.cons true x)) +
        (probeChannel (0 : Fin n → ℝ) u).expect (fun x => g (Fin.cons false x))) / 2 := by
  let K : ℝ → Channel ℝ Bool ℝ := fun v => ⟨fun u => choice (v * u)⟩
  change ((gate d).channel K u).expect g = _
  rw [(gate d).expect_cons K (a := 0) (by intro; simp [gate])]
  change (choice (0 * u)).expect _ = _
  rw [zero_mul, choice_zero, ProbDist.expect, Fintype.sum_bool, gate_after, gate_after]
  simp only [↓reduceIte, Bool.false_eq_true, ProbDist.uniform_apply, Fintype.card_bool,
    Nat.cast_ofNat]
  change (2:ℝ)⁻¹ * (probeChannel d u).expect (fun x => g (Fin.cons true x)) +
    (2:ℝ)⁻¹ * (probeChannel (0 : Fin n → ℝ) u).expect (fun x => g (Fin.cons false x)) = _
  ring

theorem gate_strength (d : Fin n → ℝ) (b : Bool) (x : Fin n → Bool) :
    (Protocol.feedback (gate d)).strength (Fin.cons b x) = if b then strength d else 0 := by
  change strength ((gate d).select (Fin.cons b x)) = _
  rw [strength, Fin.sum_univ_succ]
  cases b <;> simp [gate, strength]

theorem gate_mean_strength (d : Fin n → ℝ) (u : ℝ) :
    ((Protocol.feedback (gate d)).law u).expect (Protocol.feedback (gate d)).strength =
      strength d / 2 := by
  rw [gate_split]
  simp [gate_strength, ProbDist.expect_const]

theorem gate_weak (d : Fin n → ℝ) (u : ℝ) :
    1 / 2 ≤ (Protocol.feedback (gate d)).weakMass u 0 := by
  let P := Protocol.feedback (gate d)
  have he : P.weakMass u 0 = (P.law u).expect fun x => if P.strength x ≤ 0 then 1 else 0 := by
    simp [Protocol.weakMass, ProbDist.expect, mul_ite]
  rw [he, gate_split]
  simp only [P, gate_strength, Bool.false_eq_true, ↓reduceIte, le_refl, ProbDist.expect_const]
  split <;> norm_num

private theorem gate_cost_cons {W : Type*} [MeasurableSpace W] (μ : Measure W) (S : Set W)
    (g f : W → ℝ) (d : Fin n → ℝ) (b : Bool) (x : Fin n → Bool) :
    (Protocol.feedback (gate d)).cost μ S g f (Fin.cons b x) =
      designCost μ S g f (if b then d else 0) x := by
  change designCost μ S g f ((gate d).select (Fin.cons b x)) (Fin.cons b x) = _
  rw [designCost_eq_exp _ _ _ _ _ _ 0, designCost_eq_exp _ _ _ _ _ _ 0]
  simp [score, scoreTerm, divergence, Fin.sum_univ_succ, gate, kl_choice_eq]

theorem gate_mean_cost {W : Type*} [MeasurableSpace W] (μ : Measure W) (S : Set W)
    (g f : W → ℝ) (d : Fin n → ℝ) (u : ℝ) :
    (Protocol.feedback (gate d)).meanCost μ S g f u =
      (meanCost μ S g f d u + posteriorMean μ S g (fun _ => 1)) / 2 := by
  have hz (x : Fin n → Bool) :
      designCost μ S g f 0 x = posteriorMean μ S g (fun _ => 1) := by
    rw [designCost_eq_exp _ _ _ _ _ _ 0]
    simp [score, scoreTerm, divergence, kl_choice_eq]
  rw [Protocol.meanCost, gate_split]
  simp only [gate_cost_cons, Bool.false_eq_true, ↓reduceIte, hz, ProbDist.expect_const]
  rfl

/-- A concrete gated experiment. The first position has zero mismatch
and the remaining n positions use either n^(-1/4) or zero. -/
def gated : ∀ n, Protocol n (Fin n → Bool)
  | 0 => Protocol.feedback (FeedbackPlan.fixed 0)
  | n + 1 => Protocol.feedback (gate (batch (decay (1 / 4)) n))

theorem gated_bounded (n : ℕ) : (gated n).Bounded := by
  intro x i
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    change |(gate (batch (decay (1 / 4)) n)).select x i| ≤ _
    cases i using Fin.cases with
    | zero => simp [gate]
    | succ i =>
      cases h : x 0 <;> simp [gate, h]
      simpa using batch_bounded (by norm_num : (0 : ℝ) ≤ 1 / 4) n i

theorem gated_vanishes {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x i, |(gated n).design x i| ≤ ε := by
  have ht : Tendsto (decay (1 / 4)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (ht.abs.eventually (gt_mem_nhds (show |(0 : ℝ)| < ε by simpa using hε)))
  refine eventually_atTop.mpr ⟨N + 1, ?_⟩
  rintro (_ | n) hn x i
  · omega
  have hl : |decay (1 / 4) n| ≤ ε := (hN n (by omega)).le
  change |(gate (batch (decay (1 / 4)) n)).select x i| ≤ _
  cases i using Fin.cases with
  | zero => simpa [gate] using hε.le
  | succ i =>
    cases h : x 0
    · simpa [gate, h] using hε.le
    · simpa [gate, h, batch] using hl

theorem gated_expectation_diverges (u : ℝ) :
    Tendsto (fun n => ((gated n).law u).expect (gated n).strength) atTop atTop := by
  rw [← Filter.tendsto_add_atTop_iff_nat 1]
  simp only [gated, gate_mean_strength]
  exact ((batch_diverges_iff (1 / 4)).mpr (by norm_num)).atTop_div_const (by norm_num)

theorem gated_not_growing (u : ℝ) : ¬Protocol.Grows gated u := by
  intro h
  have he := (h 0 le_rfl).comp (tendsto_add_atTop_nat 1)
  obtain ⟨n, hn⟩ := (he.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists
  exact hn.not_ge (gate_weak _ u)

private theorem gated_limit (f : W → ℝ)
    (ht : Tendsto (fun n => meanCost volume box (fun w => w 0 ^ 2) f
      (batch (decay (1 / 4)) n) 0) atTop (𝓝 0)) :
    Tendsto (fun n => (gated n).meanCost volume box (fun w => w 0 ^ 2) f 0)
      atTop (𝓝 (1 / 6)) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  simp only [gated, gate_mean_cost, square_prior_mean]
  have h := (ht.add_const (1 / 3)).div_const 2
  rwa [show ((0 : ℝ) + 1 / 3) / 2 = 1 / 6 by norm_num] at h

/-- Despite divergent *expected* information, the expected posterior
mean squared reward converges to 1/6 in both models. -/
theorem gated_posterior_limits :
    Tendsto (fun n => (gated n).meanCost volume box (fun w => w 0 ^ 2) (fun w => w 0) 0)
      atTop (𝓝 (1 / 6)) ∧
    Tendsto (fun n => (gated n).meanCost volume box (fun w => w 0 ^ 2)
      (fun w => w 0 * w 1) 0) atTop (𝓝 (1 / 6)) := by
  let D := batch (decay (1 / 4))
  let P (n : ℕ) := Protocol.feedback (FeedbackPlan.fixed (D n))
  have hb (n) : (P n).Bounded :=
    fun _ i => batch_bounded (by norm_num : (0 : ℝ) ≤ 1 / 4) n i
  have hg : Protocol.Grows P 0 := (Protocol.grows_fixed_iff D 0).mpr
    ((batch_diverges_iff _).mpr (by norm_num))
  exact ⟨gated_limit _ ((adaptive_known_iff hb).mpr hg),
    gated_limit _ ((adaptive_latent_iff hb).mpr hg)⟩

theorem gated_no_estimator :
    ¬ ∃ est : (n : ℕ) → (Fin n → Bool) → ℝ, ∀ u : ℝ, |u| ≤ 1 →
      Tendsto (fun n => (gated n).risk (est n) u) atTop (𝓝 0) :=
  fun h => gated_not_growing 0 ((Protocol.consistent_iff gated_bounded 0).mp h)

end Rati.SLT.DiscountProbe

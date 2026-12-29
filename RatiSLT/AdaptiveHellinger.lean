/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PredictableProduct
import RatiSLT.HellingerProduct

/-! # Hellinger criterion on adaptive histories

Under the first experiment the likelihood ratio of the second
has a finite limit. This limit is positive precisely where the
sum of the conditional squared Hellinger distances is finite.
There is no bound on the half log odds and no independence
assumption. Both experiments can use the whole history.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning MeasureTheory Set Filter BinaryEvidence Hellinger
open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → Bool}
  {H J V : ProbePlan} {u v : ℝ} {n k : ℕ}

theorem prediction_pos (H : ProbePlan) (u : ℝ) (a : Row n) (b : Bool) :
    0 < H.prediction u n a b :=
  choice_pos _ _

/-- Cumulative distance is a sum of these predictable increments. -/
def hellinger (H : ProbePlan) (u : ℝ) (J : ProbePlan) (v : ℝ)
    (X : ℕ → Ω → Bool) (ω : Ω) (i : ℕ) :=
  gap (H.prediction u i (history X i ω)) (J.prediction v i (history X i ω))

/-- The likelihood of the competing experiment divided by that of the reference. -/
def likelihoodRatio (H : ProbePlan) (u : ℝ) (J : ProbePlan) (v : ℝ)
    (X : ℕ → Ω → Bool) (ω : Ω) (n : ℕ) :=
  J.law v n (history X n ω) / H.law u n (history X n ω)

def rootPayoff (H : ProbePlan) (u : ℝ) (J : ProbePlan) (v : ℝ) : Payoff :=
  fun i a => Hellinger.root (H.prediction u i a) (J.prediction v i a)

omit [MeasurableSpace Ω] in
theorem hellinger_comm (H : ProbePlan) (u : ℝ) (J : ProbePlan) (v : ℝ)
    (X : ℕ → Ω → Bool) (ω : Ω) :
    H.hellinger u J v X ω = J.hellinger v H u X ω :=
  funext fun _ => gap_comm _ _

omit [MeasurableSpace Ω] in
theorem likelihoodRatio_pos (H : ProbePlan) (u : ℝ) (J : ProbePlan) (v : ℝ)
    (X : ℕ → Ω → Bool) (ω : Ω) (n : ℕ) : 0 < H.likelihoodRatio u J v X ω n :=
  div_pos (J.law_pos _ _) (H.law_pos _ _)

omit [MeasurableSpace Ω] in
theorem likelihoodRatio_inv (H : ProbePlan) (u : ℝ) (J : ProbePlan) (v : ℝ)
    (X : ℕ → Ω → Bool) (ω : Ω) (n : ℕ) :
    (H.likelihoodRatio u J v X ω n)⁻¹ = J.likelihoodRatio v H u X ω n :=
  inv_div _ _

theorem rootPayoff_pos (H : ProbePlan) (u : ℝ) (J : ProbePlan) (v : ℝ) (a : Row n)
    (b : Bool) : 0 < H.rootPayoff u J v n a b :=
  root_pos (H.prediction_pos _ _ _) (J.prediction_pos _ _ _)

omit [MeasurableSpace Ω] in
theorem sqrt_likelihoodRatio (H : ProbePlan) (u : ℝ) (J : ProbePlan) (v : ℝ)
    (X : ℕ → Ω → Bool) (ω : Ω) (n : ℕ) :
    √(H.likelihoodRatio u J v X ω n) =
      ∏ i ∈ Finset.range n, H.rootPayoff u J v i (history X i ω) (X i ω) := by
  induction n with
  | zero => simp [likelihoodRatio, law_apply, likelihood]
  | succ n ih =>
    rw [Finset.prod_range_succ, ← ih]
    unfold likelihoodRatio
    rw [history_succ, law_follow, law_follow, mul_div_mul_comm,
      Real.sqrt_mul (div_pos (J.law_pos _ _) (H.law_pos _ _)).le]
    rfl

variable [IsProbabilityMeasure P]

theorem Follows.ae_likelihoodRatio (hx : Follows P H u X) (J : ProbePlan) (v : ℝ) :
    ∀ᵐ ω ∂P, ∃ c ≥ (0 : ℝ), Tendsto (H.likelihoodRatio u J v X ω) atTop (𝓝 c) :=
  (J.coherent v).ae_ratio_limit hx (fun _ => H.law_pos u)

/-- A pathwise exponential bound in the cumulative predictable loss. -/
theorem Follows.ae_hellinger_bound (hx : Follows P H u X) (J : ProbePlan) (v : ℝ) :
    ∀ᵐ ω ∂P, ∃ C > (0 : ℝ), ∀ n, √(H.likelihoodRatio u J v X ω n) ≤
      C * Real.exp (-(∑ i ∈ Finset.range n, H.hellinger u J v X ω i)) := by
  have hl (n : ℕ) (a : Row n) :
      gap (H.prediction u n a) (J.prediction v n a) < 1 :=
    gap_lt_one (H.prediction_pos u a) (J.prediction_pos v a)
  filter_upwards [hx.ae_product_bound (F := H.rootPayoff u J v)
    (M := fun i a => 1 - gap (H.prediction u i a) (J.prediction v i a))
    (fun _ a b => (H.rootPayoff_pos u J v a b).le) (fun i a => sub_pos.mpr (hl i a))
    (fun _ a => expect_root (H.prediction_pos u a) _)] with ω hb
  simp only [sqrt_likelihoodRatio]
  exact upper_product (fun i => (hl i _).le) hb

theorem Follows.ae_hellinger_lower (hx : Follows P H u X) (J : ProbePlan) (v : ℝ) :
    ∀ᵐ ω ∂P, Summable (H.hellinger u J v X ω) →
      ∃ c > (0 : ℝ), ∀ᶠ n in atTop, c ≤ √(H.likelihoodRatio u J v X ω n) := by
  let g : Weight := fun i a => gap (H.prediction u i a) (J.prediction v i a)
  let F := H.rootPayoff u J v
  have hn (i : ℕ) (a : Row i) : 0 ≤ g i a := gap_nonneg _ _
  have hz := hx.ae_product_bound (F := fun i a b => control (F i a b))
    (M := fun i a => 1 + 2 * g i a) (fun _ _ _ => (control_pos _).le)
    (fun i a => by have := hn i a; positivity)
    (fun _ a => expect_control (H.prediction_pos u a) _)
  have hw := hx.ae_product_bound (F := fun i a b => hedge (F i a b))
    (M := fun i a => 1 + 5 * g i a) (fun _ _ _ => (hedge_pos _).le)
    (fun i a => by have := hn i a; positivity)
    (fun _ a => expect_hedge (H.prediction_pos u a) _)
  filter_upwards [hz, hw] with ω hZ hW hs
  have h0 (i : ℕ) : 0 ≤ H.hellinger u J v X ω i := gap_nonneg _ _
  simp only [sqrt_likelihoodRatio]
  exact product_lower (fun _ => H.rootPayoff_pos u J v _ _)
    (realized_summable (product_bounded h0 hs (c := 2) (by norm_num) hZ))
    (product_bounded h0 hs (c := 5) (by norm_num) hW)


/-- The likelihood criterion applies separately on every finite-loss
and infinite-loss part of one adaptive experiment. -/
theorem Follows.ae_hellinger_limit (hx : Follows P H u X) (J : ProbePlan) (v : ℝ) :
    ∀ᵐ ω ∂P, ∃ c ≥ (0 : ℝ), Tendsto (H.likelihoodRatio u J v X ω) atTop (𝓝 c) ∧
      (0 < c ↔ Summable (H.hellinger u J v X ω)) := by
  filter_upwards [hx.ae_likelihoodRatio J v, hx.ae_hellinger_bound J v,
    hx.ae_hellinger_lower J v] with ω he hu hl
  obtain ⟨c, hc, ht⟩ := he
  refine ⟨c, hc, ht, ?_, ?_⟩
  · intro hp
    by_contra hs
    have h0 := ht.sqrt
    have h₁ (i : ℕ) : 0 ≤ H.hellinger u J v X ω i := gap_nonneg _ _
    simp only [sqrt_likelihoodRatio] at hu h0
    have hz := product_zero (fun _ => (H.rootPayoff_pos u J v _ _).le) h₁ hs hu
    exact (Real.sqrt_pos.mpr hp).ne' (tendsto_nhds_unique h0 hz)
  · intro hs
    obtain ⟨a, ha, hb⟩ := hl hs
    exact Real.sqrt_pos.mp (ha.trans_le (ge_of_tendsto ht.sqrt hb))

theorem Follows.ae_hellinger_zero (hx : Follows P H u X) (J : ProbePlan) (v : ℝ) :
    ∀ᵐ ω ∂P, Tendsto (H.likelihoodRatio u J v X ω) atTop (𝓝 0) ↔
      ¬ Summable (H.hellinger u J v X ω) := by
  filter_upwards [hx.ae_hellinger_limit J v] with ω he
  obtain ⟨c, hc, ht, hh⟩ := he
  rw [← hh, not_lt]
  exact ⟨fun h => (tendsto_nhds_unique ht h).le, fun h => le_antisymm h hc ▸ ht⟩

end Rati.SLT.DiscountProbe.ProbePlan

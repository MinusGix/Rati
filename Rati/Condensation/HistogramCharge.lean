/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.HistogramChoice
import Rati.Condensation.ReferenceEntropy

/-!
# Comparing a table to reference costs on each fibre

The shared charge is the same in all three inequalities.
The remaining term is the maximum of three savings or
shortfalls relative to the original reports.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Histogram
open Real Set Rati.Learning Law ProbDist

variable {E X B D Y : Type} [Fintype E] [Fintype D]
    {μ : Law E} {ρ : Law D} {z : D → E} {m : ℝ}

def surprise (μ : Law E) (f : E → Y) (a : E) := -log (μ.mass f (f a))

theorem average_surprise (μ : Law E) (f : E → Y) : μ.p.expect (surprise μ f) = μ.H f := rfl

theorem baseline (part : Part μ ρ z m) (hm : 0 < m) (f : E → Y) :
    ρ.p.expect (surprise μ f ∘ z) + log m ≤ ρ.H (f ∘ z) := by
  rw [← expect_const ρ.p (log m),← expect_add,← average_surprise]
  apply expect_mono
  intro a
  have h := ρ.mass_pos (f ∘ z) a
  have b := log_le_log (mul_pos hm h) (part f ((f ∘ z) a))
  rw [log_mul hm.ne' h.ne'] at b
  simp only [Function.comp_apply,surprise] at b ⊢
  linarith only [b]

def net (μ : Law E) (x : Bool → E → X) (d : Bool → E → ℝ) (a : E) :=
  max (max (d false a - surprise μ (x false) a) (d true a - surprise μ (x true) a))
    (d false a + d true a - surprise μ (reports x) a)

/-- Private descriptions charged against reference tables.
These bounds must survive reweighting the source. -/
def Private (x : Bool → E → X) (s : E → B) (d : Bool → E → ℝ) : Prop :=
  ∀ {A : Type} [Fintype A] (τ : Law A) (y : A → E) (i : Bool),
    τ.given (x i ∘ y) (s ∘ y) ≤ τ.p.expect (d i ∘ y)

theorem local_price (x : Bool → E → X) (s : E → B) (c : E → ℝ) (d : Bool → E → ℝ)
    (part : Part μ ρ z m) (hm : 0 < m)
    (pub : ρ.H (s ∘ z) ≤ ρ.p.expect (c ∘ z))
    (pr : Private x s d) :
    objective ρ (fun i => x i ∘ z) (s ∘ z) ≤
      ρ.p.expect (fun a => c (z a) + net μ x d (z a)) - log m := by
  have l := ρ.p.expect_mono (fun a => le_trans (le_max_left _ _)
    (le_max_left _ _) : ∀ a, (d false ∘ z) a - (surprise μ (x false) ∘ z) a ≤ net μ x d (z a))
  have r := ρ.p.expect_mono (fun a => le_trans (le_max_right _ _)
    (le_max_left _ _) : ∀ a, (d true ∘ z) a - (surprise μ (x true) ∘ z) a ≤ net μ x d (z a))
  have j := ρ.p.expect_mono (fun a => le_max_right _ _ :
    ∀ a, (d false ∘ z) a + (d true ∘ z) a - (surprise μ (reports x) ∘ z) a ≤ net μ x d (z a))
  rw [expect_sub] at l r
  rw [expect_sub,expect_add] at j
  rw [price_iff,expect_add]
  have h := pr ρ z false
  have k := pr ρ z true
  change ρ.H (s ∘ z) ≤ ρ.p.expect (fun a => c (z a)) at pub
  refine ⟨by linarith only [l,h,pub,baseline part hm (x false)],
    by linarith only [r,k,pub,baseline part hm (x true)],?_⟩
  have b : ρ.p.expect (surprise μ (reports x) ∘ z) + log m ≤
      ρ.H (reports (fun i => x i ∘ z)) := baseline part hm (reports x)
  linarith! only [j,h,k,pub,b]

end Rati.Condensation.TwoReader.Histogram

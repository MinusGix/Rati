/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.LabelMap
import Rati.Condensation.DenominatorGap

/-!
# An explicit price gap for rational label laws

Round the message to a deterministic function of the shared
word. All tuple probabilities change by at most twice the total
cost. Below the spacing of the two rational tables this already
gives an exact deterministic map.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Function Marginal
variable {E F G J X D Y : Type} [Fintype E] [Fintype F] [Fintype G] [Fintype J] [Fintype D]
    {μ : Law E} {ν : Law F} {ρ : Law G} {σ : Law J} {p : G → E} {t : G → D}
    {n r : ℕ} {z : F → Fin n → E} {x : Bool → E → X}
    {j : E → J} {K : Channel E D ℝ} {y : Bool → F → Y}
    {N M L : ℕ} {v : ℝ}

theorem ExactCodeOn.round_labelMap {h : ν.Push (μ.iid n) z} (g : ρ.Push μ p)
    (a : ExactCodeOn h y (g.observe t) r v) (u : μ.Push σ j)
    (f : ∀ i, FactorsThrough (word n j ∘ z) (y i))
    (same : info ν y ≤ n * μ.H j)
    (s : HasDenominator N σ.p) (m : HasDenominator M (ρ.mass (fun w => (j (p w), t w))))
    (b : N ^ n ∣ L) (c : M ^ r ∣ L) (l : 0 < L) (small : L * (2 * (n * v)) < 1) :
    LabelMap σ ρ (j ∘ p) t n r := by
  obtain ⟨q,o⟩ := a.near_labelMap g u f same
  refine ⟨q,fun {k} {i} d e w => ?_⟩
  have h₁ := (s.map_word (view i ∘ fun z a => (z a,q z a))).enlarge b
  have h₂ := (m.iid_mass k).enlarge ((pow_dvd_pow M e).trans c)
  exact h₁.eq_of_close h₂ l
    ((mul_le_mul_of_nonneg_left (o d e w) (Nat.cast_nonneg _)).trans_lt small)

/-- A single lower bound for all extensions and independent masks.
The denominator may be any common multiple of the word and tuple
denominators. -/
theorem zero_or_gap {h : ν.Push (μ.iid n) z} (g : ρ.Push μ p)
    (a : ExactCodeOn h y (g.observe t) r v) (u : μ.Push σ j)
    (e : (μ.push_id.observe j).decisions = (g.observe t).decisions)
    (read : ∀ i, FactorsThrough j (x i)) (common : info μ x = μ.H j)
    (f : ∀ i, FactorsThrough (words n x i ∘ z) (y i))
    (same : info ν y ≤ info (μ.iid n) (words n x))
    (s : HasDenominator N σ.p) (m : HasDenominator M (ρ.mass (fun w => (j (p w), t w))))
    (b : N ^ n ∣ L) (c : M ^ r ∣ L) (l : 0 < L) :
    ExactCode μ x (g.observe t) n r 0 ∨ 1 / (2 * L) ≤ n * v := by
  refine or_iff_not_imp_right.mpr fun w => ?_
  have k := (lt_div_iff₀ (by positivity : 0 < 2 * (L : ℝ))).mp (lt_of_not_ge w)
  have q := a.round_labelMap g u (fun i _ _ t => funext fun k => read i (congrFun (f i t) k))
    (by rwa [info_words,common] at same) s m b c l (by linarith only [k])
  exact exact_on_id.mp ((labelMap_iff g u e read common (fun _ _ _ e => e) le_rfl).mpr q)

end Rati.Condensation.TwoReader.Experiment

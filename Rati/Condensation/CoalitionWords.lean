/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.CoalitionCost
import Rati.Condensation.BudgetMinimum

/-!
# Fixed coalition weights against all block codes

One distribution on the two singleton bills and the joint
bill gives a lower bound for every length and every admissible
code. The matching upper bound controls each bill separately.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Channel
variable {E F X S D : Type} [Fintype E] [Fintype F] [Fintype S] [Fintype D]
    {μ : Law E} {ν : Law F} {n : ℕ} [NeZero n] {z : F → Fin n → E}
    {x : Bool → E → X} {K : Channel E D ℝ} {t : ℝ}

theorem word_allocation (x : Bool → E → X) (h : ν.Push (μ.iid n) z) (s : F → S) :
    Allocated μ x (h.withIndex s) (fun i =>
      account (sharedCosts ν (fun j => words n x j ∘ z) s) i / n) := by
  classical
  let q := sampledHistory (fun j w => z w j) s
  refine ⟨_,_,inferInstance,inferInstance,_,_,q,h.atPosition,?_,_,
    h.atPosition.observe_map q (fun a => (a.1.1,a.2))⟩
  intro i
  dsimp only
  rw [account_costs h (words n x) s i]
  exact (le_div_iff₀' (Nat.cast_pos.mpr (NeZero.pos n))).mpr
    ((sampled_costs x h s i).trans (le_add_of_nonneg_right (ν.given_nonneg _ _)))

/-- A lower bound that applies even to noncanonical private files. -/
def SupportsPrice (μ : Law E) (x : Bool → E → X) (K : Channel E D ℝ) (t v : ℝ)
    (w : ProbDist (Option Bool) ℝ) : Prop :=
  ∀ {n : ℕ} [NeZero n] {F : Type} [Fintype F] {ν : Law F} {z : F → Fin n → E}
    {B : Finset Bool → Type} [Fintype (B Finset.univ)] (h : ν.Push (μ.iid n) z)
    (s : (A : Finset Bool) → F → B A),
      Decodes (fun j => words n x j ∘ z) s →
      Protects (h.withIndex (s Finset.univ)) K t →
      n * v ≤ w.expect (account (excesses ν (fun j => words n x j ∘ z) s))

variable [Nonempty D]

theorem weighted_word (x : Bool → E → X) (K : Channel E D ℝ) (a : 0 ≤ t)
    (w : ProbDist (Option Bool) ℝ) (h : ν.Push (μ.iid n) z) (f : F → S)
    (sim : (h.withIndex f).Simulates K t) :
    n * weightedPrice μ x K t w ≤
      w.expect (account (sharedCosts ν (fun j => words n x j ∘ z) f)) := by
  let c := account (sharedCosts ν (fun j => words n x j ∘ z) f)
  have u : (fun i => c i / n) ∈ Budgets μ x K t :=
    budgets_iff.mpr ⟨_,_,_,word_allocation x h f,sim⟩
  have y := weighted_le a u w
  simp only [ProbDist.expect,← mul_div_assoc,← Finset.sum_div] at y
  exact (le_div_iff₀' (Nat.cast_pos.mpr (NeZero.pos n))).mp y

theorem weighted_converse (μ : Law E) (x : Bool → E → X) (K : Channel E D ℝ) (a : 0 ≤ t)
    (w : ProbDist (Option Bool) ℝ) :
    SupportsPrice μ x K t (weightedPrice μ x K t w) w := by
  have : Nonempty E := μ.nonempty
  intro k _ A _ σ p B _ h s d b
  let f := s Finset.univ
  have sim : (h.withIndex f).Simulates K t :=
    (bayes_iff a).mpr fun r u g => sub_le_iff_le_add'.mp (b r u g)
  exact (weighted_word x K a w h f sim).trans
    (w.expect_mono (account_mono (sharedCosts_le σ d)))

theorem worst_weighted (μ : Law E) (x : Bool → E → X) (K : Channel E D ℝ) (a : 0 ≤ t) :
    IsGreatest (Set.range (weightedPrice μ x K t)) (minimumPrice μ x K t) := by
  obtain ⟨w,l⟩ := weights μ x K a
  refine ⟨⟨w,(least_weighted μ x K a w).unique l⟩,?_⟩
  rintro _ ⟨p,rfl⟩
  exact (weighted_le a (budgets_uniform.mpr (least_price μ x K a).1) p).trans_eq
    (p.expect_const _)

theorem word_weights (μ : Law E) (x : Bool → E → X) (K : Channel E D ℝ) (a : 0 ≤ t) :
    ∃ w, SupportsPrice μ x K t (minimumPrice μ x K t) w := by
  obtain ⟨w,l⟩ := (worst_weighted μ x K a).1
  exact ⟨w,l ▸ weighted_converse μ x K a w⟩

theorem publish_at_price (μ : Law E) (x : Bool → E → X) (K : Channel E D ℝ) (a : 0 ≤ t)
    (n : ℕ) [NeZero n] :
    ∃ (S : Type) (_ : Fintype S) (M : Channel E (S × Fin n) ℝ),
      Published μ x n (minimumPrice μ x K t +
        penalty (Fintype.card E) (Fintype.card D) n / n) M ∧
      Protects M K t :=
  (separately_iff.mpr (least_price μ x K a).1).publish n

end Rati.Condensation.TwoReader.Experiment

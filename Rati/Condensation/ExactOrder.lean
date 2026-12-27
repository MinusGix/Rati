/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.FractionRefinement
import Rati.Condensation.PerfectCommon
import Rati.Condensation.ExactFrontier

/-!
# Cutoff for exact observations of a word

An imperfect source allows exactly the sublinear orders and exactly
the channels below a minimizing forecast in the Blackwell order.
Even the relaxation to conditional independence alone has the same
cutoff. For that relaxation perfect sources allow every order.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Function Local Filter Topology
variable {E F X S D Y : Type} [Fintype E] [Fintype F] [Fintype D] {μ : Law E} {ν : Law F}
    {n r : ℕ} {z : F → Fin n → E} {x : Bool → E → X}
    {s : F → S} {K : Channel E D ℝ} {y : Bool → F → Y} {v : ℝ}

variable (k : ℕ → ℕ) (b : ∀ᶠ n in atTop, 1 ≤ k n ∧ k n ≤ n)

include b

theorem independent_orders :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, IndependentCode μ x n (k n) (singleRate μ x + ε)) ↔
      HasPerfect x μ ∨ Tendsto (fun n => (k n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  refine ⟨fun a => or_iff_not_imp_left.mpr (fun no => order_vanishes no k (b.mono
    fun _ h => h.2) a),?_⟩
  rintro (a|a) ε e
  · filter_upwards [b] with n l
    exact ((perfect_product a n (k n)).mono (add_nonneg (singleRate_nonneg μ x) e.le)
      le_rfl).independentCode l.1
  have d := exact_blank.mpr (le_refl (singleRate μ x))
  filter_upwards [b,d.vanishing e k (b.mono fun _ l => l.1) a] with n l c
  exact c.independentCode l.1

variable [Nonempty D] (no : ¬ HasPerfect x μ)
include no

theorem order_iff :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ExactCode μ x K n (k n) (singleRate μ x + ε)) ↔
      Dominated μ x K (singleRate μ x) ∧
        Tendsto (fun n => (k n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  constructor
  · intro a
    constructor
    · rw [← region_zero,region_iff_sharp]
      intro ε e
      filter_upwards [b,a _ e] with n l c i
      exact c.sampled l.1
    apply order_vanishes no k (b.mono fun _ l => l.2)
    intro ε e
    filter_upwards [b,a _ e] with n l c
    exact c.independentCode l.1
  rintro ⟨u,h⟩ ε e
  exact u.exactAt.vanishing e k (b.mono fun _ l => l.1) h

theorem refined_order_iff {A B : ℕ → Type} [∀ n, Fintype (A n)] {ρ : ∀ n, Law (A n)}
    {p : ∀ n, A n → Fin n → E} {w : ∀ n, (ρ n).Push (μ.iid n) (p n)}
    {u : ∀ n, Bool → A n → B n}
    (reads : ∀ n i, FactorsThrough (words n x i ∘ p n) (u n i))
    (same : ∀ n, info (ρ n) (u n) ≤ info (μ.iid n) (words n x))
    (safe : ∀ n, stateGain (words n x) (w n) (u n) = 0) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ExactCodeOn (w n) (u n) K (k n) (singleRate μ x + ε)) ↔
      Dominated μ x K (singleRate μ x) ∧
        Tendsto (fun n => (k n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
  constructor
  · intro a
    constructor
    · rw [← region_zero,refinement_iff_sharp reads same safe]
      intro ε e
      filter_upwards [b,a _ e] with n l c i
      exact c.sampled l.1
    apply order_vanishes no k (b.mono fun _ l => l.2)
    intro ε e
    filter_upwards [b,a _ e] with n l c
    exact c.independentCode l.1 (reads n) (same n)
  intro a ε e
  filter_upwards [(order_iff k b no).mpr a _ e] with n c
  exact c.refine (w n) (reads n) (same n)

theorem masked_order_iff {U V : ℕ → Type} [∀ n, Fintype (U n)] [∀ n, Fintype (V n)]
    (α : ∀ n, Law (U n)) (β : ∀ n, Law (V n)) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ExactCodeOn ((μ.iid n).prod_fst ((α n).prod (β n)))
        (masked (words n x)) K (k n) (singleRate μ x + ε)) ↔
      Dominated μ x K (singleRate μ x) ∧
        Tendsto (fun n => (k n : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
  refined_order_iff k b no (fun _ _ _ _ e => congrArg Prod.fst e)
    (fun _ => (info_masked _ _ _ _).le) (fun _ => masked_gain _ _ _ _)

end Rati.Condensation.TwoReader.Experiment

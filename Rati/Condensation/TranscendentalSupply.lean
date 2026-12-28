/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.DropBit

/-!
# When an extra independent bit buys no additional tags

A bias transcendental over the field of source probabilities
gives no new successes for any two or more inspections. Even the
shortest successful lengths stay unchanged.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Marginal Marginal.Arithmetic Function
variable {E D : Type} [Fintype E] [Fintype D] {σ : Law E} {κ : Law D} {τ : Law Bool}
    {n r : ℕ} {F : IntermediateField ℚ ℝ}

/-- In the presence of algebraic tag probabilities, specialization
works at every order, even one. -/
theorem supplies_drop_bit (m : ∀ e, σ.p e ∈ F) (t : Transcendental F (τ.p true))
    (a : ∀ d, IsAlgebraic F (κ.p d)) :
    Supplies (σ.prod τ) κ n r ↔ Supplies σ κ n r := by
  refine ⟨?_,fun h => h.of_factor (σ.prod_fst τ)⟩
  rintro ⟨f,h⟩
  refine ⟨f ∘ fill,?_⟩
  intro k j l b z
  let g := Prod.map (Prod.fst : E × Bool → E) (id : D → D)
  let v := (word k g) ∘ (view j ∘ (fun w i => (w i,f w i)))
  have w : ((σ.prod τ).iid n).mass v z = ((σ.prod κ).iid k).p z :=
    ((h l b).map (word k g) z).trans ((((σ.prod_fst τ).prod_right κ).iid k) z)
  have p : IsAlgebraic F (((σ.prod τ).iid n).mass v z) := by
    rw [w,iid_apply,← mem_algebraicClosure_iff]
    refine (algebraicClosure F ℝ).prod_mem fun i _ => ?_
    rw [Law.prod_apply,mem_algebraicClosure_iff]
    exact (isAlgebraic_algebraMap (A := ℝ) (⟨_,m (z i).1⟩ : F)).mul (a (z i).2)
  exact (specialize_mass m t v z p).trans (w.trans (((σ.prod κ).iid k).push_id z).symm)

/-- Two inspections force algebraicity. The auxiliary bit can be
removed with no change in the length or the inspection order. -/
theorem supplies_transcendental_iff (m : ∀ e, σ.p e ∈ F) (t : Transcendental F (τ.p true))
    (l : 0 < n) (b : 2 ≤ r) : Supplies (σ.prod τ) κ n r ↔ Supplies σ κ n r :=
  ⟨fun h => (supplies_drop_bit m t (fun d => (h.algebraic l b d).tower_top F)).mp h,
    fun h => h.of_factor (σ.prod_fst τ)⟩

/-- The exceptional set depends on the original source alone.
It works simultaneously for all lengths, orders and target laws. -/
theorem supplies_off_countable (σ : Law E) :
    ∃ S : Set ℝ, S.Countable ∧ ∀ τ : Law Bool, τ.p true ∉ S →
      ∀ (D : Type) [Fintype D] (κ : Law D) (n r : ℕ), 0 < n → 2 ≤ r →
        (Supplies (σ.prod τ) κ n r ↔ Supplies σ κ n r) := by
  let F := IntermediateField.adjoin ℚ (Set.range σ.p)
  have m (e) : σ.p e ∈ F := IntermediateField.subset_adjoin ℚ _ (Set.mem_range_self _)
  exact ⟨_,countable_exception σ.p,fun _ t _ _ _ _ _ => supplies_transcendental_iff m t⟩

/-- If the original weights are algebraic, every transcendental
bias lies outside the exceptional set. -/
theorem supplies_algebraic_iff (a : ∀ e, IsAlgebraic ℚ (σ.p e))
    (t : Transcendental ℚ (τ.p true)) (l : 0 < n) (b : 2 ≤ r) :
    Supplies (σ.prod τ) κ n r ↔ Supplies σ κ n r :=
  supplies_transcendental_iff (F := algebraicClosure ℚ ℝ)
    (fun e => mem_algebraicClosure_iff.mpr (a e)) (fun h => t (h.restrictScalars ℚ)) l b

end Rati.Condensation.TwoReader.Experiment

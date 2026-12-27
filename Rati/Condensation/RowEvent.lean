/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.FreeOrders
import Rati.Condensation.EventDegree
import Rati.Condensation.FactRows
import Rati.Condensation.IsolatedDraw

/-!
# Extract a deterministic event from an exact channel
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Function Marginal
variable {E J X D : Type} [Fintype E] [Fintype J] [Fintype D]
    {μ : Law E} {σ : Law J} {x : Bool → E → X} {j : E → J}
    {K : Channel E D ℝ} {n r : ℕ}

/-- Under literal zero cost, every row can be realized on
the remaining word independently of any r of its positions. -/
theorem ExactCode.row_draw (a : ExactCode μ x K (n + 1) (r + 1) 0)
    (u : μ.Push σ j) (read : ∀ i, FactorsThrough j (x i))
    (common : info μ x = μ.H j) (e : E) :
    ∃ f : (Fin n → J) → D, IsolatedRow σ (K e) r f := by
  have g := (direct_zero_iff.mp (direct_shared read common)).2.symm.trans
    (direct_zero_iff.mp (a.zero_direct (Nat.succ_pos _) (Nat.succ_pos _))).2
  obtain ⟨U, _, τ, f, rfl⟩ := shared_rule μ j g
  obtain ⟨o, h⟩ := (labelMap_iff (μ.prod_fst τ) u g read common
    (fun _ _ _ e => e) le_rfl).mp (exact_on_id.mpr a)
  refine ⟨fun w => o (prepend J n (w,j e)) 0,fun d => ?_⟩
  apply h.centered_head (x := j e) (y := d)
  change (μ.prod τ).mass (fun z => (j z.1, f (j z.1, z.2))) (j e, d) =
    _ * (μ.prod τ).mass (j ∘ Prod.fst) (j e)
  rw [shared_rule_joint u, (μ.prod_fst τ).mass, u, shared_rule_row, mul_comm]

/-- Under literal zero cost, every row entry can be realized on
the remaining word independently of any r of its positions. -/
theorem ExactCode.row_event (a : ExactCode μ x K (n + 1) (r + 1) 0)
    (u : μ.Push σ j) (read : ∀ i, FactorsThrough j (x i))
    (common : info μ x = μ.H j) (e : E) (d : D) :
    σ.IsolatedEvent n r (K e d) := by
  classical
  obtain ⟨f,h⟩ := a.row_draw u read common e
  refine ⟨fun w => decide (f w = d),?_⟩
  simpa only [hit,decide_eq_true_eq] using h d

/-- With no nontrivial row probabilities the direct test suffices
even for a full letter. -/
theorem full_of_no_split (b : directPrice μ x K = 0)
    (h : ¬∃ e d, K e d ∈ Ioo (0 : ℝ) 1) : ExactCode μ x K 1 1 0 := by
  classical
  obtain ⟨G, _, ρ, p, t, g, rfl⟩ := μ.realize_channel K
  have z : FactorsThrough t p := by
    intro v w e
    by_contra k
    have u := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {t v, t w})
      (fun d _ _ => (g.observe t (p v)).nonneg d)
    rw [Finset.sum_pair k, (g.observe t (p v)).sum_eq_one] at u
    exact h ⟨p v, t v, (observe_possible ..).mpr ⟨v, rfl, rfl⟩,
      lt_of_lt_of_le (lt_add_of_pos_right _ ((observe_possible ..).mpr ⟨w, e.symm, rfl⟩)) u⟩
  rw [direct_observe, price, (ρ.given_zero_iff _ _).mpr z, sub_zero] at b
  exact (exact_full_iff x g t zero_lt_one).mpr b.le

theorem ExactCode.no_split (a : ExactCode μ x K 1 1 0)
    (u : μ.Push σ j) (read : ∀ i, FactorsThrough j (x i))
    (common : info μ x = μ.H j) : ¬∃ e d, K e d ∈ Ioo (0 : ℝ) 1 := by
  rintro ⟨e,d,h⟩
  obtain ⟨f,c⟩ := a.row_event (n := 0) (r := 0) u read common e d
  have v := c.trivial (s := ∅) (by simp)
    (fun x y _ => by rw [Subsingleton.elim x y]) (fun _ => j e)
  split at v <;> linarith only [v,h.1,h.2]

/-- A code of price zero through a positive order either
already works on a whole letter or has a proper random split. -/
theorem ExactCode.split (a : ExactCode μ x K n r 0) (l : 0 < n) (i : 1 ≤ r)
    (no : ¬ ExactCode μ x K 1 1 0) : ∃ e d, K e d ∈ Ioo (0 : ℝ) 1 := by
  by_contra h
  exact no (full_of_no_split (a.zero_direct l i) h)

end Rati.Condensation.TwoReader.Experiment

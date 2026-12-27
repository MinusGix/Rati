/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.RowEvent
import Rati.Condensation.SupplyOrder

/-!
# One successful block gives all sufficiently long blocks
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Function Marginal Filter
variable {E J X D : Type} [Fintype E] [Fintype J] [Fintype D]
    {μ : Law E} {σ : Law J} {x : Bool → E → X} {j : E → J}
    {K : Channel E D ℝ} {n m r : ℕ}

/-- A single isolated draw for each row gives a complete code.
Only one representative of each shared letter is required. -/
theorem code_of_isolated_rows (u : μ.Push σ j) (read : ∀ i, FactorsThrough j (x i))
    (common : info μ x = μ.H j) (v : directPrice μ x K = 0)
    (h : ∀ e, ∃ f : (Fin m → J) → D, IsolatedRow σ (K e) r f)
    (b : Arrangement n m) : ExactCode μ x K n (r + 1) 0 := by
  have a := (direct_zero_iff.mp (direct_shared read common)).2.symm.trans
    (direct_zero_iff.mp v).2
  obtain ⟨U,_,τ,t,rfl⟩ := shared_rule μ j a
  choose z y using u.surjective
  choose f p using h
  refine exact_on_id.mp ((labelMap_iff (μ.prod_fst τ) u a read common
    (fun _ _ _ e => e) le_rfl).mpr ⟨_,spread_rows (g := f ∘ z)
      (q := fun i => (μ.prod_fst τ).observe (t ∘ Prod.map j id) (z i))
      (fun i => p (z i)) ?_ b⟩)
  intro i d
  change (μ.prod τ).mass (fun w => (j w.1,t (j w.1,w.2))) (i,d) = _
  rw [shared_rule_joint u,shared_rule_row,y]

/-- At positive order the whole finite-word question reduces to
a collection of isolated row draws on a shared alphabet. -/
theorem order_iff_rows (u : μ.Push σ j) (read : ∀ i, FactorsThrough j (x i))
    (common : info μ x = μ.H j) :
    (∃ n : ℕ, 0 < n ∧ ExactCode μ x K n (r + 1) 0) ↔ directPrice μ x K = 0 ∧
      ∃ m : ℕ, ∀ e, ∃ f : (Fin m → J) → D, IsolatedRow σ (K e) r f := by
  constructor
  · rintro ⟨n,l,a⟩
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero l.ne'
    exact ⟨a.zero_direct l (Nat.succ_pos _),m,a.row_draw u read common⟩
  rintro ⟨v,m,h⟩
  obtain ⟨b⟩ := Arrangement.large (le_refl ((2 * (m + 1))^2))
  exact ⟨_,by positivity,code_of_isolated_rows u read common v h b⟩

/-- No structural hypothesis is needed for extension in length.
A successful test supplies its own perfect common part. -/
theorem ExactCode.longer (a : ExactCode μ x K m r 0) (p : 0 < m) (k : 1 ≤ r)
    (l : (2 * m) ^ 2 ≤ n) : ExactCode μ x K n r 0 := by
  classical
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
  have v := a.zero_direct p k
  let t := part x Finset.univ
  let j := Set.rangeFactorization t
  obtain ⟨σ,u⟩ := μ.to_range t
  have read (i) : FactorsThrough j (x i) :=
    fun _ _ e => Subtype.ext (visible x _ (Finset.mem_univ i) e)
  have common : info μ x = μ.H j := (perfect_information (direct_zero_iff.mp v).1).trans
    (μ.H_congr (fun _ _ => ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩))
  obtain ⟨b⟩ := Arrangement.large l
  exact code_of_isolated_rows u read common v (a.row_draw u read common) b

theorem free_order_eventually_iff (k : 1 ≤ r) :
    (∀ᶠ n : ℕ in atTop, ExactCode μ x K n r 0) ↔
      ∃ n : ℕ, 0 < n ∧ ExactCode μ x K n r 0 := by
  refine ⟨fun h => ((eventually_gt_atTop 0).and h).exists, ?_⟩
  rintro ⟨m,p,a⟩
  exact (eventually_ge_atTop _).mono fun _ l => a.longer p k l

theorem free_orders_eventually_iff :
    FreeOrders (ExactCode μ x K) ↔ ∀ r : ℕ, ∀ᶠ n : ℕ in atTop, ExactCode μ x K n r 0 := by
  constructor
  · intro h r
    obtain ⟨n,s,l,k,a⟩ := h r
    exact ((free_order_eventually_iff (Nat.succ_pos r)).mpr
      ⟨n,l,a.mono le_rfl k⟩).mono fun _ b => b.mono le_rfl (Nat.le_succ r)
  intro h r
  obtain ⟨n,k,a⟩ := (free_order_eventually_iff (Nat.succ_pos r)).mp (h (r + 1))
  exact ⟨n,_,k,Nat.lt_succ_self r,a⟩

end Rati.Condensation.TwoReader.Experiment

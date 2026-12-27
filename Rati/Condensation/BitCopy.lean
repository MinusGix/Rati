/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.BitRules
import Rati.Condensation.CopyOrders

/-!
# Exact classification of bit biases for free copying
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Polynomial BitPoly Marginal
variable {σ : Law Bool} {Q : ℤ[X]} {n r : ℕ}

/-- A free pair of copies exists exactly at the interior real roots
of the integer polynomials passing the endpoint and derivative tests. -/
theorem bit_pair_iff (σ : Law Bool) :
    (∃ n : ℕ, 0 < n ∧ Supplies σ σ n 2) ↔
      ∃ Q : ℤ[X], Irreducible Q ∧ aeval (σ.p true) Q = 0 ∧ Passes Q := by
  constructor
  · rintro ⟨n,l,a⟩
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero l.ne'
    exact witness (a.isolated true)
  rintro ⟨Q,_,z,t⟩
  obtain ⟨n,f,h⟩ := t.isolated
  exact (supply_order_iff (r := 1)).mpr ⟨n,f,h σ z⟩

theorem bit_orders_iff (σ : Law Bool) :
    FreeOrders (ExactCode σ (fun _ => id) (withTag σ id σ)) ↔
      ∃ Q : ℤ[X], aeval (σ.p true) Q = 0 ∧ Passes Q := by
  rw [copy_orders_iff]
  constructor
  · intro h
    obtain ⟨Q,_,z,t⟩ := (bit_pair_iff σ).mp h
    exact ⟨Q,z,t⟩
  rintro ⟨Q,z,t⟩
  obtain ⟨n,f,h⟩ := t.isolated
  exact (supply_order_iff (r := 1)).mpr ⟨n,f,h σ z⟩

/-- Given the irreducible polynomial of the bias, just test it. -/
theorem bit_irreducible_iff (i : Irreducible Q) (z : aeval (σ.p true) Q = 0) :
    FreeOrders (ExactCode σ (fun _ => id) (withTag σ id σ)) ↔ Passes Q := by
  refine ⟨fun h => ?_,fun t => (bit_orders_iff σ).mpr ⟨Q,z,t⟩⟩
  obtain ⟨n,l,a⟩ := copy_orders_iff.mp h
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero l.ne'
  exact necessary (a.isolated true) i z

theorem failed_bit_iff (i : Irreducible Q) (z : aeval (σ.p true) Q = 0)
    (y : ¬ Passes Q) (l : 2 ≤ n) :
    ExactCode σ (fun _ => id) (withTag σ id σ) n r 0 ↔ r ≤ 1 := by
  refine ⟨fun h => le_of_not_gt (fun b => y ?_),
    fun h => (tag_iff.mpr (Supplies.one σ l)).mono le_rfl h⟩
  exact (bit_irreducible_iff i z).mp
    (copy_orders_iff.mpr ⟨n, by omega,(tag_iff.mp h).mono b⟩)

end Rati.Condensation.TwoReader.Experiment

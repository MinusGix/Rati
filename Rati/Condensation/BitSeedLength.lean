/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.TableSeeds
import Rati.Condensation.SeedLength
import Rati.Condensation.BitRepeatRows

/-!
# Optimal short seeds for arbitrary shared biases

The necessity bound tests the outputs alone. The matching order
of growth is attainable when an observer also sees an independently
chosen set of input positions.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Polynomial BitPoly Marginal
variable {D : Type} [Fintype D] {σ : Law Bool} {κ : Law D} {Q : ℤ[X]}

theorem tag_repeatable (h : Consensus.Bias Q (σ.p true))
    (a : FreeOrders (ExactCode σ (fun _ => id) (withTag σ id κ))) :
    ∀ d, RepeatValue Q (σ.p true) (κ.p d) := by
  intro d
  rw [repeat_value_iff h.irred h.root h.left]
  intro r
  obtain ⟨n,k,l,v,w⟩ := a r
  obtain ⟨_,f,g⟩ := (supply_order_iff (r := r)).mp ⟨n,l,(tag_iff.mp w).mono v⟩
  exact row_order_value h.irred h.root (f := f) (y := κ.p) g d

theorem bit_short_test (h : Consensus.Bias Q (σ.p true)) :
    ShortSeeds σ κ ↔ ∀ d, RepeatValue Q (σ.p true) (κ.p d) :=
  ⟨fun s => tag_repeatable h (short_fraction s).orders,Table.repeatable_short h⟩

theorem bit_short_iff :
    ShortSeeds σ κ ↔ FreeOrders (ExactCode σ (fun _ => id) (withTag σ id κ)) := by
  refine ⟨fun v => (short_fraction v).orders,fun a => ?_⟩
  by_cases w : ExactCode σ (fun _ => id) (withTag σ id κ) 1 1 0
  · exact short_of_full_tag w
  obtain ⟨Q,i,z,l,b⟩ := a.endpoints σ.push_id (fun _ _ _ e => e) (both_info σ) w
  have h : Consensus.Bias Q (σ.p true) := ⟨i,z,l,b,bit_inside _ _⟩
  exact (bit_short_test h).mpr (tag_repeatable h a)

/-- The minimum input length has order r log(en/r), uniformly from
two positions to the whole output word. -/
theorem sharp_bit_seed_length [Nontrivial D]
    (v : FreeOrders (ExactCode σ (fun _ => id) (withTag σ id κ))) :
    ∃ c A : ℝ, 0 < c ∧ 0 < A ∧ ∀ {n r : ℕ}, 2 ≤ r → r ≤ n →
      (∀ {m : ℕ} {f : (Fin m → Bool) → Fin n → D}, Tuples (σ.iid m) f κ id r →
        c * inspectionSize n r ≤ m) ∧
      (∃ m : ℕ, (m : ℝ) ≤ A * inspectionSize n r ∧
        ∃ f : (Fin m → Bool) → Fin n → D, SeparateTuples σ κ r r f) := by
  obtain ⟨c,x,u⟩ := seed_lower κ σ
  obtain ⟨A,y,t⟩ := bit_short_iff.mpr v
  exact ⟨c,A,x,y,fun {_ _} p a => ⟨fun {_ _} => u p a,t (by omega) a⟩⟩

end Rati.Condensation.TwoReader.Experiment

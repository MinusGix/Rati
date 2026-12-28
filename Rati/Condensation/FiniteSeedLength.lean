/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.SourceSeeds
import Rati.Condensation.SeedLength

/-!
# Sharp seed lengths for arbitrary finite laws

Even very sparse successes force the optimal seed order uniformly
in length and inspection order. The necessary bound tests just the
outputs. The construction also permits a separate inspection of
the inputs.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Law.Marginal.Arithmetic Marginal
variable {E D : Type} [Fintype E] [Fintype D] {σ : Law E} {κ : Law D}

theorem tag_isolated_iff :
    FreeOrders (ExactCode σ (fun _ => id) (withTag σ id κ)) ↔
      ∀ r, ∃ (n : ℕ) (f : (Fin n → E) → D), IsolatedDraw σ κ r f := by
  refine ⟨fun a r => ?_,fun a r => ?_⟩
  · obtain ⟨n,k,l,v,w⟩ := a r
    exact supply_order_iff.mp ⟨n,l,(tag_iff.mp w).mono v⟩
  obtain ⟨n,l,w⟩ := supply_order_iff.mpr (a r)
  exact ⟨n,_,l,Nat.lt_succ_self _,tag_iff.mpr w⟩

theorem short_seeds_test : ShortSeeds σ κ ↔ Admits σ κ := by
  refine ⟨fun a => Admits.of_isolated (tag_isolated_iff.mp (short_fraction a).orders),?_⟩
  rintro (l|⟨v,w,c⟩)
  · exact short_of_subsingleton
  exact v.short w c

theorem finite_short_iff :
    ShortSeeds σ κ ↔ FreeOrders (ExactCode σ (fun _ => id) (withTag σ id κ)) :=
  ⟨fun s => (short_fraction s).orders,
    fun a => short_seeds_test.mpr (Admits.of_isolated (tag_isolated_iff.mp a))⟩

theorem finite_tag_test :
    FreeFraction (ExactCode σ (fun _ => id) (withTag σ id κ)) ↔ Admits σ κ :=
  ⟨fun h => short_seeds_test.mp (finite_short_iff.mpr h.orders),
    fun h => short_fraction (short_seeds_test.mpr h)⟩

theorem sharp_finite_seed_length [Nontrivial D]
    (v : FreeOrders (ExactCode σ (fun _ => id) (withTag σ id κ))) :
    ∃ c A : ℝ, 0 < c ∧ 0 < A ∧ ∀ {n r : ℕ}, 2 ≤ r → r ≤ n →
      (∀ {m : ℕ} {f : (Fin m → E) → Fin n → D}, Tuples (σ.iid m) f κ id r →
        c * inspectionSize n r ≤ m) ∧
      (∃ m : ℕ, (m : ℝ) ≤ A * inspectionSize n r ∧
        ∃ f : (Fin m → E) → Fin n → D, SeparateTuples σ κ r r f) := by
  obtain ⟨c,x,u⟩ := seed_lower κ σ
  obtain ⟨A,y,t⟩ := finite_short_iff.mpr v
  exact ⟨c,A,x,y,fun {_ _} p a => ⟨fun {_ _} => u p a,t (by omega) a⟩⟩

end Rati.Condensation.TwoReader.Experiment

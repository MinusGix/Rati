/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveTraderBlock
import Rati.LogicalInduction.EffectiveSearch

/-!
# When computable traders suffice

A failed tail bound guarantees winning finite blocks starting at every
requested date. Dovetail all certificates for a block and take the first
success. Evaluation of the combined trader on date n needs only n + 1
such searches. The searches may be arbitrarily slow. This is a theorem
about total computability on a given history.
-/

namespace Rati.LogicalInduction.Universal.Effective

open Finset
open scoped Groups.Program

variable {Φ World : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {P : Market Φ ℚ} {T : Trader Φ ℚ} {allowed : ℕ → Set (Portfolio Φ ℚ)}
variable [Primcodable Φ]

open Computable in
theorem blockStart_computable {last : ℕ → ℕ → ℕ} (comp : Computable₂ last) :
    Computable (blockStart last) :=
  nat_rec Computable.id (const 0)
    (show Computable₂ (fun (_ : ℕ) (p : ℕ × ℕ) => last p.1 p.2 + 1) from
      succ.comp (comp.comp (fst.comp snd) (snd.comp snd)))

open Computable in
theorem splice_computable {u : ℕ → ℕ → Window Φ} (comp : Computable₂ u) :
    splice (fun i s => (u i s).1) (fun i s => run s (u i s)) ∈ schedules Φ := by
  let last (i s : ℕ) := (u i s).1
  have first := blockStart_computable (last := last) (fst.comp comp)
  let orders (i n : ℕ) := order (blockStart last i) (u i (blockStart last i)) n
  have alg : Computable₂ orders := order_prim.to_comp.comp
    ((first.comp fst).pair ((comp.comp fst (first.comp fst)).pair snd))
  exact diagonal_sum alg

theorem Searchable.exploiter (tests : Searchable W eval allowed P)
    (zero : ∀ n, 0 ∈ allowed n)
    (scale : ∀ n, ∀ q ∈ allowed n, ∀ c : ℚ, 0 ≤ c → c ≤ 1 → c • q ∈ allowed n)
    (failure : ¬ TailBound W eval allowed P) :
    ∃ T ∈ schedules Φ, (∀ n, T n ∈ allowed n) ∧ ExploitsStream W eval P T := by
  obtain ⟨u, comp, wins⟩ := choose_re
    (p := fun x : ℕ × ℕ => Wins W eval allowed P x.1 x.2) tests
    (fun x => exists_window zero scale failure x.1 x.2)
  exact ⟨_, splice_computable (u := fun i s => u (i, s)) comp, splice_exploits zero
    (fun i s => (wins (i, s)).1) (fun i s => (wins (i, s)).valid zero)
    (fun _ _ _ => outside) (fun i s => (wins (i, s)).risk) (fun i s => (wins (i, s)).2.2)⟩

/-- **Computable trader criterion.** Intermediate trader classes have
the same safe histories whenever passing blocks are enumerable. Menus
may be nonconvex. Only scaling a single permitted order down is needed. -/
theorem Searchable.iff_menu (tests : Searchable W eval allowed P)
    (zero : ∀ n, 0 ∈ allowed n)
    (scale : ∀ n, ∀ q ∈ allowed n, ∀ c : ℚ, 0 ≤ c → c ≤ 1 → c • q ∈ allowed n)
    {A : Set (Trader Φ ℚ)} (contains : schedules Φ ∩ {T | ∀ n, T n ∈ allowed n} ⊆ A)
    (permitted : A ⊆ {T | ∀ n, T n ∈ allowed n}) :
    IsLogicalInductorStream W eval A P ↔
      IsLogicalInductorStream W eval {T | ∀ n, T n ∈ allowed n} P := by
  refine ⟨fun safe => li_of_local_tail zero scale ?_ ?_, fun h T mem => h T (permitted mem)⟩
  · refine finiteUpside_of_one_day (P := P) fun n q hq =>
      safe _ (contains ⟨one_day n q, ?_⟩)
    intro t
    by_cases eq : t = n
    · subst t
      simpa using hq
    simpa [eq] using zero t
  by_contra failure
  obtain ⟨T, eff, ok, profit⟩ := tests.exploiter zero scale failure
  exact safe T (contains ⟨eff, ok⟩) profit

theorem Searchable.iff_unrestricted (tests : Searchable W eval (fun _ => Set.univ) P)
    {A : Set (Trader Φ ℚ)} (contains : schedules Φ ⊆ A) :
    IsLogicalInductorStream W eval A P ↔ IsLogicalInductorStream W eval Set.univ P := by
  simpa using tests.iff_menu (fun _ => trivial) (fun _ _ _ _ _ _ => trivial)
    (A := A) (fun _ h => contains h.1) (fun _ _ _ => trivial)

end Rati.LogicalInduction.Universal.Effective

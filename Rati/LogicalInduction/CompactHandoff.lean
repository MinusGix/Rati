/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactHandoffReads
import Rati.LogicalInduction.CompactMarket
import Rati.LogicalInduction.EffectiveHandoffCeilingPaths
import Rati.LogicalInduction.EffectiveHandoffCeilingCost

/-!
# Finite menus isolate the cost of protecting more readers

All the deletion markets can be taken from a single product of
finite quote sets. The square root bound still holds. Every proposed
list of ceilings, even an unbounded one, is refuted at a fixed finite
list of trader-date-world triples on all markets in that product.
-/

namespace Rati.LogicalInduction.Compact

open Finset

open Universal.Effective.Corner
open Universal.Effective.Reader (UnitPrices)
open Handoff (Long Person run)
variable {h : ℕ → ℕ} {menu : ℕ × Claim → Finset ℚ} {P : Prices} {many : Long h}

namespace HandoffTest

def budget : Person → ℚ
  | .lead | .current => 8
  | .helper k => Handoff.Ceiling.feasibleUpper k

structure Menus (many : Long h) (menu : ℕ × Claim → Finset ℚ) : Prop where
  legal : ∀ P, Listed menu P → UnitPrices P
  skip : ∀ q, ∃ P, Listed menu P ∧ ∀ p : Person, p ≠ q → ∀ n w, w ∈ stream.atDay n →
    worldProfit P payout (run many p P) w n ≤ budget q

theorem fixed (many : Long h) : ∃ menu, Menus many menu := by
  classical
  obtain ⟨P, Q, legal, prices, plan, near⟩ := Handoff.Ceiling.paths many
  obtain ⟨L, l, left⟩ := Handoff.Principals.bound many false
  obtain ⟨R, r, right⟩ := Handoff.Principals.bound many true
  choose N follow using near
  let M (n : ℕ) (j : Claim) : Finset ℚ :=
    insert (L n j) (insert (R n j) (insert (Q n j)
      ((range (N n + 1)).image fun k => P k n j)))
  let cells := fun c : ℕ × Claim => M c.1 c.2
  refine ⟨cells, ?_, ?_⟩
  · intro A valid n j
    have mem : A n j ∈ M n j := valid n j
    simp only [M, mem_insert, mem_image] at mem
    rcases mem with eq | eq | eq | ⟨k, _, eq⟩
    · rw [eq]; exact l n j
    · rw [eq]; exact r n j
    · rw [eq]; exact legal n j
    rw [← eq]
    exact prices k n j
  intro q
  cases q with
  | lead => exact ⟨L, fun _ _ => mem_insert_self .., left⟩
  | current => exact ⟨R, fun _ _ => mem_insert_of_mem (mem_insert_self ..), right⟩
  | helper k =>
    refine ⟨P k, ?_, fun p other n w live => ?_⟩
    · intro n j
      apply mem_insert_of_mem
      apply mem_insert_of_mem
      rcases le_or_gt k (N n) with early | late
      · exact mem_insert_of_mem (mem_image.mpr ⟨k, mem_range.mpr (Nat.lt_succ_of_le early), rfl⟩)
      rw [follow n k late]
      exact mem_insert_self ..
    exact Handoff.Ceiling.Plan.profit (prices k) (plan k) (Handoff.Ceiling.height_pos k)
      (Handoff.Ceiling.height_size k) other live

theorem Menus.proper (m : Menus many menu) (S : Set Person) (ne : S ≠ Set.univ) :
    ∃ (P : Prices) (B : ℚ), Listed menu P ∧ ∀ p ∈ S, ∀ n w, w ∈ stream.atDay n →
      worldProfit P payout (run many p P) w n ≤ B := by
  obtain ⟨q, out⟩ := not_forall.mp (mt Set.eq_univ_of_forall ne)
  obtain ⟨P, ok, safe⟩ := m.skip q
  exact ⟨P, budget q, ok, fun p hp => safe p fun eq => out (eq ▸ hp)⟩

theorem Menus.reject (m : Menus many menu) (b : Person → ℚ) :
    ∃ S : Finset (Spot Person State), ∀ P, Listed menu P → ∃ q ∈ S,
      q.2.2 ∈ stream.atDay q.2.1 ∧
        b q.1 < worldProfit P payout (run many q.1 P) q.2.2 q.2.1 := by
  apply market_escape (T := run many) (handoff_reads many)
  rintro ⟨P, listed, safe⟩
  obtain ⟨p, gain⟩ := Handoff.winner many (m.legal P listed)
  exact protects_iff.mp safe p gain

end HandoffTest

end Rati.LogicalInduction.Compact

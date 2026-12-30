/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactMarket
import Rati.LogicalInduction.EffectiveReaderPublish

/-!
# Denominator budgets for rational markets

One height limit may be chosen per quote. It need not be computable
or uniform over days or claims. The finite trials only have to obey
the limits at the finitely many cells being tested.
-/

namespace Rati.LogicalInduction.Compact

open Finset

open Universal.Effective.Reader (UnitPrices)

variable {Φ World I : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {T : I → Market Φ ℚ → Trader Φ ℚ} {P : Market Φ ℚ} {q : ℚ} {d : ℕ}

def grid (d : ℕ) : Finset ℚ := (range d).biUnion fun k =>
  (range (k+2)).image fun (a : ℕ) => (a : ℚ) / ((k+1 : ℕ) : ℚ)

theorem mem_grid : q ∈ grid d ↔ 0 ≤ q ∧ q ≤ 1 ∧ q.den ≤ d := by
  constructor
  · intro mem
    obtain ⟨k, hk, rest⟩ := mem_biUnion.mp mem
    obtain ⟨a, ha, rfl⟩ := mem_image.mp rest
    have pos : 0 < ((k + 1 : ℕ) : ℚ) := by positivity
    have h := Int.natCast_dvd_natCast.mp (Rat.den_dvd (a : ℤ) ((k+1 : ℕ) : ℤ))
    rw [Rat.divInt_eq_div, Int.cast_natCast, Int.cast_natCast] at h
    refine ⟨div_nonneg (Nat.cast_nonneg _) pos.le, (div_le_one pos).mpr ?_,
      (Nat.le_of_dvd (Nat.succ_pos k) h).trans (mem_range.mp hk)⟩
    exact Nat.cast_le.mpr (Nat.le_of_lt_succ (mem_range.mp ha))
  rintro ⟨nn, le, cap⟩
  have den := q.den_pos
  have top : q.num ≤ (q.den : ℤ) := by simpa using (Rat.le_iff q 1).mp le
  have num := Rat.num_nonneg.mpr nn
  have eq := Int.toNat_of_nonneg num
  refine mem_biUnion.mpr ⟨q.den - 1, mem_range.mpr (by omega),
    mem_image.mpr ⟨q.num.toNat, mem_range.mpr (by omega), ?_⟩⟩
  rw [Nat.sub_add_cancel den, ← Int.cast_natCast, eq, Rat.num_div_den]

theorem listed_grid {h : ℕ × Φ → ℕ} :
    Listed (fun c => grid (h c)) P ↔ UnitPrices P ∧ ∀ n j, (P n j).den ≤ h (n, j) := by
  constructor
  · intro ok
    have tests := fun n j => mem_grid.mp (ok n j)
    exact ⟨fun n j => ⟨(tests n j).1, (tests n j).2.1⟩, fun n j => (tests n j).2.2⟩
  rintro ⟨prices, cap⟩ n j
  exact mem_grid.mpr ⟨(prices n j).1, (prices n j).2, cap n j⟩

theorem unit_iff (read : LocalOrders T) :
    (∃ P, UnitPrices P ∧ Protects W eval T P) ↔
    ∃ (h : ℕ × Φ → ℕ) (b : I → ℚ) (d : I → ℚ → ℕ),
      Trials (fun c => grid (h c)) (ledger W eval T) b (byDate d) := by
  constructor
  · rintro ⟨P, prices, safe⟩
    exact ⟨fun c => (P c.1 c.2).den, (market_deadlines_iff read).mp
      ⟨P, listed_grid.mpr ⟨prices, fun _ _ => le_rfl⟩, safe⟩⟩
  rintro ⟨h, data⟩
  obtain ⟨P, ok, safe⟩ := (market_deadlines_iff read).mpr data
  exact ⟨P, (listed_grid.mp ok).1, safe⟩

theorem unit_funded_iff (read : LocalOrders T)
    (floor : ∀ P, UnitPrices P → ∀ i, BoundedBelowStream W eval P (T i P)) :
    (∃ P, UnitPrices P ∧ Protects W eval T P) ↔
    ∃ (h : ℕ × Φ → ℕ) (b : I → ℚ),
      FiniteChecks (fun c => grid (h c)) (ledger W eval T) b := by
  have eq (h : ℕ × Φ → ℕ) := market_funded_iff (menu := fun c => grid (h c)) read
    (fun P legal => floor P (listed_grid.mp legal).1)
  constructor
  · rintro ⟨P, prices, safe⟩
    exact ⟨fun c => (P c.1 c.2).den, (eq _).mp
      ⟨P, listed_grid.mpr ⟨prices, fun _ _ => le_rfl⟩, safe⟩⟩
  rintro ⟨h, data⟩
  obtain ⟨P, ok, safe⟩ := (eq h).mpr data
  exact ⟨P, (listed_grid.mp ok).1, safe⟩

end Rati.LogicalInduction.Compact

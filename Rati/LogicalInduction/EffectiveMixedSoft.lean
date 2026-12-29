/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveMixed

/-!
# Pricing a day when one reader is blind

Hold the other reader's observed price at a half. This fixes both firms'
tables while allowing every quoted quantity to vary continuously with
the prices. Apply the single-day market maker to a portfolio that removes
the total position using the pinned leg. Its profit compares the two
firms' joint mean gain with any unit test of the remaining positions.
-/

namespace Rati.LogicalInduction.Universal.Effective.Corner.Mixed

open Existence Adaptive Reader Finset

variable {h : ℕ → ℕ} {n : ℕ} {P : Prices} {pin : Bool} {ε : ℚ}

private abbrev Row := Claim → ℚ
private abbrev Position := Portfolio Claim ℚ

/-- Relative prices represented on the unit cube with coordinate `t` fixed at a half. -/
private def slice (t : Claim) (z : Row) : Row :=
  (1 / 2 + z t / 4) • payout all - (1 / 4 : ℚ) • z

private theorem quote (t : Claim) (z : Row) (j : Claim) :
    slice t z j = 1 / 2 + (z t - z j) / 4 := by
  simp [slice, top]
  ring

private theorem legal (t : Claim) {z : Row} (hz : UnitRow z) : UnitRow (slice t z) := by
  intro j
  rw [quote]
  constructor <;> linarith only [(hz t).1, (hz t).2, (hz j).1, (hz j).2]

private theorem stationary (P : Prices) (n : ℕ) (m : Team h) (side pin : Bool)
    (fixed : side = pin ∨ ∀ i, Blind (m i) n) :
    ∃ e : ℕ → ExprStrategy Claim ℚ, ∀ V, UnitRow V → V (leg pin n) = 1/2 →
      book side m (spliceMarket P n V) n = tradingFirmDay projection e P n V := by
  rcases fixed with rfl | blind
  · refine ⟨Calendar.Menu.table side m P n (1/2), fun V _ eq => ?_⟩
    rw [book, Calendar.Menu.formula, eq]
  refine ⟨Calendar.Menu.table side m P n 0, fun V ok _ => ?_⟩
  rw [book, Calendar.Menu.formula]
  apply Replay.firm
  intro i _ d _
  by_cases eq : d = n
  · subst d
    simp only [Calendar.Menu.table, Calendar.Menu.orders]
    exact blind i _ _ (ok _).1 (ok _).2
  simp only [Calendar.Menu.table, Calendar.Menu.orders, ite_eq_right eq]

private structure Controlled (S : Finset Claim) (F : Row → Position) : Prop where
  support : ∀ z, UnitRow z → (F z).support ⊆ S
  lip : ∃ L : ℚ, 0 ≤ L ∧ ∀ x y, UnitRow x → UnitRow y → ∀ δ : ℚ, 0 ≤ δ →
    (∀ j ∈ S, |x j - y j| ≤ δ) → ∀ j ∈ S, |F x j - F y j| ≤ L * δ

variable {S : Finset Claim} {t : Claim} {F G : Row → Position}

private theorem control_book (prices : UnitPrices P) (m : Team h) (side pin : Bool)
    (fixed : side = pin ∨ ∀ i, Blind (m i) n) :
    ∃ D : Finset Claim, ∀ S : Finset Claim, D ⊆ S → leg pin n ∈ S →
      Controlled S (fun z => book side m (spliceMarket P n (slice (leg pin n) z)) n) := by
  obtain ⟨e, same⟩ := stationary P n m side pin fixed
  refine ⟨tradingFirmClaims e n, fun S sub mem => ?_⟩
  let t := leg pin n
  have eq (z : Row) (ok : UnitRow z) :
      book side m (spliceMarket P n (slice t z)) n =
        tradingFirmDay projection e P n (slice t z) :=
    same _ (legal t ok) (by simp [quote, t])
  obtain ⟨L, pos, lip⟩ := tradingFirmDay_lipschitz projection unit e P prices n
  refine ⟨fun z hz => ?_, L, pos, fun x y hx hy δ nn close j _ => ?_⟩
  · rw [eq z hz]
    exact (tradingFirmDay_support_subset ..).trans sub
  rw [eq x hx, eq y hy]
  by_cases active : j ∈ tradingFirmClaims e n
  · apply lip _ _ (legal t hx) (legal t hy) δ nn _ j active
    intro i hi
    rw [quote, quote, abs_le]
    have anchor := abs_le.mp (close t mem)
    have here := abs_le.mp (close i (sub hi))
    constructor <;> linarith only [anchor.1, anchor.2, here.1, here.2, nn]
  have zero (V) : tradingFirmDay projection e P n V j = 0 :=
    Finsupp.notMem_support_iff.mp fun mem =>
      active (tradingFirmDay_support_subset projection e P n V mem)
  rw [zero, zero, sub_self, abs_zero]
  exact mul_nonneg pos nn

private theorem Controlled.add (a : Controlled S F) (b : Controlled S G) :
    Controlled S (fun z => F z + G z) := by
  obtain ⟨L, hl, left⟩ := a.lip
  obtain ⟨R, hr, right⟩ := b.lip
  refine ⟨fun z hz => Finsupp.support_add.trans
    (union_subset (a.support z hz) (b.support z hz)), L + R, add_nonneg hl hr,
    fun x y hx hy δ nn close j mem => ?_⟩
  rw [Finsupp.add_apply, Finsupp.add_apply, add_sub_add_comm, add_mul]
  exact (abs_add_le ..).trans (add_le_add (left x y hx hy δ nn close j mem)
    (right x y hx hy δ nn close j mem))

private noncomputable def hedge (t : Claim) (q : Position) : Position :=
  Finsupp.single t (value (payout all) q) - q

private theorem sum_top {q : Position} (small : q.support ⊆ S) :
    value (payout all) q = ∑ j ∈ S, q j := by
  unfold value
  rw [q.sum_of_support_subset small (fun j c => c * payout all j) (fun _ _ => zero_mul _)]
  simp [top]

private theorem Controlled.adjust (a : Controlled S F) (ht : t ∈ S) :
    Controlled S (fun z => hedge t (F z)) := by
  obtain ⟨L, pos, lip⟩ := a.lip
  refine ⟨fun z hz => Finsupp.support_sub.trans (union_subset
    (Finsupp.support_single_subset.trans (singleton_subset_iff.mpr ht)) (a.support z hz)),
    S.card * L + L, by positivity, fun x y hx hy δ nn close j mem => ?_⟩
  have bound : |value (payout all) (F x) - value (payout all) (F y)| ≤ S.card * (L * δ) := by
    rw [sum_top (a.support x hx), sum_top (a.support y hy), ← sum_sub_distrib]
    exact (abs_sum_le_sum_abs ..).trans ((sum_le_sum
      (lip x y hx hy δ nn close)).trans_eq (by simp))
  rw [hedge, hedge, Finsupp.sub_apply, Finsupp.sub_apply, sub_sub_sub_comm, add_mul, mul_assoc]
  refine (abs_sub ..).trans (add_le_add ?_ (lip x y hx hy δ nn close j mem))
  rw [Finsupp.single_apply, Finsupp.single_apply]
  split
  · exact bound
  rw [sub_self, abs_zero]
  positivity

private theorem Controlled.clear (a : Controlled S F) (fine : 0 < ε) :
    ∃ x, UnitRow x ∧ ∀ z, UnitRow z → value z (F x) - value x (F x) ≤ ε := by
  obtain ⟨L, pos, lip⟩ := a.lip
  let B := L + ∑ i ∈ S, |F 0 i|
  have bound (x : Row) (hx : UnitRow x) (j : Claim) (mem : j ∈ S) : |F x j| ≤ B := by
    have close (i : Claim) (_ : i ∈ S) : |x i - (0 : Row) i| ≤ 1 := by
      simpa [abs_of_nonneg (hx i).1] using (hx i).2
    have le := lip x 0 hx (fun _ => ⟨le_rfl, zero_le_one⟩) 1 zero_le_one close j mem
    rw [mul_one] at le
    have tri := abs_add_le (F x j - F 0 j) (F 0 j)
    rw [sub_add_cancel] at tri
    exact tri.trans (add_le_add le (single_le_sum (f := fun i => |F 0 i|)
      (fun _ _ => abs_nonneg _) mem))
  obtain ⟨x, hx, cap⟩ := exists_marketMaker_day (id : Row → Row) S F B L pos
    a.support bound lip ε fine 0
  refine ⟨x, hx, fun z hz => ?_⟩
  simpa only [profit_value, id] using cap z hz

private theorem increment (l r : Team h) (P : Prices) (n : ℕ) :
    mean l r P (n + 1) - mean l r P n =
      value (payout all) (total l r P n) / 2 - value (P n) (total l r P n) := by
  have zero (q : Position) : value (payout none) q = 0 := by simp [value, payout, Spread.pay]
  simp only [mean, Balance.mean, start, sum_range_succ, dayProfit, profit_value, zero,
    total, value_add]
  ring

private theorem evaluate (t : Claim) (z : Row) (q : Position) :
    value z (hedge t q) = z t * value (payout all) q - value z q := by
  simp [hedge, sub_eq_add_neg, value_add, mul_comm]

/-- A unit row with the selected leg fixed at a half passes every test at once. -/
theorem soft_pinned (l r : Team h) (prices : UnitPrices P) (simple : Simple l r n pin)
    (fine : 0 < ε) : ∃ V, UnitRow V ∧ V (leg pin n) = 1 / 2 ∧
      Checks l r (spliceMarket P n V) n pin ε := by
  obtain ⟨A, left⟩ := control_book (n := n) prices l false pin (by
    cases pin
    · exact .inl rfl
    exact .inr simple)
  obtain ⟨B, right⟩ := control_book (n := n) prices r true pin (by
    cases pin
    · exact .inr simple
    exact .inl rfl)
  let t := leg pin n
  let S := insert t (A ∪ B)
  have mem : t ∈ S := mem_insert_self ..
  have subA : A ⊆ S := fun _ h => mem_insert_of_mem (mem_union_left _ h)
  have subB : B ⊆ S := fun _ h => mem_insert_of_mem (mem_union_right _ h)
  have smooth : Controlled S (fun x => total l r (spliceMarket P n (slice t x)) n) :=
    (left S subA mem).add (right S subB mem)
  obtain ⟨x, hx, cap⟩ := (smooth.adjust mem).clear (show 0 < 4 * ε by positivity)
  refine ⟨slice t x, legal t hx, by simp [quote, t], fun z hz => ?_⟩
  let q := total l r (spliceMarket P n (slice t x)) n
  have bound : value z (hedge t q) - value x (hedge t q) ≤ 4 * ε := cap z hz
  rw [evaluate, evaluate] at bound
  rw [increment, spliceMarket_self]
  change value (payout all) q / 2 - value (slice t x) q ≤
    ε + (value z q - z t * value (payout all) q) / 4
  rw [slice, value_sub_left, value_smul_left, value_smul_left]
  linarith only [bound]

/-- The row selection guarantee used to extend the market history. -/
theorem soft (l r : Team h) (prices : UnitPrices P) (simple : Simple l r n pin)
    (fine : 0 < ε) : ∃ V, UnitRow V ∧ Checks l r (spliceMarket P n V) n pin ε := by
  obtain ⟨V, ok, _, check⟩ := soft_pinned l r prices simple fine
  exact ⟨V, ok, check⟩

end Rati.LogicalInduction.Universal.Effective.Corner.Mixed

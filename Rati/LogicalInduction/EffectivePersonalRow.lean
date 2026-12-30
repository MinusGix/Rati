/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectivePersonal

/-!
# One price row for all active horizons

The spread for copy `j` grows by a factor of eight per extra day of
lookahead. Clipping keeps every quote in the unit interval. For a firm
with positive priority the spread is unclipped on its trading support.
Even a firm reading prices outside this support sees a uniform Lipschitz
bound in the other side's price at each fixed date and history.
-/

namespace Rati.LogicalInduction.Universal.Effective.Corner.Personal

open Existence Adaptive Reader Finset
open Horizon (scale scale_pos)

/-- At date `n` the horizon `n` covers all active trading supports. -/
def row (n : ℕ) (a b : ℚ) (j : Claim) : ℚ :=
  1 / 2 + a / 8 - min 1 ((a + b) * Horizon.weight n n j / scale n) / 8

variable {a b c : ℚ} {i n : ℕ} {P : Prices}

theorem row_unit (n : ℕ) (ha : Box a) (hb : Box b) :
    ∀ j, 0 ≤ row n a b j ∧ row n a b j ≤ 1 := by
  intro j
  have nn := div_nonneg (mul_nonneg (add_nonneg ha.1 hb.1) (Horizon.weight_unit n n j).1)
    (scale_pos n).le
  unfold row
  constructor <;> linarith only [ha.1, ha.2, le_min zero_le_one nn,
    min_le_left (1 : ℚ) ((a + b) * Horizon.weight n n j / scale n)]

private theorem rescale (le : i ≤ n) (j : Claim) (listed : ∀ k, j = some k → k ≤ n + i) :
    Horizon.weight n n j / scale n = Horizon.weight i n j / scale i := by
  rw [div_eq_div_iff (scale_pos _).ne' (scale_pos _).ne']
  cases j with
  | none => simp [Horizon.weight]
  | some j =>
    have bound := listed j rfl
    simp only [Horizon.weight]
    split
    · unfold scale
      rw [← pow_add, ← pow_add, show n + n - j + i = n + i - j + n by omega]
    simp

/-- Every active desk has exactly the same execution prices as in its
own fixed-horizon market at the rescaled parameters. -/
theorem row_value {n i : ℕ} {a b : ℚ} {T : Trader Claim ℚ}
    (le : i ≤ n) (ha : Box a) (hb : Box b) (small : a + b ≤ scale i / 8)
    (listed : Horizon.Listed i T) :
    value (row n a b) (T n) =
      value (Horizon.row i n (a / scale i) (b / scale i)) (T n) := by
  apply value_congr
  intro j hj
  have eq := rescale le j (by
    rintro k rfl
    exact le_of_not_gt fun lt => Finsupp.mem_support_iff.mp hj (listed n k lt))
  have pos := scale_pos i
  have cap : (a + b) * (Horizon.weight i n j / scale i) ≤ 1 := by
    rw [← mul_div_assoc, div_le_one pos]
    exact (mul_le_of_le_one_right (add_nonneg ha.1 hb.1)
      (Horizon.weight_unit i n j).2).trans (by linarith only [pos, small])
  rw [row, mul_div_assoc, eq, min_eq_right cap, Horizon.quote, Horizon.shift, Horizon.gap]
  field_simp

/-- Keep the first argument on the privately observed leg. -/
private def vary (s : Bool) (n : ℕ) (a b : ℚ) := if s then row n b a else row n a b

private theorem legal (s : Bool) (n : ℕ) (ha : Box a) (hb : Box b) :
    ∀ j, 0 ≤ vary s n a b j ∧ vary s n a b j ≤ 1 := by
  cases s
  · exact row_unit n ha hb
  exact row_unit n hb ha

private theorem observed (s : Bool) (n : ℕ) (ha : Box a) (hb : Box b) (hc : Box c) :
    vary s n a b (leg s n) = vary s n a c (leg s n) := by
  cases s
  · simp [vary, row, leg, Horizon.weight]
  have pos := scale_pos n
  simp only [vary, leg, row, Horizon.weight, ↓reduceIte, le_refl, Nat.add_sub_cancel,
    mul_div_cancel_right₀ _ pos.ne']
  rw [min_eq_right (show b + a ≤ 1 by linarith only [ha.2, hb.2]),
    min_eq_right (show c + a ≤ 1 by linarith only [ha.2, hc.2])]
  ring

private theorem near (s : Bool) (n : ℕ) (a b c : ℚ) (j : Claim) :
    |vary s n a b j - vary s n a c j| ≤ (1 + 1 / scale n) * |b - c| := by
  let z (t : ℚ) := (a + t) * Horizon.weight n n j / scale n
  have pos := scale_pos n
  have change : |min 1 (z b) - min 1 (z c)| ≤ 1 / scale n * |b - c| := by
    refine (abs_min_sub_min_le 1 (z b) 1 (z c)).trans ?_
    rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
    rw [show z b - z c = (b - c) * Horizon.weight n n j / scale n by unfold z; ring,
      abs_div, abs_mul, abs_of_pos pos, abs_of_nonneg (Horizon.weight_unit n n j).1,
      div_mul_eq_mul_div, one_mul]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg _)
      (Horizon.weight_unit n n j).2) pos.le
  have h := abs_le.mp change
  have t := abs_le.mp (le_refl |b - c|)
  unfold z at h
  cases s <;> simp only [vary, row, Bool.false_eq_true, ↓reduceIte, add_comm b a, add_comm c a] <;>
    rw [abs_le] <;> constructor <;> linarith only [h.1, h.2, t.1, t.2]

/-- Finiteness matters twice. The selected order must have a uniform
size bound as well as a uniform Lipschitz constant, because its priority
also varies in the other parameter. -/
private theorem menu_bound (e : ℚ → ℕ → ExprStrategy Claim ℚ)
    (prices : UnitPrices P) (n : ℕ)
    (finite : ∀ k ≤ n, ∀ d ≤ n, (Set.range fun a => (e a k).day d).Finite) :
    ∃ B : ℚ, 0 ≤ B ∧ ∀ x V, (∀ j, 0 ≤ V j ∧ V j ≤ 1) →
      ∀ j, |tradingFirmDay projection (e x) P n V j| ≤ B := by
  let table (x : ℚ) (p : Fin (n + 1) × Fin (n + 1)) := (e x p.1.val).day p.2.val
  have cells (p : Fin (n + 1) × Fin (n + 1)) : (Set.range fun x => table x p).Finite :=
    finite p.1.val (Nat.le_of_lt_succ p.1.isLt) p.2.val (Nat.le_of_lt_succ p.2.isLt)
  have tables : (Set.range table).Finite := by
    refine (Set.Finite.pi' cells).subset ?_
    rintro _ ⟨x, rfl⟩ p
    exact ⟨x, rfl⟩
  let rep := Function.invFun table
  choose K bound using fun x => tradingFirmDay_bounded projection (e x) P prices n
  obtain ⟨B, cap⟩ := (tables.image fun t => K (rep t)).bddAbove
  refine ⟨max 0 B, le_max_left .., fun x V ok j => ?_⟩
  have replay : Replay (e x) (e (rep (table x))) n := by
    intro k hk d hd
    have eq : table (rep (table x)) = table x := Function.invFun_eq ⟨x, rfl⟩
    exact congrFun eq.symm (⟨k, Nat.lt_succ_of_le hk⟩, ⟨d, Nat.lt_succ_of_le hd⟩)
  rw [replay.firm projection P V]
  by_cases active : j ∈ tradingFirmClaims (e (rep (table x))) n
  · refine (bound _ V ok _ active).trans (le_trans ?_ (le_max_right ..))
    exact cap ⟨table x, Set.mem_range_self x, rfl⟩
  have zero : tradingFirmDay projection (e (rep (table x))) P n V j = 0 :=
    Finsupp.notMem_support_iff.mp fun mem =>
      active (tradingFirmDay_support_subset projection _ P n V mem)
  rw [zero, abs_zero]
  exact le_max_left ..

private def active (i n : ℕ) : Finset Claim := insert none ((range (n + i + 1)).image some)

private theorem expand {T : Trader Claim ℚ} (listed : Horizon.Listed i T) (n : ℕ) :
    value (Horizon.weight i n) (T n) = ∑ j ∈ active i n, T n j * Horizon.weight i n j := by
  apply (T n).sum_of_support_subset _ (fun j q => q * Horizon.weight i n j) (fun _ _ => zero_mul _)
  rintro (_ | k) hk
  · exact mem_insert_self ..
  have le : k ≤ n + i := le_of_not_gt fun lt => Finsupp.mem_support_iff.mp hk (listed n k lt)
  exact mem_insert_of_mem (mem_image.mpr ⟨k, mem_range.mpr (Nat.lt_succ_of_le le), rfl⟩)

private theorem estimate (f : Claim → ℚ) (B : ℚ) (bound : ∀ j, |f j| ≤ B) (i n : ℕ) :
    |∑ j ∈ active i n, f j * Horizon.weight i n j| ≤ (active i n).card * B := by
  rw [← show ∑ _ ∈ active i n, B = (active i n).card * B by simp]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun j _ => ?_)
  rw [abs_mul, abs_of_nonneg (Horizon.weight_unit i n j).1]
  exact (mul_le_of_le_one_right (abs_nonneg _) (Horizon.weight_unit i n j).2).trans (bound j)

private theorem control (s : Bool) (m : Team i) (prices : UnitPrices P) (n : ℕ) :
    let x := fun a b =>
      Horizon.exposure i ((Calendar.Menu.desk s m).trade (spliceMarket P n (vary s n a b))) n
    Vertical x ∧ ∃ B : ℚ, 0 ≤ B ∧ ∀ a, Box a → ∀ b, Box b → |x a b| ≤ B := by
  let e := Calendar.Menu.table s m P n
  have finite : ∀ k ≤ n, ∀ d ≤ n, (Set.range fun x => (e x k).day d).Finite := by
    intro k _ d _
    refine ((m k).finite d (fun j => P j.val)).subset ?_
    rintro _ ⟨x, rfl⟩
    exact ⟨if d = n then x else Calendar.Menu.observe s P d, rfl⟩
  obtain ⟨B, bn, cap⟩ := menu_bound e prices n finite
  obtain ⟨L, ln, lip⟩ := menu_lipschitz projection unit e P prices n finite
  let D := Calendar.Menu.desk s m
  let Q := fun a b => spliceMarket P n (vary s n a b)
  have fixed (a b) : Horizon.carry i (D.trade (Q a b)) n = Horizon.carry i (D.trade P) n := by
    apply congrArg (value (Horizon.weight i n))
    apply sum_congr rfl
    intro k hk
    exact D.causal fun _ le => spliceMarket_eq_of_lt _ _ _ (le.trans_lt (mem_range.mp hk))
  have pos := scale_pos n
  let R := 1 + 1 / scale n
  have rn : 0 ≤ R := by unfold R; positivity
  constructor
  · refine ⟨(active i n).card * (L * R), by positivity, fun a ha b hb c hc => ?_⟩
    change |Horizon.exposure i (D.trade (Q a b)) n - Horizon.exposure i (D.trade (Q a c)) n| ≤ _
    rw [Horizon.exposure_eq, Horizon.exposure_eq, fixed, fixed, add_sub_add_left_eq_sub,
      expand (D.listed _), expand (D.listed _), ← sum_sub_distrib, mul_assoc, mul_assoc]
    simp only [← sub_mul]
    refine estimate (fun j => D.trade (Q a b) n j - D.trade (Q a c) n j) _ ?_ i n
    intro j
    unfold D Q
    rw [Calendar.Menu.formula, Calendar.Menu.formula, observed s n ha hb hc]
    exact lip _ _ _ (legal s n ha hb) (legal s n ha hc) _ (mul_nonneg rn (abs_nonneg _))
      (near s n a b c) j
  refine ⟨|Horizon.carry i (D.trade P) n| + (active i n).card * B,
    by positivity, fun a ha b hb => ?_⟩
  change |Horizon.exposure i (D.trade (Q a b)) n| ≤ _
  rw [Horizon.exposure_eq, fixed, expand (D.listed _)]
  refine (abs_add_le ..).trans (add_le_add le_rfl (estimate _ _ ?_ _ _))
  intro j
  unfold D Q
  rw [Calendar.Menu.formula]
  exact cap _ _ (legal s n ha hb) j

private theorem faded {x : ℚ → ℚ → ℚ} (i : ℕ) (vert : Vertical x)
    (bound : ∃ B : ℚ, 0 ≤ B ∧ ∀ a, Box a → ∀ b, Box b → |x a b| ≤ B) :
    Vertical (fun a b => weight i * fade i (a + b) * x a b) := by
  obtain ⟨B, bn, cap⟩ := bound
  obtain ⟨L, ln, lip⟩ := vert
  have pos := weight_pos i
  refine ⟨weight i * L + 8 * B, by positivity, fun a ha b hb c hc => ?_⟩
  let p (t : ℚ) := weight i * fade i (a + t)
  have upper : |p b| ≤ weight i := by
    rw [abs_of_nonneg (mul_nonneg pos.le (fade_box i (a + b)).1)]
    exact mul_le_of_le_one_right pos.le (fade_box i (a + b)).2
  have change : |p b - p c| ≤ 8 * |b - c| := by
    unfold p fade
    rw [← mul_sub, abs_mul, abs_of_pos pos]
    refine (mul_le_mul_of_nonneg_left (abs_clamp01_sub_le ..) pos.le).trans ?_
    rw [← abs_of_pos pos, ← abs_mul,
      show weight i * (2 - 16 * (a + b) / scale i - (2 - 16 * (a + c) / scale i)) =
        -(8 * (b - c)) by
          have := scale_pos i
          unfold weight
          field_simp
          ring,
      abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℚ) < 8)]
  calc
    |p b * x a b - p c * x a c| =
        |p b * (x a b - x a c) + (p b - p c) * x a c| := by congr 1; ring
    _ ≤ weight i * (L * |b - c|) + 8 * |b - c| * B := by
      refine (abs_add_le ..).trans ?_
      rw [abs_mul (p b) (x a b - x a c), abs_mul (p b - p c) (x a c)]
      exact add_le_add (mul_le_mul upper (lip a ha b hb c hc) (abs_nonneg _) pos.le)
        (mul_le_mul change (cap a ha c hc) (abs_nonneg _) (by positivity))
    _ = (weight i * L + 8 * B) * |b - c| := by ring

/-- A change of the other quote can affect both the priority and the
orders, even when the current row is read beyond the firm's horizon. -/
theorem vertical {i : ℕ} (s : Bool) (m : Team i) {P : Prices} (prices : UnitPrices P) (n : ℕ) :
    Vertical (fun a b => weight i * fade i (a + b) *
      Horizon.exposure i ((Calendar.Menu.desk s m).trade
        (spliceMarket P n (if s then row n b a else row n a b))) n) := by
  obtain ⟨vert, bound⟩ := control s m prices n
  exact faded i vert bound

end Rati.LogicalInduction.Universal.Effective.Corner.Personal

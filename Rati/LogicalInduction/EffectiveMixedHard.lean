/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveMixed

/-!
# Pricing a day with two active readers

The actual calendar limits the number of trade destinations. A separate
calendar sets the weights used in the market maker's accounts. Only the
first of these calendars enters the continuity estimate.

Divide each firm's marks by four and subtract one eighth of the combined
opening mean. The adjusted opening mean is zero. Clearing the adjusted
books therefore ensures that the original mean does not increase.
-/

namespace Rati.LogicalInduction.Universal.Effective.Corner.Mixed

open Existence Reader Finset

variable {h g : ℕ → ℕ} {K n : ℕ} {P Q : Prices}

namespace Hard

private def active (h : ℕ → ℕ) (n : ℕ) : Finset Claim :=
  insert none ((range (h n + 1)).image some)

private theorem expand {T : Trader Claim ℚ} (listed : Calendar.Listed h T)
    (z : Claim → ℚ) (n : ℕ) :
    value z (T n) = ∑ j ∈ active h n, T n j * z j := by
  apply (T n).sum_of_support_subset _ (fun j q => q * z j) (fun _ _ => zero_mul _)
  rintro (_ | i) hi
  · exact mem_insert_self ..
  have le : i ≤ h n := le_of_not_gt fun lt => Finsupp.mem_support_iff.mp hi (listed n i lt)
  exact mem_insert_of_mem (mem_image.mpr ⟨i, mem_range.mpr (Nat.lt_succ_of_le le), rfl⟩)

/-- One Lipschitz bound for every unit test, conditional on keeping the
observed price fixed. This uses the destinations of the actual orders. -/
theorem test_lip (s : Bool) (m : Team h) (prices : UnitPrices P) (n : ℕ) :
    ∃ L : ℚ, 0 ≤ L ∧ ∀ V W : Claim → ℚ, UnitRow V → UnitRow W → V (leg s n) = W (leg s n) →
      ∀ δ : ℚ, 0 ≤ δ → (∀ j, |V j - W j| ≤ δ) → ∀ z : Claim → ℚ, UnitRow z →
        |value z (book s m (spliceMarket P n V) n) -
          value z (book s m (spliceMarket P n W) n)| ≤ L * δ := by
  obtain ⟨L, nn, lip⟩ := menu_lipschitz projection unit (Calendar.Menu.table s m P n) P prices n
    (fun i _ d _ => ((m i).finite d (fun j => P j.val)).subset (by
      rintro _ ⟨x, rfl⟩
      exact ⟨if d = n then x else Calendar.Menu.observe s P d, rfl⟩))
  have listed (Q) : Calendar.Listed h (book s m Q) := (Calendar.Menu.desk s m).listed Q
  refine ⟨(active h n).card * L, by positivity,
    fun V W hv hw same δ pos near z hz => ?_⟩
  rw [expand (listed _), expand (listed _), ← sum_sub_distrib, mul_assoc]
  have eq : ∑ _j ∈ active h n, L * δ = (active h n).card * (L * δ) := by simp
  rw [← eq]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum ?_)
  intro j _
  rw [← sub_mul, abs_mul, abs_of_nonneg (hz j).1]
  refine (mul_le_of_le_one_right (abs_nonneg _) (hz j).2).trans ?_
  rw [book, book, Calendar.Menu.formula, Calendar.Menu.formula, same]
  exact lip _ V W hv hw _ pos near j

theorem past (s : Bool) (m : Team h) (agree : ∀ i < n, P i = Q i) :
    Calendar.carry g K (book s m P) n = Calendar.carry g K (book s m Q) n := by
  apply congrArg (value (Calendar.weight g K n))
  exact sum_congr rfl fun _ hi => (Calendar.Menu.desk s m).causal fun _ le =>
    agree _ (le.trans_lt (mem_range.mp hi))

def vary (g : ℕ → ℕ) (K n : ℕ) (s : Bool) (a b : ℚ) : Claim → ℚ :=
  if s then Calendar.row g K n b a else Calendar.row g K n a b

open Horizon (scale scale_pos scale_le shift gap)

private theorem change (g : ℕ → ℕ) (K n : ℕ) (s : Bool) (a b c : ℚ) (j : Claim) :
    |vary g K n s a b j - vary g K n s a c j| ≤ |b - c| := by
  let t := ((if s then scale (Calendar.level g K n n) else 0) - Calendar.weight g K n j) / 8
  have eq : vary g K n s a b j - vary g K n s a c j = t * (b - c) := by
    cases s <;> simp [vary, Calendar.quote, shift, gap, t] <;> ring
  have small : |t| ≤ 1 := by
    obtain ⟨lo, hi⟩ := Calendar.weight_unit g K n j
    unfold t
    split <;> rw [abs_le] <;> constructor <;>
      linarith [scale_pos (Calendar.level g K n n), scale_le (Calendar.level g K n n)]
  rw [eq, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) small

theorem vertical (g : ℕ → ℕ) (K n : ℕ) (s : Bool) (m : Team h) (prices : UnitPrices P) :
    Vertical (fun a b => Calendar.exposure g K (book s m (spliceMarket P n (vary g K n s a b))) n
      / 4) := by
  obtain ⟨L, nn, lip⟩ := test_lip s m prices n
  refine ⟨L / 4, by positivity, fun a ha b hb c hc => ?_⟩
  have legal (z : ℚ) (hz : Box z) : UnitRow (vary g K n s a z) := by
    cases s
    · exact Calendar.row_unit g K n ha hz
    exact Calendar.row_unit g K n hz ha
  have same : vary g K n s a b (leg s n) = vary g K n s a c (leg s n) := by
    cases s <;> simp [vary, leg, Calendar.reference, Calendar.current]
  have fixed (V) : Calendar.carry g K (book s m (spliceMarket P n V)) n =
      Calendar.carry g K (book s m P) n := past s m (fun _ lt => spliceMarket_eq_of_lt _ _ _ lt)
  rw [← sub_div, abs_div, Calendar.exposure_eq, Calendar.exposure_eq, fixed, fixed,
    add_sub_add_left_eq_sub, abs_of_pos (by norm_num : (0 : ℚ) < 4), div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right
    (lip _ _ (legal b hb) (legal c hc) same _ (abs_nonneg _) (change g K n s a b c)
      _ (Calendar.weight_unit g K n)) (by norm_num)

def adjust (B : ℚ) (u : Balance) : Balance :=
  ⟨u.bottom / 4 - B / 8, u.top / 4 - B / 8⟩

theorem adjust_funded {B : ℚ} {u : Balance} (budget : B ≤ 1) (solvent : u.funded) :
    (adjust B u).funded := by
  simp only [Balance.funded, adjust]
  constructor <;> linarith only [budget, solvent.1, solvent.2]

theorem adjusted_mean (B : ℚ) (u v : Balance) :
    (adjust B u).mean + (adjust B v).mean = (u.mean + v.mean - B) / 4 := by
  unfold Balance.mean adjust
  ring

theorem entry {B : ℚ} {T : Trader Claim ℚ} {a b : ℚ} (ok : Funded P T)
    (quote : P n = Calendar.row g K n a b) (ha : Box a) (hb : Box b) (budget : B ≤ 1)
    (low : -264 ≤ Calendar.carry g K T n) :
    Horizon.Entry (Calendar.level g K n n)
      (adjust B (start P T n)) (adjust B (start P T (n + 1))) a b
      (Calendar.exposure g K T n / 4) := by
  refine ⟨adjust_funded budget (ok.start_ok _), ?_, ?_⟩
  · have bound := Calendar.credit (h := g) (K := K) ok (le_refl n) (p := Calendar.weight g K n)
      (fun j => ⟨(Calendar.weight_unit g K n j).1, le_rfl⟩)
    unfold Calendar.exposure adjust
    linarith only [budget, bound]
  have zero : value (payout none) (T n) = 0 := by simp [value, payout, Spread.pay]
  obtain ⟨nn, le, _⟩ := Horizon.sizes (Calendar.level g K n n) ha hb
  rw [Calendar.exposure_eq]
  simp only [Balance.mean, adjust, start, sum_range_succ, dayProfit, profit_value,
    quote, Calendar.row, value_sub_left, value_smul_left, zero]
  linarith only [mul_le_mul_of_nonneg_left low (nn.trans le)]

theorem offer {B : ℚ} (s : Bool) (m : Team h) (prices : UnitPrices P) (budget : B ≤ 1)
    (low : -264 ≤ Calendar.carry g K (book s m P) n)
    (a : ℚ) (ha : Box a) (b : ℚ) (hb : Box b) :
    let Q := spliceMarket P n (Calendar.row g K n a b)
    Horizon.Entry (Calendar.level g K n n) (adjust B (start P (book s m P) n))
      (adjust B (start Q (book s m Q) (n + 1))) a b
      (Calendar.exposure g K (book s m Q) n / 4) := by
  intro Q
  have agree : ∀ i < n, Q i = P i := fun _ lt => spliceMarket_eq_of_lt _ _ _ lt
  have unit : UnitPrices Q := spliceMarket_01 prices (Calendar.row_unit g K n ha hb)
  have before : start Q (book s m Q) n = start P (book s m P) n :=
    (Calendar.Menu.desk s m).balances agree
  rw [← before]
  apply entry ((Calendar.Menu.desk s m).funded Q unit) (spliceMarket_self P n _) ha hb budget
  change -264 ≤ Calendar.carry g K (book s m Q) n
  rwa [past s m agree]

end Hard

/-- On a date when both prices may affect the order lists, preserve
the opening mean and bound the closing exposures of both firms.
The calendars `h` and `g` need not agree. -/
theorem hard (l r : Team h) (prices : UnitPrices P) (budget : mean l r P n ≤ 1)
    (cl : -264 ≤ Calendar.carry g K (book false l P) n)
    (cr : -264 ≤ Calendar.carry g K (book true r P) n) :
    ∃ V, UnitRow V ∧
      let Q := spliceMarket P n V
      mean l r Q (n + 1) ≤ mean l r P n ∧
        -2048 ≤ Calendar.exposure g K (book false l Q) n ∧
        -2048 ≤ Calendar.exposure g K (book true r Q) n := by
  let B := mean l r P n
  let Q (a b) := spliceMarket P n (Calendar.row g K n a b)
  let X (s : Bool) (m : Team h) (a b : ℚ) :=
    Calendar.exposure g K (book s m (Q a b)) n / 4
  let close (s : Bool) (m : Team h) (a b : ℚ) :=
    Hard.adjust B (start (Q a b) (book s m (Q a b)) (n + 1))
  have initial (s : Bool) (m : Team h) : (Hard.adjust B (start P (book s m P) n)).funded :=
    Hard.adjust_funded budget (((Calendar.Menu.desk s m).funded P prices).start_ok _)
  have start_le : (Hard.adjust B (start P (book false l P) n)).mean +
      (Hard.adjust B (start P (book true r P) n)).mean ≤ 0 := by
    rw [Hard.adjusted_mean]
    exact le_of_eq (by unfold B mean; ring)
  obtain ⟨a, ha, b, hb, gain, lo, hi⟩ := Horizon.clear
    (H := Calendar.level g K n n) (left := close false l) (right := close true r)
    (x := X false l) (y := X true r)
    (initial false l) (initial true r) start_le
    (Hard.offer false l prices budget cl) (Hard.offer true r prices budget cr)
    (Hard.vertical g K n false l prices) (Hard.vertical g K n true r prices)
  refine ⟨Calendar.row g K n a b, Calendar.row_unit g K n ha hb, ?_⟩
  change mean l r (Q a b) (n + 1) ≤ B ∧
    -2048 ≤ Calendar.exposure g K (book false l (Q a b)) n ∧
    -2048 ≤ Calendar.exposure g K (book true r (Q a b)) n
  simp only [close, Hard.adjusted_mean] at gain
  unfold X at lo hi
  exact ⟨by unfold mean; linarith only [gain], by linarith only [lo], by linarith only [hi]⟩

end Rati.LogicalInduction.Universal.Effective.Corner.Mixed

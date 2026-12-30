/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalDelayClosure
import Rati.LogicalInduction.UniversalChanges

/-!
# Safe prices of all delayed reports

Use the current rational approximation to the missing ratio on the
individual entries. This makes the finite sums of every active series
zero. Price every series at zero, including the noisy reports.
After reflecting an arbitrary possible world through this quote with
factor three, every active series still passes its truncation tests.
The normalized overnight changes also pass these tests.
-/

namespace Rati.LogicalInduction.Universal.Delayed

open Finset
open Rati.LogicalInduction.Universal.Dyadic (Claim)

noncomputable section

variable {i j n : ℕ} {w : Scenario} {p : Book → ℚ} {x : Claim} {y : Table}

def market (i : ℕ) : Book → ℚ
  | .inl (a, _) => mark i a
  | .inr _ => 0

theorem market_raw {t : Series} (active : t.1 ≤ i + 2) (n : ℕ) :
    raw (table (market i)) t.1 t.2 n = 0 := by
  apply sum_eq_zero
  intro j _
  have vanish (s : ℕ) (hs : s ≤ i+2) : signal (table (market i)) s j = 0 := by
    match s with
    | 0 | 1 => simp [signal, table, market]
    | k+2 => exact mark_match (Nat.le_of_add_le_add_right hs)
  simp [vanish t.1 active]

theorem raw_sub (p q : Book → ℚ) (x y : ℚ) (t : Series) (n : ℕ) :
    raw (table (x • p - y • q)) t.1 t.2 n =
      x * raw (table p) t.1 t.2 n - y * raw (table q) t.1 t.2 n := by
  unfold raw
  rw [mul_sum, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  split
  · match t.1 with
    | 0 | 1 | _+2 =>
      simp only [signal, table, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
  simp

theorem reflected (hw : w ∈ stream.atDay i) :
    Adherent i ((4/3 : ℚ) • market i - (1/3 : ℚ) • report w) := by
  constructor
  · constructor
    · intro a j
      change |4/3 * mark i a - 1/3 * w.entries a j| ≤ 1
      have h : |w.entries a j| ≤ 1 := (w.bounded.cut _).bound a j
      have m := abs_le.mp (mark_bound i a)
      exact abs_le.mpr (by constructor <;> linarith [(abs_le.mp h).1, (abs_le.mp h).2])
    intro j
    change 0 ≤ 4/3 * mark i 1 - 1/3 * w.entries 1 j
    rw [mark_one]
    have h : |w.entries 1 j| ≤ 1 := (w.bounded.cut _).bound 1 j
    linarith [(abs_le.mp h).2]
  · intro t
    change |4/3 * 0 - 1/3 * report w (.inr t)| ≤ 5
    rw [mul_zero, zero_sub, abs_neg, abs_mul, abs_of_pos (by norm_num : (0:ℚ) < 1/3)]
    linarith [report_bound hw (.inr t)]
  intro t active n
  rw [raw_sub _ _ _ _ t, market_raw active, table_report]
  have exact_series : report w (.inr t) = w.truth t := hw.2 t active
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, exact_series, market, mul_zero]
  have bound := abs_le.mp (truth_tail w t n)
  rw [abs_le]
  constructor <;> linarith [r_pos n]

theorem depth (i : ℕ) : Centered (stream.atDay i) report (market i) 3 := by
  rw [centered_floor_iff]
  intro q b low w hw
  have le := (reflected hw).respects q b low (live i)
  rw [value_sub_left, value_smul_left, value_smul_left] at le
  linarith

theorem normalized (i : ℕ) :
    Adherent i ((r i)⁻¹ • market (i+1) - (r i)⁻¹ • market i) := by
  constructor
  · constructor
    · intro a j
      change |(r i)⁻¹ * mark (i+1) a - (r i)⁻¹ * mark i a| ≤ 1
      rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr (r_pos _)), inv_mul_eq_div,
        div_le_iff₀ (r_pos _), one_mul]
      exact mark_step i a
    intro j
    change 0 ≤ (r i)⁻¹ * mark (i+1) 1 - (r i)⁻¹ * mark i 1
    rw [mark_one, mark_one, sub_self]
  · intro t
    simp [market]
  intro t active n
  rw [raw_sub _ _ _ _ t, market_raw active, market_raw (t := t) (by omega)]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, market, mul_zero, sub_zero, abs_zero]
  exact mul_nonneg (by norm_num) (r_pos _).le

theorem zero_report (i : ℕ) : Respects (stream.atDay i) report 0 := by
  have eq : report (exactWorld 0 zero_box 0) = 0 := by
    funext b
    rcases b with ⟨_, _⟩ | _
    · simp [report, Scenario.entries, cut, exactWorld]
    simp [report, exactWorld, raw]
  intro q b low _
  rw [← eq]
  exact low _ (possible _ _ _ _)

theorem step {q : Portfolio Book ℚ} (width : Spread (stream.atDay i) report q 1) :
    |tick market i q| ≤ r i := by
  have lim := ((normalized i).respects.within_one (zero_report i) (live i))
    q 1 zero_le_one width
  rw [value_zero_left, sub_zero, value_sub_left, value_smul_left, value_smul_left,
    ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr (r_pos _)), inv_mul_eq_div, mul_one,
    div_le_iff₀ (r_pos _), one_mul] at lim
  exact lim

theorem variation : VariationAt stream report market 0 2 := by
  intro n _ _ H width
  refine (sum_le_sum fun j hj => step (width j hj)).trans ?_
  rw [Nat.Ico_zero_eq_range]
  have eq : ∑ j ∈ range n, r j = 2 * ∑ j ∈ range n, r (j+1) := by
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    unfold r Dyadic.radius
    rw [pow_succ]
    ring
  rw [eq, mass]
  linarith [r_pos n]

theorem safe : IsLogicalInductorStream stream report Set.univ market :=
  unrestricted_iff.mpr ⟨fun i => (depth i).finiteUpside, ⟨0, 3, by norm_num,
    fun i _ => depth i⟩, 0, 2, variation⟩

end
end Rati.LogicalInduction.Universal.Delayed

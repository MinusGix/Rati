/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactScore
import Rati.LogicalInduction.CompactProfileSyntax
import Rati.LogicalInduction.EffectiveReaderPublish

/-!
# The squared error of a fresh claim is a profit

Buy the discount, multiplied by a fixed date weight. On the settled
outcome profit is exactly the weighted Brier loss. The only unresolved
claim subtracts the current order if false. Completing the square gives
a loss limit of one quarter even at arbitrary rational quotes.
-/

namespace Rati.LogicalInduction.Compact

open Finset

open Universal

namespace Score

open Profile OpenFrontier Effective
open Diagonal (orders discount mark)

variable {f g : ℕ → ℚ} {w : ℕ → ℕ → ℚ} {i j k m n : ℕ}
  {u v : Bits} {P Q : Path}

def error (P : Path) (n : ℕ) := discount P n ^ 2

def position (f : ℕ → ℚ) (P : Path) (n : ℕ) := f n * discount P n

def feature (f : ℕ → ℚ) (n : ℕ) : Syntax.Feature :=
  .mul (.const (f n)) ((ExpressibleFeature.const 1).sub (.price n n))

theorem legal (f : ℕ → ℚ) : Syntax.Legal (feature f) := by
  intro n
  simp [feature, ExpressibleFeature.rank]

def program (f : ℕ → ℚ) := Syntax.code (legal f)

noncomputable def trader (f : ℕ → ℚ) : Strategy := (program f).toTrader

theorem trader_eq (f : ℕ → ℚ) (P : Path) : trader f P = orders (position f P) := by
  rw [trader, program, Syntax.code_eq]
  exact congrArg orders (funext fun n => by
    simp [feature, ExpressibleFeature.eval, position, discount])

theorem error_unit (valid : Reader.UnitPrices P) : UnitRange (error P) := by
  intro n
  have p := valid n n
  exact ⟨sq_nonneg _, pow_le_one₀ (sub_nonneg.mpr p.2) (sub_le_self 1 p.1)⟩

theorem volume (unit : UnitRange f) (valid : Reader.UnitPrices P) : UnitRange (position f P) := by
  intro n
  have p := valid n n
  exact ⟨mul_nonneg (unit n).1 (sub_nonneg.mpr p.2),
    (mul_le_of_le_one_right (unit n).1 (sub_le_self 1 p.1)).trans (unit n).2⟩

def total (f : ℕ → ℚ) (P : Path) (n : ℕ) := ∑ t ∈ range n, f t * error P t

theorem settled (f : ℕ → ℚ) (P : Path) (n : ℕ) :
    mark (discount P) (position f P) n = total f P n := by
  simp only [mark, position, total, error, sq, mul_assoc]

theorem nonneg (unit : UnitRange f) (P : Path) (n : ℕ) : 0 ≤ total f P n :=
  sum_nonneg fun _ _ => mul_nonneg (unit _).1 (sq_nonneg _)

theorem next (f : ℕ → ℚ) (P : Path) (n : ℕ) :
    total f P (n + 1) = total f P n + f n * error P n := sum_range_succ _ _

theorem low (unit : UnitRange f) (P : Path) (n : ℕ) :
    -(1 / 4) ≤ total f P (n + 1) - position f P n := by
  rw [next, position, error]
  have sq := mul_nonneg (unit n).1 (sq_nonneg (discount P n - 1 / 2))
  linarith only [sq, (unit n).2, nonneg unit P n]

theorem high (unit : UnitRange f) (P : Path) (n : ℕ) :
    total f P (n + 1) - position f P n ≤ 2 * total f P (n + 1) + 1 / 4 := by
  rw [next, position, error]
  have sq := mul_nonneg (unit n).1 (sq_nonneg (discount P n + 1 / 2))
  linarith only [sq, (unit n).2, nonneg unit P n]

theorem floor (unit : UnitRange f) (P : Path) (n : ℕ) (v : Bits) (hv : v ∈ bits.atDay n) :
    -(1 / 4) ≤ worldProfit P bitPayoff (trader f P) v n := by
  rw [trader_eq, Diagonal.profit P _ n hv, settled]
  split
  · exact le_trans (by norm_num) (nonneg unit _ _)
  exact low unit _ _

theorem safe (unit : UnitRange f) (P : Path) :
    ¬ ExploitsStream bits bitPayoff P (trader f P) ↔ Pass f (error P) := by
  constructor
  · intro no
    have cap : ¬ UnboundedAboveStream bits bitPayoff P (trader f P) :=
      fun win => no ⟨⟨1 / 4, floor unit P⟩, win⟩
    unfold UnboundedAboveStream at cap
    push Not at cap
    obtain ⟨B, bound⟩ := cap
    rw [trader_eq] at bound
    refine ⟨fun n => mul_nonneg (unit n).1 (sq_nonneg _), max B 0, fun n => ?_⟩
    cases n with
    | zero => simp
    | succ n =>
      have le := ((Diagonal.marks_iff P (position f P) (· ≤ B)).mp bound n).1
      rw [settled] at le
      exact le.trans (le_max_left ..)
  rintro ⟨_, B, cap⟩ win
  obtain ⟨n, v, hv, over⟩ := win.2 (max B (2 * B + 1 / 4))
  rw [trader_eq, Diagonal.profit P _ n hv, settled] at over
  have le : total f P (n + 1) ≤ B := cap _
  apply over.not_ge
  split
  · exact le.trans (le_max_left ..)
  exact (high unit _ _).trans ((show 2 * total f P (n + 1) + 1 / 4 ≤ 2 * B + 1 / 4 by
    linarith only [le]).trans (le_max_right ..))

theorem family (h : Weights w) (P : Path) :
    Protects bits bitPayoff (fun i => trader (w i)) P ↔ PassAll w (error P) :=
  protects_iff.trans (forall_congr' fun i => safe (h i) P)

end Score

end Rati.LogicalInduction.Compact

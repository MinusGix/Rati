/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveMixed
import Rati.LogicalInduction.EffectiveSpreadDigit
import Rati.LogicalInduction.EffectiveSpreadLocal

/-!
# Private binary digits on a calendar of advance orders

Scaling every quote toward the all-zero world makes every sufficiently
shallow digit false. Each reader can be compiled to a two-choice menu on
the original quotes, with the same listed claims. On shallow dates the
menu uses just one choice. The market can then be scaled back to the
prices seen by the readers without losing safety.
-/

namespace Rati.LogicalInduction.Universal.Effective.Corner.Mixed

open Adaptive Reader

/-- A private bit selects one of two policies. Only traded claims
are subject to the listing calendar. -/
structure Bits (h : ℕ → ℕ) where
  choose : Bool → Policy Claim
  listed : ∀ z n hist j, h n < j → some j ∉ ((choose z).day n hist).tradedClaims

variable {h a b : ℕ → ℕ} {M : ℕ}

noncomputable def Bits.run (r : Bits h) (a : ℕ → ℕ) (s : Bool) (P : Prices) :
    Trader Claim ℚ :=
  fun n => (r.choose (digit (a n) (P n (leg s n)))).toTrader P n

def Protects (h a b : ℕ → ℕ) : Prop :=
  ∀ L R : Set (Bits h), L.Countable → R.Countable → ∃ P : Prices, UnitPrices P ∧
    IsLogicalInductorStream stream payout ((fun s => s.run a false P) '' L) P ∧
    IsLogicalInductorStream stream payout ((fun s => s.run b true P) '' R) P

namespace Bits

variable (r : Bits h) (a : ℕ → ℕ) (c : ℚ)

/-- Evaluate both the bit and the price expressions on scaled quotes. -/
private def menu : Calendar.Menu h where
  choose x :=
    { day := fun n => (Spread.blended 0 c (r.choose (digit (a n) (c * x)))).day n
      causal := fun n => (Spread.blended 0 c (r.choose (digit (a n) (c * x)))).causal n }
  finite n hist := by
    apply (Set.finite_range fun z => (Spread.blended 0 c (r.choose z)).day n hist).subset
    rintro _ ⟨x, rfl⟩
    exact ⟨digit (a n) (c * x), rfl⟩
  listed x n hist j late := by
    have names (d : DayStrategy Claim ℚ) :
        (Compile.orders 0 c 0 0 d).tradedClaims = d.tradedClaims := by
      simp [Compile.orders, DayStrategy.tradedClaims, List.map_map, Function.comp_def]
    simp only [Spread.blended, names]
    exact r.listed _ n _ j late

private theorem menu_run (s : Bool) (P : Prices) :
    (r.menu a c).run s P = r.run a s (blend 0 c P) := by
  funext n
  change (Spread.blended 0 c (r.choose (digit (a n) (c * P n (leg s n))))).toTrader P n = _
  rw [Spread.blended_eq]
  simp [run, blend]

private theorem menu_blind (pos : 0 < c) (small : c < 1 / 2 ^ (M + 1))
    {n : ℕ} (shallow : a n ≤ M) : Blind (r.menu a c) n := by
  have off (x : ℚ) (lo : 0 ≤ x) (hi : x ≤ 1) : digit (a n) (c * x) = false :=
    Spread.Digit.small shallow (mul_nonneg pos.le lo)
      ((mul_le_of_le_one_right pos.le hi).trans_lt small)
  intro hist x lo hi
  simp only [menu, off x lo hi, off 0 le_rfl zero_le_one]

end Bits

/-- It suffices to price menus that ignore the private reading on every
date with a shallow digit. The same scaling serves both calendars. -/
theorem of_shallow (today : ∀ n, n ≤ h n)
    (market : ∀ l r : Team h, (∀ j n, a n ≤ M → Blind (l j) n) →
      (∀ j n, b n ≤ M → Blind (r j) n) → ∃ P : Prices, UnitPrices P ∧
        IsLogicalInductorStream stream payout (Set.range fun j => (l j).run false P) P ∧
        IsLogicalInductorStream stream payout (Set.range fun j => (r j).run true P) P) :
    Protects h a b := by
  intro L R left right
  let c : ℚ := (1 / 2 ^ (M + 1)) / 2
  have pos : 0 < c := by unfold c; positivity
  have small : c < 1 / 2 ^ (M + 1) := half_lt_self (by positivity)
  have le : c ≤ 1 := small.le.trans (one_div_le_one_div_of_le one_pos
    (one_le_pow₀ one_le_two) |>.trans (by simp))
  let idle : Bits h := ⟨fun _ => Corner.Menu.idle.choose 0, fun _ n hist j late =>
    Corner.Menu.idle.listed 0 n hist j ((today n).trans_lt late)⟩
  let team {S : Set (Bits h)} (count : S.Countable) (f : ℕ → ℕ) : Team h :=
    fun i => (Set.enumerateCountable count idle i).menu f c
  obtain ⟨P, prices, lsafe, rsafe⟩ := market (team left a) (team right b)
    (fun _ _ => Bits.menu_blind _ _ _ pos small) (fun _ _ => Bits.menu_blind _ _ _ pos small)
  have ref (n : ℕ) : Respects (stream.atDay n) payout 0 :=
    fun _ _ bound _ => bound none (none_live n)
  have safe {S : Set (Bits h)} (count : S.Countable) (f : ℕ → ℕ) (s : Bool)
      (original : IsLogicalInductorStream stream payout
        (Set.range fun j => (team count f j).run s P) P) :
      IsLogicalInductorStream stream payout ((fun r => r.run f s (blend 0 c P)) '' S)
        (blend 0 c P) := by
    rintro _ ⟨r, hr, rfl⟩
    apply blend_safe pos le ref
    obtain ⟨j, rfl⟩ := Set.subset_range_enumerate count idle hr
    exact original _ ⟨j, Bits.menu_run _ _ _ _ _⟩
  refine ⟨blend 0 c P, ?_, safe left a false lsafe, safe right b true rsafe⟩
  intro n j
  simp only [blend, Pi.zero_apply, mul_zero, zero_add]
  exact ⟨mul_nonneg pos.le (prices n j).1, (mul_le_of_le_one_right pos.le (prices n j).2).trans le⟩

end Rati.LogicalInduction.Universal.Effective.Corner.Mixed

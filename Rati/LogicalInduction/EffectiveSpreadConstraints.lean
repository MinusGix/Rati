/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveDensePolicy
import Rati.LogicalInduction.EffectiveSpreadLocal

/-!
# Constraining the unpinned price

Choose a constant reference level and which quote to hold fixed each
day. The other quote can be required to meet a dense set of conditions,
even one chosen using the entire published history. The base market
implements these conditions before the two prices are computed.
-/

namespace Rati.LogicalInduction.Universal.Effective.Spread

open Adaptive

variable {σ Φ World : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {s : ℕ → ℚ → σ} {claim : ℕ → Φ} {pin : ℕ → Bool}

open Reader

variable {v : World} {z c : ℚ}

/-- A base market satisfying dense constraints on one coordinate.
The predicate is given in terms of the published price difference. -/
private theorem constrained (claim : ℕ → Φ)
    (unit : ∀ w ∈ W.atDay 0, ∀ j, 0 ≤ eval w j ∧ eval w j ≤ 1)
    (pos : 0 < c)
    (R : (n : ℕ) → (Fin n → Φ → ℚ) → ℚ → Prop)
    (hit : ∀ n h l u, 0 < l → l < u → u < c / 8 →
      ∃ d, l < d ∧ d < u ∧ R n h d)
    {C : Set (Policy Φ)} (count : C.Countable) :
    ∃ P : Market Φ ℚ, UnitPrices P ∧
      (∀ n, R n (fun i => P i.val) (c / 8 * (1 - P n (claim n)))) ∧
      IsLogicalInductorStream W eval ((fun r => r.toTrader P) '' C) P := by
  classical
  refine DensePolicy.exists_with (fun n h p => R n h (c / 8 * (1 - p (claim n))))
    unit (fun n h x hx ε small => ?_) count
  let b := c / 8
  have bp : 0 < b := by unfold b; positivity
  have dense : Signal.DenseAnswer (fun t => R n h (b * (1 - t))) 0 1 True := by
    intro l u lo gap hi
    obtain ⟨d, ld, du, ok⟩ := hit n h (b * (1 - u)) (b * (1 - l))
      (mul_pos bp (sub_pos.mpr hi)) (mul_lt_mul_of_pos_left (sub_lt_sub_left gap 1) bp)
      (mul_lt_of_lt_one_right bp (sub_lt_self _ lo))
    refine ⟨1 - d / b, ?_, ?_, eq_true ?_⟩
    · rw [lt_sub_comm, div_lt_iff₀ bp, mul_comm]
      exact du
    · rw [sub_lt_comm, lt_div_iff₀ bp, mul_comm]
      exact ld
    simpa only [sub_sub_cancel, mul_div_cancel₀ _ bp.ne'] using ok
  obtain ⟨t, lo, hi, ok, close⟩ := dense.near zero_lt_one (hx (claim n)).1 (hx (claim n)).2 small
  refine ⟨Function.update x (claim n) t, fun j => ?_, fun j => ?_, ?_⟩
  · by_cases eq : j = claim n
    · simpa [eq] using And.intro lo.le hi.le
    simpa [eq] using hx j
  · by_cases eq : j = claim n
    · simpa [eq] using close
    simpa [eq] using small.le
  simpa only [Function.update_self] using of_eq_true ok

def refPrice (z c : ℚ) := (1 - c) * z + c / 2

/-- The price pair in the order reference, current copy. -/
def pair (x : ℚ) (pin : Bool) (d : ℚ) : ℚ × ℚ :=
  if pin then (x + d, x) else (x, x - d)

def adjust (z c : ℚ) (pin : ℕ → Bool) (claim : ℕ → Φ) (n : ℕ)
    (p : Φ → ℚ) (j : Option Φ) :=
  (1 - c) * z + c * quote pin claim n p j

theorem adjust_pair (z c : ℚ) (pin : ℕ → Bool) (claim : ℕ → Φ) (n : ℕ) (p : Φ → ℚ) :
    (adjust z c pin claim n p none, adjust z c pin claim n p (some (claim n))) =
      pair (refPrice z c) (pin n) (c / 8 * (1 - p (claim n))) := by
  cases h : pin n <;> simp [adjust, quote, offset, pair, h, refPrice] <;> constructor <;> ring

/-- Every condition on the spread can depend on the past. The pinned leg
may alternate on a predetermined calendar. -/
theorem pin_at (cap : BoundedLoss W eval claim)
    (unit : ∀ w ∈ W.atDay 0, ∀ j, 0 ≤ eval w j ∧ eval w j ≤ 1)
    (live : v ∈ W.limit) (top : ∀ j, eval v j = 1) (pin : ℕ → Bool)
    (low : 0 ≤ z) (high : z ≤ 1) (pos : 0 < c) (le : c ≤ 1)
    (R : (n : ℕ) → (Fin n → Option Φ → ℚ) → ℚ → Prop)
    (hit : ∀ n h l u, 0 < l → l < u → u < c / 8 →
      ∃ d, l < d ∧ d < u ∧ R n h d)
    {C : Set (Policy (Option Φ))} (count : C.Countable) :
    ∃ Y : Market (Option Φ) ℚ, UnitPrices Y ∧
      (∀ n, ∃ d, 0 < d ∧ d < c / 8 ∧ R n (fun i => Y i.val) d ∧
        (Y n none, Y n (some (claim n))) = pair (refPrice z c) (pin n) d) ∧
      IsLogicalInductorStream (worlds W) (pay eval) ((fun r => r.toTrader Y) '' C) Y := by
  let ref : Option Φ → ℚ := fun _ => z
  let build (r : Policy (Option Φ)) : Rule Unit Φ := fun _ => blended ref c r
  obtain ⟨D, ct, transfer⟩ := register cap live top (fun _ _ => ()) pin (count.image build)
  let past (n) (h : Fin n → Φ → ℚ) (i : Fin n) := adjust z c pin claim i.val (h i)
  obtain ⟨P, prices, ok, safe⟩ := constrained claim unit pos
    (fun n h d => 0 < d ∧ d < c / 8 ∧ R n (past n h) d) (by
      intro n h l u lo lt hi
      obtain ⟨d, ld, du, ok⟩ := hit n (past n h) l u lo lt hi
      exact ⟨d, ld, du, lo.trans ld, du.trans hi, ok⟩)
    (ct.image fun r => r ())
  let Q := publish pin claim P
  have protect := transfer P prices (by
    rintro _ ⟨r, hr, rfl⟩
    exact safe _ ⟨_, ⟨r, hr, rfl⟩, rfl⟩)
  refine ⟨blend ref c Q, fun n j => ?_, fun n => ?_, ?_⟩
  · obtain ⟨a, b⟩ := publish_unit pin claim prices n j
    change 0 ≤ (1 - c) * z + c * Q n j ∧ (1 - c) * z + c * Q n j ≤ 1
    exact ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr le) low) (mul_nonneg pos.le a),
      (add_le_add (mul_le_of_le_one_right (sub_nonneg.mpr le) high)
        (mul_le_of_le_one_right pos.le b)).trans_eq (sub_add_cancel ..)⟩
  · exact ⟨_, (ok n).1, (ok n).2.1, (ok n).2.2, adjust_pair z c pin claim n (P n)⟩
  rintro _ ⟨r, hr, rfl⟩
  apply blend_safe pos le (flat_respects live top low high)
  change ¬ ExploitsStream (worlds W) (pay eval) Q (r.toTrader (blend ref c Q))
  rw [← blended_eq]
  exact protect _ ⟨build r, ⟨r, hr, rfl⟩, rfl⟩

end Rati.LogicalInduction.Universal.Effective.Spread

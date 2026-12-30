/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveReaderGate

/-!
# Fresh claims in an arbitrary stream

Relabel the bit reader along a sequence of fresh claims. Yesterday's
claims now pay one. Today's payoff can be fractional, giving a convex
combination of the two bit-game marks. Both endpoints are attainable,
so the exact lower and upper bounds on a diagonal trader are unchanged.
-/

namespace Rati.LogicalInduction.Universal.Effective.Reader

open Diagonal OpenFrontier

variable {ι α Φ World : Type*} {test : ι → ℚ → Bool} {claim : ℕ → Φ}
  {W : WorldStream World} {eval : World → Φ → ℚ}

/-- Claim `n` can still pay zero today and pays one from tomorrow onward. -/
structure Fresh (W : WorldStream World) (eval : World → Φ → ℚ) (claim : ℕ → Φ) : Prop where
  zero : ∀ n, ∃ w ∈ W.atDay n, eval w (claim n) = 0
  one : ∀ n, ∀ w ∈ W.atDay (n + 1), eval w (claim n) = 1

/-- Read prices or payoffs along a map of claim names. -/
def pull {X : Type*} (φ : α → Φ) (v : X → Φ → ℚ) : X → α → ℚ :=
  fun x j => v x (φ j)

namespace Relabel

variable (φ : α → Φ)

def feature : ExpressibleFeature α ℚ → ExpressibleFeature Φ ℚ
  | .const c => .const c
  | .price n j => .price n (φ j)
  | .add x y => .add (feature x) (feature y)
  | .mul x y => .mul (feature x) (feature y)
  | .max x y => .max (feature x) (feature y)
  | .safeInv x => .safeInv (feature x)

theorem feature_rank (x : ExpressibleFeature α ℚ) : (feature φ x).rank = x.rank := by
  induction x <;> simp [feature, ExpressibleFeature.rank, *]

theorem feature_eval (P : Market Φ ℚ) (x : ExpressibleFeature α ℚ) :
    (feature φ x).eval P = x.eval (pull φ P) := by
  induction x <;> simp [feature, ExpressibleFeature.eval, pull, *]

def day (s : DayStrategy α ℚ) : DayStrategy Φ ℚ :=
  ⟨s.orders.map fun p => (φ p.1, feature φ p.2)⟩

theorem day_rank (s : DayStrategy α ℚ) : (day φ s).rank = s.rank := by
  rcases s with ⟨l⟩
  unfold day DayStrategy.rank
  induction l <;> simp [feature_rank, *]

theorem day_profit (P : Market Φ ℚ) (eval : World → Φ → ℚ) (s : DayStrategy α ℚ)
    (w : World) (n : ℕ) :
    portfolioProfit P eval ((day φ s).toPortfolio P) w n =
      portfolioProfit (pull φ P) (pull φ eval) (s.toPortfolio (pull φ P)) w n := by
  rcases s with ⟨l⟩
  unfold day DayStrategy.toPortfolio
  induction l with
  | nil => simp
  | cons p l ih =>
    simp only [List.map_cons, List.foldr_cons, portfolioProfit_add, portfolioProfit_single,
      feature_eval, ih]
    rfl

end Relabel

/-- Relabel all price inputs and orders, preserving the rank constraint. -/
def relabel (r : Reader ι α) (φ : α → Φ) : Reader ι Φ where
  ask n h := r.ask n (pull φ h)
  orders n h b := Relabel.day φ (r.orders n (pull φ h) b)
  rank n h b := (Relabel.day_rank φ _).trans_le (r.rank n (pull φ h) b)

theorem relabel_profit (r : Reader ι α) (φ : α → Φ) (pick : ℕ → α)
    (P : Market Φ ℚ) (eval : World → Φ → ℚ) (w : World) (n : ℕ) :
    worldProfit P eval ((r.relabel φ).trade test (φ ∘ pick) P) w n =
      worldProfit (pull φ P) (pull φ eval) (r.trade test pick (pull φ P)) w n := by
  apply Finset.sum_congr rfl
  intro i _
  exact Relabel.day_profit φ P eval (r.choose test pick (pull φ P) i) w i

theorem relabel_exploits (r : Reader ι α) (φ : α → Φ) (pick : ℕ → α)
    (P : Market Φ ℚ) (eval : World → Φ → ℚ) :
    ExploitsStream W eval P ((r.relabel φ).trade test (φ ∘ pick) P) ↔
      ExploitsStream W (pull φ eval) (pull φ P) (r.trade test pick (pull φ P)) := by
  simp only [ExploitsStream, BoundedBelowStream, UnboundedAboveStream, relabel_profit]

namespace Fresh

/-- Both endpoints occur on day `n`. A world surviving tomorrow also
witnesses the upper endpoint today. -/
theorem endpoints (fresh : Fresh W eval claim) (n : ℕ) :
    (∃ w ∈ W.atDay n, eval w (claim n) = 0) ∧
      (∃ w ∈ W.atDay n, eval w (claim n) = 1) := by
  obtain ⟨w, live, _⟩ := fresh.zero (n + 1)
  exact ⟨fresh.zero n, w, W.anti (Nat.le_succ n) live, fresh.one n w live⟩

/-- A fractional payoff interpolates between the two diagonal settlements.
The coefficients are nonnegative whenever today's payoff is in the unit interval. -/
theorem profit (fresh : Fresh W eval claim) (P : Market ℕ ℚ) (a : ℕ → ℚ)
    (n : ℕ) {w : World} (hw : w ∈ W.atDay n) :
    worldProfit P (pull claim eval) (Diagonal.orders a) w n =
      eval w (claim n) * mark (discount P) a (n + 1) +
      (1 - eval w (claim n)) * (mark (discount P) a (n + 1) - a n) := by
  have past : (∑ i ∈ Finset.range n, dayProfit P (pull claim eval) (Diagonal.orders a) w i) =
      mark (discount P) a n := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have paid := fresh.one i w (W.anti (Nat.succ_le_of_lt (Finset.mem_range.mp hi)) hw)
    simp [dayProfit, pull, Diagonal.orders, paid, discount]
  rw [worldProfit, Finset.sum_range_succ, past]
  simp only [dayProfit, Diagonal.orders, portfolioProfit_single, pull, mark, Finset.sum_range_succ,
    discount]
  ring

/-- Any convex constraint on profit holds for every plausible world
exactly when it holds in the bit model. Only the selected claim needs
unit payoffs on its order date. -/
theorem marks_iff (fresh : Fresh W eval claim)
    (unit : ∀ n, ∀ w ∈ W.atDay n, 0 ≤ eval w (claim n) ∧ eval w (claim n) ≤ 1)
    (P : Market ℕ ℚ) (a : ℕ → ℚ) (r : ℚ → Prop)
    (convex : ∀ x y t, 0 ≤ t → t ≤ 1 → r x → r y → r (t * x + (1 - t) * y)) :
    (∀ n, ∀ w ∈ W.atDay n, r (worldProfit P (pull claim eval) (Diagonal.orders a) w n)) ↔
      ∀ n, ∀ w ∈ bits.atDay n, r (worldProfit P bitPayoff (Diagonal.orders a) w n) := by
  rw [Diagonal.marks_iff]
  constructor
  · intro all n
    obtain ⟨⟨v, hv, zero⟩, ⟨w, hw, one⟩⟩ := fresh.endpoints n
    exact ⟨by simpa [fresh.profit P a n hw, one] using all n w hw,
      by simpa [fresh.profit P a n hv, zero] using all n v hv⟩
  intro both n w hw
  rw [fresh.profit P a n hw]
  exact convex _ _ _ (unit n w hw).1 (unit n w hw).2 (both n).1 (both n).2

/-- Exploitation by any diagonal schedule transfers in both directions. -/
theorem diagonal_iff (fresh : Fresh W eval claim)
    (unit : ∀ n, ∀ w ∈ W.atDay n, 0 ≤ eval w (claim n) ∧ eval w (claim n) ≤ 1)
    (P : Market ℕ ℚ) (a : ℕ → ℚ) :
    ExploitsStream W (pull claim eval) P (Diagonal.orders a) ↔
      ExploitsStream bits bitPayoff P (Diagonal.orders a) := by
  unfold ExploitsStream BoundedBelowStream UnboundedAboveStream
  apply and_congr
  · refine exists_congr fun B => fresh.marks_iff unit P a (-B ≤ ·) ?_
    intro x y t lo hi hx hy
    linarith only [mul_le_mul_of_nonneg_left hx lo,
      mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr hi)]
  · rw [← not_iff_not]
    push Not
    refine exists_congr fun B => fresh.marks_iff unit P a (· ≤ B) ?_
    intro x y t lo hi hx hy
    linarith only [mul_le_mul_of_nonneg_left hx lo,
      mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr hi)]

/-- The reader needs unit payoffs only on the claim and day it trades. -/
theorem exploits_on (fresh : Fresh W eval claim)
    (unit : ∀ n, ∀ w ∈ W.atDay n, 0 ≤ eval w (claim n) ∧ eval w (claim n) ≤ 1)
    (lack : ¬ Room test) :
    ∃ r : Reader ι Φ, ∀ P : Market Φ ℚ, (∀ n, 0 ≤ P n (claim n) ∧ P n (claim n) ≤ 1) →
      ExploitsStream W eval P (r.trade test claim P) := by
  obtain ⟨r, f, safe, grow, eq⟩ := forcing_of_not_room lack
  refine ⟨r.relabel claim, fun P prices => ?_⟩
  apply (relabel_exploits r claim id P eval).mpr
  rw [eq]
  exact (fresh.diagonal_iff unit (pull claim P) (Game.quantity f _)).mpr
    (Game.exploits safe grow prices)

/-- One reader exploits every market quoting the designated claim in
the unit interval, independently of all other quotes. -/
theorem exploits (fresh : Fresh W eval claim)
    (unit : ∀ w ∈ W.atDay 0, ∀ j, 0 ≤ eval w j ∧ eval w j ≤ 1)
    (lack : ¬ Room test) :
    ∃ r : Reader ι Φ, ∀ P : Market Φ ℚ, (∀ n, 0 ≤ P n (claim n) ∧ P n (claim n) ≤ 1) →
      ExploitsStream W eval P (r.trade test claim P) :=
  fresh.exploits_on (fun n w hw => unit w (W.anti (Nat.zero_le n) hw) (claim n)) lack

end Fresh

end Rati.LogicalInduction.Universal.Effective.Reader

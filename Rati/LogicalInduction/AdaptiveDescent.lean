/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.AdaptiveHull
import Rati.LogicalInduction.QuoteCircuit

/-!
# A continuous iterative quote critic

The panel and number of updates are fixed from earlier prices. The
portfolio itself can respond continuously to today's prices. There is
one signed order per panel coordinate. A direct, shared arithmetic
evaluation gives exactly the quantities denoted by the legal features.

The proof uses the existence of an optimal portfolio. The trading
algorithm needs neither an optimizer nor a forecast of today's quote.
-/

namespace Rati.LogicalInduction.AdaptiveDescent

open Adaptive AdaptiveQuote QuoteDescent

variable {Φ World : Type*} (rule : Blend) (q : Panel Φ) (n T : ℕ)

def positions (v : Φ → ℚ) := Gates.rat.sell rule q.pay (q.read v) q.tolerance T

def terms : Vector (Gates.Wire Φ n) (q.width + 1) :=
  (Gates.symbolic Φ n).sell rule q.pay (fun j => ⟨.price n (q.claims j), le_rfl⟩) q.tolerance T

theorem positions_eq (v : Φ → ℚ) (j) :
    (positions rule q T v).get j = portfolio (step rule q.pay (q.read v) q.tolerance) T j :=
  Gates.rat_sound.sell rule q.pay (q.read v) q.tolerance T j

theorem evaluate (P : Market Φ ℚ) (j) :
    ((terms rule q n T).get j).val.eval P = (positions rule q T (P n)).get j := by
  rw [positions_eq]
  have eq := (Gates.symbolic_sound n P).sell rule q.pay
    (fun i => ⟨.price n (q.claims i), le_rfl⟩) q.tolerance T j
  unfold terms Panel.read
  simpa only [ExpressibleFeature.eval] using eq

/-- Negate because a positive position in the distance test is a sale. -/
def orders : DayStrategy Φ ℚ :=
  let sell := terms rule q n T
  ⟨(List.finRange (q.width + 1)).map (fun j => (q.claims j, (sell.get j).val.neg))⟩

theorem length : (orders rule q n T).orders.length = q.width + 1 := by
  simp [orders]

theorem rank : (orders rule q n T).rank ≤ n := by
  unfold orders DayStrategy.rank
  dsimp only
  induction List.finRange (q.width + 1) with
  | nil => exact Nat.zero_le _
  | cons i l ih =>
    rw [List.map_cons, List.foldr_cons]
    exact max_le ((ExpressibleFeature.rank_neg _).trans_le ((terms rule q n T).get i).property) ih

theorem profit (P : Market Φ ℚ) (eval : World → Φ → ℚ) (w : World) :
    portfolioProfit P eval ((orders rule q n T).toPortfolio P) w n =
      ∑ j, (positions rule q T (P n)).get j * (q.read (P n) j - q.read (eval w) j) := by
  let f (j) := (positions rule q T (P n)).get j * (q.read (P n) j - q.read (eval w) j)
  have h (l : List (Fin (q.width + 1))) :
      portfolioProfit P eval
        (DayStrategy.toPortfolio
          ⟨l.map (fun j => (q.claims j, ((terms rule q n T).get j).val.neg))⟩ P) w n =
        (l.map f).sum := by
    induction l with
    | nil => simp [DayStrategy.toPortfolio]
    | cons i l ih =>
      simp only [DayStrategy.toPortfolio, List.map_cons, List.foldr_cons,
        portfolioProfit_add, portfolioProfit_single, List.sum_cons] at ih ⊢
      rw [ih, ExpressibleFeature.eval_neg, evaluate]
      simp [f, Panel.read, neg_mul, ← mul_neg]
  rw [orders, h, ← List.sum_toFinset _ (List.nodup_finRange _)]
  simp [f]

/-- These are the only extra regularity conditions on the panel and
price vector. Coverage of plausible worlds is a separate hypothesis. -/
structure UnitPrices (v : Φ → ℚ) : Prop where
  rows : ∀ i j, 0 ≤ q.pay i j ∧ q.pay i j ≤ 1
  prices : ∀ j, 0 ≤ q.read v j ∧ q.read v j ≤ 1
  tolerance : q.tolerance ≤ 1

def slack : ℚ := (6 * ((q.width + 1 : ℕ) : ℚ) + 2) / (T : ℚ)

theorem shares (v : Φ → ℚ) (unit : UnitPrices q v) (pos : 0 < T) (j) :
    |(positions rule q T v).get j| ≤ 2 := by
  rw [positions_eq]
  exact portfolio_bound _ (small rule unit.rows unit.prices ⟨q.nonneg, unit.tolerance⟩) T pos j

/-- A single quantity controls the ideal distance and errors of the
actual mixture computed by the iteration. -/
def residual (v : Φ → ℚ) : ℚ :=
  energy (state (step rule q.pay (q.read v) q.tolerance) T) / (T : ℚ) ^ 2

theorem distance_le_residual (v : Φ → ℚ) (pos : 0 < T) :
    (max 0 (q.distance v - q.tolerance)) ^ 2 ≤ residual rule q T v := by
  let c := QuoteDistance.optimal q.pay (q.read v)
  exact energy_lower _ c.h (c.δ - q.tolerance) c.norm (edge rule c.norm c.profit q.nonneg) T pos

theorem residual_le (P : Market Φ ℚ) (eval : World → Φ → ℚ) (w : World)
    (unit : UnitPrices q (P n)) (pos : 0 < T) (cover : q.distance (eval w) ≤ q.tolerance) :
    residual rule q T (P n) ≤
      portfolioProfit P eval ((orders rule q n T).toPortfolio P) w n + slack q T := by
  have h := energy_upper (step rule q.pay (q.read (P n)) q.tolerance)
    (q.read (P n)) (q.read (eval w))
    (small rule unit.rows unit.prices ⟨q.nonneg, unit.tolerance⟩)
    (reg rule ⟨q.nonneg, unit.tolerance⟩ cover) T pos
  rw [profit]
  simp only [positions_eq, slack]
  rw [Fintype.card_fin] at h
  exact h

/-- The per-date profit inequality is valid at any positive iteration
budget. Each world may use a different nearby mixture of rows. -/
theorem daily (P : Market Φ ℚ) (eval : World → Φ → ℚ) (w : World)
    (unit : UnitPrices q (P n)) (pos : 0 < T) (cover : q.distance (eval w) ≤ q.tolerance) :
    (max 0 (q.distance (P n) - q.tolerance)) ^ 2 ≤
      portfolioProfit P eval ((orders rule q n T).toPortfolio P) w n + slack q T :=
  (distance_le_residual rule q T (P n) pos).trans
    (residual_le rule q n T P eval w unit pos cover)

/-- Choose a telescoping error allowance with total cost at most one. -/
def rounds : ℕ := (6 * (q.width + 1) + 2) * (n + 1) * (n + 2)

theorem rounds_pos : 0 < rounds q n := by
  unfold rounds
  positivity

theorem slack_eq :
    slack q (rounds q n) = 1 / ((n : ℚ) + 1) - 1 / ((n : ℚ) + 2) := by
  unfold slack rounds
  push_cast
  have pos : 0 < 6 * ((q.width : ℚ) + 1) + 2 := by positivity
  field_simp
  ring

open AdaptiveHull (Schedule current)

/-- A computable trader given a computable panel schedule. -/
def critic (pick : Schedule Φ) : Policy Φ where
  day i h := orders rule (pick i h) i (rounds (pick i h) i)
  causal _ _ := rank rule _ _ _

noncomputable def loss (pick : Schedule Φ) (P : Market Φ ℚ) (i : ℕ) : ℚ :=
  let p := current pick P i
  (max 0 (p.distance (P i) - p.tolerance)) ^ 2

theorem loss_nonneg (pick : Schedule Φ) (P : Market Φ ℚ) (i : ℕ) :
    0 ≤ loss pick P i := sq_nonneg _

def charge (pick : Schedule Φ) (P : Market Φ ℚ) (i : ℕ) : ℚ :=
  let p := current pick P i
  residual rule p (rounds p i) (P i)

theorem loss_le (pick : Schedule Φ) (P : Market Φ ℚ) (i : ℕ) :
    loss pick P i ≤ charge rule pick P i :=
  distance_le_residual rule _ _ _ (rounds_pos _ _)

variable {W : WorldStream World} {eval : World → Φ → ℚ} {P : Market Φ ℚ}
    (pick : Schedule Φ)
    (unit : ∀ i, UnitPrices (current pick P i) (P i))
    (cover : ∀ i, ∀ w ∈ W.atDay i, let p := current pick P i
       p.distance (eval w) ≤ p.tolerance)

include unit cover

/-- Every prefix has a direct finite certificate against every surviving
world, with one unit of capital covering all approximation errors. -/
theorem prefix_charge (N : ℕ) (w : World) (hw : w ∈ W.atDay N) :
    (∑ i ∈ Finset.range (N + 1), charge rule pick P i) ≤
      worldProfit P eval ((critic rule pick).toTrader P) w N + 1 := by
  let e (i : ℕ) : ℚ := 1 / ((i : ℚ) + 1)
  have cost (i : ℕ) : slack (current pick P i) (rounds (current pick P i) i) =
      e i - e (i + 1) := by
    rw [slack_eq]
    simp only [e, Nat.cast_succ, add_assoc, one_add_one_eq_two]
  have subtotal (n : ℕ) : ∑ i ∈ Finset.range n, (e i - e (i + 1)) = 1 - e n := by
    induction n with
    | zero => simp [e]
    | succ n ih => rw [Finset.sum_range_succ, ih]; ring
  have bound : ∑ i ∈ Finset.range (N + 1), (e i - e (i + 1)) ≤ 1 := by
    rw [subtotal]
    exact sub_le_self _ (by unfold e; positivity)
  refine le_trans ?_ (add_le_add_right bound _)
  unfold worldProfit
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [← cost]
  exact residual_le rule _ i _ P eval w (unit i) (rounds_pos _ _)
    (cover i w (W.anti (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) hw))

/-- Only this critic needs to be protected. The portfolio uses no forecast
of today's quote and no list of separating faces. -/
theorem bounded_charge (live : ∀ i, (W.atDay i).Nonempty)
    (safe : ¬ExploitsStream W eval P ((critic rule pick).toTrader P)) :
    ∃ C : ℚ, ∀ N, ∑ i ∈ Finset.range (N + 1), charge rule pick P i ≤ C := by
  by_contra! big
  apply safe
  constructor
  · refine ⟨1, fun N w hw => ?_⟩
    have h := (Finset.sum_nonneg fun i _ =>
      (loss_nonneg pick P i).trans (loss_le rule pick P i)).trans
      (prefix_charge rule pick unit cover N w hw)
    linarith only [h]
  · intro M
    obtain ⟨N, hN⟩ := big (M + 1)
    obtain ⟨w, hw⟩ := live N
    exact ⟨N, w, hw, by linarith only [hN, prefix_charge rule pick unit cover N w hw]⟩

theorem prefix_bound (N : ℕ) (w : World) (hw : w ∈ W.atDay N) :
    (∑ i ∈ Finset.range (N + 1), loss pick P i) ≤
      worldProfit P eval ((critic rule pick).toTrader P) w N + 1 :=
  (Finset.sum_le_sum fun i _ => loss_le rule pick P i).trans
    (prefix_charge rule pick unit cover N w hw)

theorem bounded (live : ∀ i, (W.atDay i).Nonempty)
    (safe : ¬ExploitsStream W eval P ((critic rule pick).toTrader P)) :
    ∃ C : ℚ, ∀ N, ∑ i ∈ Finset.range (N + 1), loss pick P i ≤ C := by
  obtain ⟨C,h⟩ := bounded_charge rule pick unit cover live safe
  exact ⟨C, fun N => (Finset.sum_le_sum fun i _ => loss_le rule pick P i).trans (h N)⟩

/-- Comparisons may be chosen after reading the prices. -/
theorem bounded_regret (live : ∀ i, (W.atDay i).Nonempty)
    (safe : ¬ExploitsStream W eval P ((critic rule pick).toTrader P)) :
    AdaptiveHull.RegretBudget pick P :=
  AdaptiveHull.regret_of_distance pick P (bounded rule pick unit cover live safe)

end Rati.LogicalInduction.AdaptiveDescent

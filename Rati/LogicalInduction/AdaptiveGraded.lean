/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.Adaptive
import Rati.LogicalInduction.GradedProposer

/-!
# Adaptive policies on a graded market

The number of shares a policy requests can depend on previous prices.
Consequently the precision needed to bound rounding error is not known
at the start. Give each claim one auxiliary copy per **precision**, with a
fixed payoff independent of the market. Use the earlier published quotes
to pick today's copy before today's prices are chosen.

Reconstructing the public history reads each earlier price at its original
precision. In `replay` the policy on this fixed auxiliary language earns
exactly the profit of the dated translation frozen along the complete run.
The transfer in `GradedClaims.diagonal_li` then handles settlement error.
-/

namespace Rati.LogicalInduction.AdaptiveGraded

open Existence GradedClaims Adaptive

variable {Φ World : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}

/-- Index j denotes j+1 subdivisions, including endpoints 0 and 1. -/
def payout (eval : World → Φ → ℚ) (w : World) (x : ℕ × Φ) : ℚ :=
  rounded (x.1 + 1) (eval w x.2)

theorem payout_unit (eval : World → Φ → ℚ) (w : World) (x : ℕ × Φ) :
    0 ≤ payout eval w x ∧ payout eval w x ≤ 1 :=
  rounded_unit (by positivity) _

variable (enum : ℕ → Policy Φ)

/-- Only the first n+1 policies determine today's resolution. -/
def slot (P : Market Φ ℚ) (n : ℕ) : ℕ := ticks (freeze enum P) n - 1

theorem slot_succ (P : Market Φ ℚ) (n : ℕ) :
    slot enum P n + 1 = ticks (freeze enum P) n := rfl

theorem slot_agree {P H : Market Φ ℚ} {n : ℕ}
    (past : ∀ d < n, H d = P d) (d : ℕ) (hd : d ≤ n) :
    slot enum H d = slot enum P d := by
  have same (k : ℕ) := freeze_agree enum past k d hd
  simp only [slot, ticks, same]

-- Compute the selected copy once, outside the price lookup closure.
@[noinline] private def appendQuote (h : Market Φ ℚ) (n : ℕ) (q : Φ → ℚ) : Market Φ ℚ :=
  fun d => if d = n then q else h d

/-- Extract the public trajectory from a strict prefix of auxiliary prices. -/
def decode : (n : ℕ) → (Fin n → (ℕ × Φ) → ℚ) → Market Φ ℚ
  | 0, _ => fun _ _ => 0
  | n+1, h =>
    let prev := decode n (fun i => h i.castSucc)
    let j := slot enum prev n
    appendQuote prev n (fun φ => h (Fin.last n) (j, φ))

variable (Q : Market (ℕ × Φ) ℚ)

def past (n : ℕ) : Market Φ ℚ := decode enum n (fun i => Q i.val)

def readout : Market Φ ℚ := fun n => past enum Q (n+1) n

theorem past_eq (n d : ℕ) (hd : d < n) : past enum Q n d = readout enum Q d := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : d = n
    · subst d
      rfl
    · change appendQuote (past enum Q n) n _ d = _
      rw [appendQuote, ite_eq_right h]
      exact ih (by omega)

theorem past_future (n d : ℕ) (hd : n ≤ d) : past enum Q n d = fun _ => 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change appendQuote (past enum Q n) n _ d = _
    rw [appendQuote, ite_eq_right (show d ≠ n by omega)]
    exact ih (by omega)

/-- A retrospective market for the usual date-indexed transfer theorem.
The online algorithm neither computes this market nor looks into the future. -/
def dated : Market (ℕ × Φ) ℚ :=
  fun d x => Q d (slot enum (readout enum Q) x.1, x.2)

theorem readout_eq (n : ℕ) (φ : Φ) :
    readout enum Q n φ = Q n (slot enum (past enum Q n) n, φ) := by
  change appendQuote (past enum Q n) n
    (fun ψ => Q n (slot enum (past enum Q n) n, ψ)) n φ = _
  rw [appendQuote, ite_eq_left rfl]

theorem diagonal_eq : diagonal (dated enum Q) = readout enum Q := by
  funext n φ
  rw [readout_eq, slot_agree enum (past_eq enum Q n) n le_rfl]
  rfl

/-- Shift policy k to start on day k, as in `GradedClaims.lifted`. -/
def route (k : ℕ) : Policy (ℕ × Φ) where
  day n h :=
    if k ≤ n then
      let P := decode enum n h
      ordersAt (slot enum P) n ((freeze enum P k).day n)
    else ⟨[]⟩
  causal n h := by
    split
    · rw [ordersAt_rank]
      exact (freeze enum _ k).causal n
    · exact Nat.zero_le _


/-- There is no accidental activity on a public coordinate just because
the same claim has many copies. -/
theorem active_iff [DecidableEq Φ] (n : ℕ) (φ : Φ) :
    (slot enum (past enum Q n) n, φ) ∈ tradingFirmClaims (freeze (route enum) Q) n ↔
      φ ∈ tradingFirmClaims (freeze enum (past enum Q n)) n := by
  simp only [tradingFirmClaims, Finset.mem_biUnion]
  apply exists_congr
  intro k
  apply and_congr_right
  intro hk
  have kn := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  change _ ∈ ((route enum k).day n (fun i => Q i.val)).dayClaims n ↔ _
  simp only [route, kn, ↓reduceIte]
  exact GradedProposer.ordersAt_mem (slot enum (past enum Q n)) n φ _

/-- The model and the policy decode the same public history, regardless of
auxiliary quotes on days still to come. -/
theorem past_congr {R : Market (ℕ × Φ) ℚ} {n : ℕ}
    (h : ∀ d < n, R d = Q d) : past enum R n = past enum Q n :=
  congrArg (decode enum n) (funext fun i => h i.val i.isLt)

/-- Replacing dates by the selected precisions preserves profit exactly.
The same claim and copy can occur repeatedly in either list. -/
private theorem orders_profit (eval : World → Φ → ℚ) (w : World) (n : ℕ)
    (s : DayStrategy Φ ℚ) (hr : s.rank ≤ n) :
    portfolioProfit (dated enum Q) (quantized eval (freeze enum (readout enum Q)))
        ((tagOrders n s).toPortfolio (dated enum Q)) w n =
      portfolioProfit Q (payout eval)
        ((ordersAt (slot enum (past enum Q n)) n s).toPortfolio Q) w n := by
  have agree (d : ℕ) (hd : d ≤ n) :=
    slot_agree enum (past_eq enum Q n) d hd
  have lookup (f : ExpressibleFeature Φ ℚ) (hf : f.rank ≤ n) :
      (tagAt id f).eval (dated enum Q) =
        (tagAt (slot enum (past enum Q n)) f).eval Q := by
    rw [tagAt_eval, tagAt_eval]
    apply f.eval_causal
    intro d hd
    rw [agree d (hd.trans hf)]
    rfl
  rcases s with ⟨l⟩
  induction l with
  | nil => simp [tagOrders, ordersAt, DayStrategy.toPortfolio]
  | cons a l ih =>
    simp only [DayStrategy.rank, List.foldr_cons, max_le_iff] at hr
    simp only [tagOrders, ordersAt, DayStrategy.toPortfolio, List.map_cons, List.foldr_cons,
      portfolioProfit_add, portfolioProfit_single] at ih ⊢
    rw [ih hr.2, lookup _ hr.1, agree n le_rfl]
    rfl

/-- No inaccessible future prices occur in the online implementation.
The equality compares its realized profit with the static dated translation. -/
theorem replay (eval : World → Φ → ℚ) (k n : ℕ) (w : World) :
    dayProfit (dated enum Q) (quantized eval (freeze enum (readout enum Q)))
      ((lifted (freeze enum (readout enum Q)) k).toTrader (dated enum Q)) w n =
    dayProfit Q (payout eval) ((route enum k).toTrader Q) w n := by
  by_cases hk : k ≤ n
  · simp only [dayProfit, ExprStrategy.toTrader, lifted, ExprStrategy.shift, translate,
      Policy.toTrader, route, hk, ↓reduceIte]
    change _ = portfolioProfit Q (payout eval)
      ((ordersAt (slot enum (past enum Q n)) n
        ((freeze enum (past enum Q n) k).day n)).toPortfolio Q) w n
    rw [freeze_agree enum (past_eq enum Q n) k n le_rfl]
    exact orders_profit enum Q eval w n _ ((freeze enum _ k).causal n)
  · simp [dayProfit, ExprStrategy.toTrader, lifted, ExprStrategy.shift, Policy.toTrader, route,
      hk, DayStrategy.toPortfolio, DayStrategy.zero]

theorem readout_unit (hq : ∀ d φ, 0 ≤ Q d φ ∧ Q d φ ≤ 1) (n : ℕ) (φ : Φ) :
    0 ≤ readout enum Q n φ ∧ readout enum Q n φ ≤ 1 := by
  rw [← diagonal_eq]
  exact hq n _

/-- A protected auxiliary market induces one on the unrounded payoffs,
including payoffs with infinitely many possible values on a single day. -/
theorem readout_li
    (h01 : ∀ w ∈ W.atDay 0, ∀ φ, 0 ≤ eval w φ ∧ eval w φ ≤ 1)
    (hq : ∀ d φ, 0 ≤ Q d φ ∧ Q d φ ≤ 1)
    (li : IsLogicalInductorStream W (payout eval)
      (Set.range (fun k => (route enum k).toTrader Q)) Q) :
    IsLogicalInductorStream W eval
      (Set.range (fun k => (enum k).toTrader (readout enum Q))) (readout enum Q) := by
  have aux : IsLogicalInductorStream W (quantized eval (freeze enum (readout enum Q)))
      ((liftedClass (freeze enum (readout enum Q))).toTraderClass (dated enum Q))
      (dated enum Q) := by
    rintro T ⟨s, ⟨k, rfl⟩, rfl⟩ ex
    apply li _ ⟨k, rfl⟩
    refine transfer ?_ ex
    intro n w _
    rw [replay, sub_self]
    positivity
  have result := diagonal_li h01 (frozenClass enum (readout enum Q))
    (freeze enum (readout enum Q)) (fun _ h => h) (dated enum Q)
      (fun d _ => hq d _) aux
  rw [diagonal_eq, frozenClass_eq] at result
  exact result

/-- Existence without finiteness or computability assumptions on the claims or worlds. -/
theorem exists_market (h01 : ∀ w ∈ W.atDay 0, ∀ φ, 0 ≤ eval w φ ∧ eval w φ ≤ 1) :
    ∃ P : Market Φ ℚ, (∀ d φ, 0 ≤ P d φ ∧ P d φ ≤ 1) ∧
      IsLogicalInductorStream W eval (Set.range (fun k => (enum k).toTrader P)) P := by
  let fp : FiniteProjectionStream W (payout eval) := codedProjection W
    (fun x : ℕ × Φ => Fin (x.1 + 1 + 1))
    (fun w x => bin (x.1 + 1) (eval w x.2)) (fun x i => (i.val : ℚ) / ↑(x.1 + 1))
  obtain ⟨R, hR, li⟩ := Adaptive.exists_market fp (fun w _ => payout_unit eval w) (route enum)
  exact ⟨readout enum R, readout_unit enum R hR, readout_li enum R h01 hR li⟩

variable [DecidableEq Φ] [Encodable Φ] (fp : FiniteProjectionStream W (payout eval))
  (propose : ℕ → Market Φ ℚ → Φ → ℚ)

/-- The ordinary model only sees the public prefix. -/
def model (n : ℕ) (h : Market (ℕ × Φ) ℚ) (x : ℕ × Φ) : ℚ :=
  propose n (past enum h n) x.2

def auxiliary : Market (ℕ × Φ) ℚ :=
  Adaptive.market fp (fun w _ => payout_unit eval w) (route enum) (model enum propose)

def market : Market Φ ℚ := readout enum (auxiliary enum fp propose)


/-- On the original claim language, coordinates outside the active set
retain the ordinary proposer's clipped price, even on correction days. -/
theorem market_inactive (n : ℕ) (φ : Φ)
    (idle : φ ∉ tradingFirmClaims (freeze enum (past enum (auxiliary enum fp propose) n)) n) :
    market enum fp propose n φ =
      (Proposer.clip (propose n (past enum (auxiliary enum fp propose) n))).val φ := by
  let Q := auxiliary enum fp propose
  let h := Adaptive.history fp (fun w _ => payout_unit eval w)
    (route enum) (model enum propose) n
  have hp (d : ℕ) (hd : d < n) : h.val d = Q d :=
    Adaptive.history_past fp _ _ _ n d hd
  let x := (slot enum (past enum Q n) n, φ)
  have inactive : x ∉ tradingFirmClaims (freeze (route enum) h.val) n := by
    rw [(freeze_replay (route enum) hp).active]
    exact fun hm => idle ((active_iff enum Q n φ).mp hm)
  have saved : Q n x = (Proposer.clip (model enum propose n h.val)).val x :=
    Adaptive.market_inactive fp (fun w _ => payout_unit eval w)
      (route enum) (model enum propose) n x inactive
  change readout enum Q n φ = _
  rw [readout_eq, saved]
  simp only [Proposer.clip, model, past_congr enum Q hp]
  rfl

theorem market_unit (n : ℕ) (φ : Φ) :
    0 ≤ market enum fp propose n φ ∧ market enum fp propose n φ ≤ 1 :=
  readout_unit enum (auxiliary enum fp propose)
    (Adaptive.market_unit fp (fun w _ => payout_unit eval w) (route enum) (model enum propose)) n φ

theorem market_li (h01 : ∀ w ∈ W.atDay 0, ∀ φ, 0 ≤ eval w φ ∧ eval w φ ≤ 1) :
    let P := market enum fp propose
    IsLogicalInductorStream W eval (Set.range (fun k => (enum k).toTrader P)) P :=
  readout_li enum (auxiliary enum fp propose) h01
    (Adaptive.market_unit fp (fun w _ => payout_unit eval w) (route enum) (model enum propose))
    (Adaptive.market_li fp (fun w _ => payout_unit eval w) (route enum) (model enum propose))

end Rati.LogicalInduction.AdaptiveGraded

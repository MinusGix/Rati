/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.Existence

/-!
# Checking a proposed day of rational prices

The firm in `Existence` is specified with noncomputable finitely supported portfolios.
For a candidate vector, we compute its profit directly from lists of orders, past
prices and finite world projections. `passes_iff` identifies this executable check
with the bound on *every* currently plausible world for the actual budgeted firm.
The test reevaluates orders at the candidate, including any dependence on today's
prices. Its inputs must themselves be executable to run it.
-/

namespace Rati.LogicalInduction.Proposer

open Existence

variable {Φ World : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}

/-- Only compare valuation functions on the finite set of requested claims. -/
private def pad [DecidableEq Φ] (S : Finset Φ) : (S → ℚ) ↪ (Φ → ℚ) where
  toFun p φ := if h : φ ∈ S then p ⟨φ, h⟩ else 0
  inj' := by
    intro p q he
    funext φ
    simpa only [dite_eq_left φ.property] using congrFun he φ.val

private theorem pad_eval [DecidableEq Φ] (S : Finset Φ) (v : S → ℚ) (φ : Φ) (h : φ ∈ S) :
    pad S v φ = v ⟨φ, h⟩ := dite_eq_left h

/-- Finite models with decidable survival give executable projections,
even when there are infinitely many claims. -/
def finiteTable [Fintype World] [DecidableEq Φ] (W : WorldStream World)
    (eval : World → Φ → ℚ) [dec : ∀ n, DecidablePred (· ∈ W.atDay n)] :
    FiniteProjectionStream W eval where
  proj n S := ((Finset.univ.filter (· ∈ W.atDay n)).image
    (fun w (φ : S) => eval w φ.val)).map (pad S)
  proj_sound _ S _ hv := by
    obtain ⟨v, hv', rfl⟩ := Finset.mem_map.mp hv
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv'
    exact ⟨w, (Finset.mem_filter.mp hw).2,
      fun φ h => (pad_eval S (fun c => eval w c.val) φ h).symm⟩
  proj_complete _ S w hw := by
    refine ⟨pad S (fun φ => eval w φ.val), Finset.mem_map.mpr ⟨_, ?_, rfl⟩,
      fun φ h => (pad_eval S (fun c => eval w c.val) φ h).symm⟩
    exact Finset.mem_image.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩, rfl⟩

/-- Net cash flow from one day's orders, including repeated claims. -/
def flow (s : DayStrategy Φ ℚ) (P : Market Φ ℚ) (n : ℕ) (v : Φ → ℚ) : ℚ :=
  (s.orders.map fun p => p.2.eval P * (v p.1 - P n p.1)).sum

theorem flow_eq (s : DayStrategy Φ ℚ) (P : Market Φ ℚ) (n : ℕ) (v : Φ → ℚ) :
    flow s P n v = portfolioProfit P (fun _ : Unit => v) (s.toPortfolio P) () n := by
  rcases s with ⟨l⟩
  induction l <;> simp_all [flow, DayStrategy.toPortfolio, portfolioProfit_add]

/-- Profit of the strategy which starts trading on day k, through day m inclusive. -/
def earnings (S : ExprStrategy Φ ℚ) (k : ℕ) (hist : Market Φ ℚ) (v : Φ → ℚ) (m : ℕ) : ℚ :=
  ∑ i ∈ Finset.range (m+1), if k ≤ i then flow (S.day i) hist i v else 0

theorem earnings_eq (S : ExprStrategy Φ ℚ) (k : ℕ) (hist : Market Φ ℚ) (v : Φ → ℚ) (m : ℕ) :
    earnings S k hist v m = evalWorldProfit S k hist v m := by
  simp only [earnings, evalWorldProfit, flow_eq]

variable [DecidableEq Φ]

/-- The smallest damping factor over today's projected worlds, unless the
trader has already breached its budget on an earlier day's projection. -/
def damping (fp : FiniteProjectionStream W eval) (S : ExprStrategy Φ ℚ) (k : ℕ)
    (b : ℚ) (hist : Market Φ ℚ) (n : ℕ) (V : Φ → ℚ) : ℚ :=
  let support := strategySupportUpTo S n
  let P := spliceMarket hist n V
  if n < k ∨ ∃ m < n, ∃ v ∈ fp.proj m support, earnings S k hist v m ≤ -b then 0
  else if h : (fp.proj n support).Nonempty then
    (fp.proj n support).inf' h fun v =>
      let rem := b + match n with
        | 0 => 0
        | m+1 => earnings S k hist v m
      1 / max 1 ((-flow (S.day n) P n v) / rem)
  else 1

theorem damping_eq (fp : FiniteProjectionStream W eval) (S : ExprStrategy Φ ℚ)
    (k : ℕ) (b : ℚ) (hist : Market Φ ℚ) (n : ℕ) (V : Φ → ℚ) :
    damping fp S k b hist n V = budgeterScale fp S k b hist n V := by
  simp only [damping, budgeterScale, budgeterFactor, remBudget,
    violatedBefore, earnings_eq, flow_eq]
  split_ifs with h
  · simp only [h, ↓reduceIte]
  · cases n <;> rfl
  · rfl

/-- The least natural number strictly exceeding total structural volume. -/
def cutoff (enum : ℕ → ExprStrategy Φ ℚ) (n : ℕ) : ℕ :=
  let vol := ∑ k ∈ Finset.range (n+1), ∑ i ∈ Finset.range (n+1), ((enum k).day i).l1Bound
  ⌊vol⌋₊ + 1

omit [DecidableEq Φ] in
theorem cutoff_eq (enum : ℕ → ExprStrategy Φ ℚ) (n : ℕ) :
    cutoff enum n = EfficiencyClass.l1Cutoff enum n := by
  unfold cutoff EfficiencyClass.l1Cutoff
  let vol := ∑ k ∈ Finset.range (n+1), ∑ i ∈ Finset.range (n+1), ((enum k).day i).l1Bound
  have hv : 0 ≤ vol := Finset.sum_nonneg fun k _ =>
    Finset.sum_nonneg fun i _ => ((enum k).day i).l1Bound_nonneg
  symm
  apply (Nat.find_eq_iff _).mpr
  constructor
  · simpa using Nat.lt_floor_add_one vol
  · intro m hm
    exact not_lt.mpr ((Nat.cast_le.mpr (Nat.le_of_lt_succ hm)).trans (Nat.floor_le hv))

/-- The aggregate profit under a single projected valuation. All budget copies of a
strategy share its unscaled order flow. The tail beyond the cutoff is undamped. -/
def firmProfit (fp : FiniteProjectionStream W eval) (enum : ℕ → ExprStrategy Φ ℚ)
    (hist : Market Φ ℚ) (n : ℕ) (V v : Φ → ℚ) : ℚ :=
  let c := cutoff enum n
  let P := spliceMarket hist n V
  ∑ k ∈ Finset.range (n+1),
    let x := flow ((enum k).day n) P n v
    let w := (1/2 : ℚ)^(k+1)
    (∑ b ∈ Finset.range (c+1),
      (w * (1/2 : ℚ)^(b+1)) * (damping fp (enum k) k (↑(b+1 : ℕ)) hist n V * x)) +
      (w * (1/2 : ℚ)^(c+1)) * x

omit [DecidableEq Φ] in
private theorem profit_sum (P : Market Φ ℚ) (n : ℕ) (v : Φ → ℚ)
    (s : Finset ℕ) (q : ℕ → Portfolio Φ ℚ) :
    portfolioProfit P (fun _ : Unit => v) (∑ k ∈ s, q k) () n =
      ∑ k ∈ s, portfolioProfit P (fun _ : Unit => v) (q k) () n := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, portfolioProfit_add, ih]

theorem firmProfit_eq (fp : FiniteProjectionStream W eval) (enum : ℕ → ExprStrategy Φ ℚ)
    (hist : Market Φ ℚ) (n : ℕ) (V v : Φ → ℚ) :
    firmProfit fp enum hist n V v = portfolioProfit (fun _ => V) (fun _ : Unit => v)
      (tradingFirmDay fp enum hist n V) () n := by
  simp only [firmProfit, cutoff_eq, tradingFirmDay, profit_sum, portfolioProfit_add,
    portfolioProfit_smul, budgeterPort, damping_eq, flow_eq]
  simp only [portfolioProfit, spliceMarket_self]

/-- The damping coefficients depend on the candidate and the entire joint
projection, but not on which valuation will ultimately price this portfolio.
Compute them once per candidate, before ranging over settlement values. -/
@[noinline] def prepare (fp : FiniteProjectionStream W eval) (enum : ℕ → ExprStrategy Φ ℚ)
    (hist : Market Φ ℚ) (n : ℕ) (V : Φ → ℚ) : List (ℚ × DayStrategy Φ ℚ) :=
  let c := cutoff enum n
  (List.range (n+1)).map fun k =>
    let S := enum k
    let w := (1/2 : ℚ)^(k+1)
    let capital := (∑ b ∈ Finset.range (c+1),
      w * (1/2 : ℚ)^(b+1) * damping fp S k (↑(b+1 : ℕ)) hist n V) + w * (1/2 : ℚ)^(c+1)
    (capital, S.day n)

def preparedProfit (positions : List (ℚ × DayStrategy Φ ℚ)) (P : Market Φ ℚ) (n : ℕ)
    (v : Φ → ℚ) : ℚ :=
  (positions.map fun p => p.1 * flow p.2 P n v).sum

private theorem sum_range_eq (f : ℕ → ℚ) (N : ℕ) :
    ((List.range N).map f).sum = ∑ i ∈ Finset.range N, f i := by
  induction N with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

theorem preparedProfit_eq (fp : FiniteProjectionStream W eval) (enum : ℕ → ExprStrategy Φ ℚ)
    (hist : Market Φ ℚ) (n : ℕ) (V v : Φ → ℚ) :
    preparedProfit (prepare fp enum hist n V) (spliceMarket hist n V) n v =
      firmProfit fp enum hist n V v := by
  simp only [preparedProfit, prepare, List.map_map, sum_range_eq, Function.comp_apply,
    firmProfit, add_mul, Finset.sum_mul, mul_assoc]

/-- Test a candidate against every possible joint valuation on the active claims. -/
def passes (fp : FiniteProjectionStream W eval) (enum : ℕ → ExprStrategy Φ ℚ)
    (hist : Market Φ ℚ) (n : ℕ) (V : Φ → ℚ) : Bool :=
  let positions := prepare fp enum hist n V
  decide (∀ v ∈ fp.proj n (tradingFirmClaims enum n),
    preparedProfit positions (spliceMarket hist n V) n v ≤ (1/2 : ℚ)^(n+1))

/-- A successful check is necessary and sufficient for the per-day market maker
bound on the given stream, even when many worlds share one projection. -/
theorem passes_iff (fp : FiniteProjectionStream W eval) (enum : ℕ → ExprStrategy Φ ℚ)
    (hist : Market Φ ℚ) (n : ℕ) (V : Φ → ℚ) :
    passes fp enum hist n V = true ↔
      ∀ w ∈ W.atDay n, portfolioProfit (fun _ => V) eval
        (tradingFirmDay fp enum hist n V) w n ≤ (1/2 : ℚ)^(n+1) := by
  have hs := tradingFirmDay_support_subset fp enum hist n V
  simp only [passes, decide_eq_true_eq, preparedProfit_eq]
  constructor
  · intro h w hw
    obtain ⟨v, hv, heq⟩ := fp.proj_complete n _ w hw
    rw [portfolioProfit_eq_of_eq_on_support hs heq, ← firmProfit_eq]
    exact h v hv
  · intro h v hv
    obtain ⟨w, hw, heq⟩ := fp.proj_sound n _ v hv
    rw [firmProfit_eq, ← portfolioProfit_eq_of_eq_on_support hs heq]
    exact h w hw

end Rati.LogicalInduction.Proposer

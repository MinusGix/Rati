/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.BranchExpertsMajority
import Rati.LogicalInduction.BranchTrained

/-!
# Compiling a finite predictor ensemble into prices

Feed the majority rule back its own simulated bits to publish a dyadic
price. Neither the identity of a good expert nor its error budget is an
input. Even at a finite horizon the wealth guarantee uses only mistakes
already made, so the comparator can be chosen after seeing that prefix.
-/

namespace Rati.LogicalInduction.Branching.Odds

open Universal Universal.Interval

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {g : Rule Bool} {x : Path} {n d : ℕ}

/-- A prefix bound needs no assumption about future mistakes. Complete
the history by following the predictor from now on. Public prices and
the possible worlds through the horizon stay unchanged. -/
theorem ahead_prefix (online : Online g) (bound : errors g x n ≤ d) (k : ℕ)
    (T : Trader Unit R)
    (risk : ∀ j ≤ n, ∀ w ∈ (stream R x).atDay j,
      -1 ≤ worldProfit (ahead R g k x) payoff T w j) (w : R) (hw : w ∈ (stream R x).atDay n) :
    worldProfit (ahead R g k x) payoff T w n ≤ 6 * (1 + (1 / 4 : R) ^ k) * 5 ^ d - 1 := by
  let y := rollout g x n
  have pre : Same y x n := rollout_agrees g x n
  have now := (errors_online online y x n pre).le.trans bound
  have fits (j : ℕ) : errors g y j ≤ d := by
    rcases le_total j n with early | late
    · exact (errors_mono g y early).trans now
    induction late with
    | refl => exact now
    | @step i hi ih =>
      have hit : g y i = y i := (rollout_follows online x hi).symm
      rwa [errors_succ, ite_eq_left hit, Nat.add_zero]
  have same (j : ℕ) (hj : j ≤ n) : (stream R y).atDay j = (stream R x).atDay j :=
    (prefix_iff_interval R).mp (pre.mono hj)
  have profit (j : ℕ) (hj : j ≤ n) (v : R) :
      worldProfit (ahead R g k y) payoff T v j = worldProfit (ahead R g k x) payoff T v j := by
    apply Finset.sum_congr rfl
    intro i hi
    have le := (Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hj
    simp only [dayProfit, profit_value, ahead_online online k y x i (pre.mono le)]
  rw [← profit n le_rfl w]
  refine ahead_wealth online fits k T (by simp) n ?_ w (by rwa [same n le_rfl])
  intro j hj v hv
  rw [profit j hj]
  exact risk j hj _ (by rwa [same j hj] at hv)

end Rati.LogicalInduction.Branching.Odds

namespace Rati.LogicalInduction.Branching.Experts

open Universal Universal.Interval Odds Effective

variable {ι : Type*} [Fintype ι] {f : ι → Rule Bool} {π : ι → ℚ}
    {j : ι} {x : Path} {d b : ℕ}

/-- Run the vote on a literal list of observations. The arbitrary
continuation supplied by `unpack` never affects online experts. -/
def program (f : ι → Rule Bool) (π : ι → ℚ) (v : List Bool) : Bool :=
  vote f π (unpack v) v.length

theorem drive_program (online : ∀ j, Online (f j)) (π : ι → ℚ) :
    drive (program f π) = vote f π := by
  funext x n
  rw [drive, program, length_history]
  exact vote_online online π _ _ _ (unpack_same x n)

/-- A finite bit string determining the quote. The argument `k` selects
how many additional future bits to simulate. -/
def code (f : ι → Rule Bool) (π : ι → ℚ) (k : ℕ) := codeAhead (program f π) k

def market (R : Type*) [Field R] (f : ι → Rule Bool) (π : ι → ℚ) (k : ℕ) :
    Rule (Unit → R) := posted R (code f π k)

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

theorem market_online (R : Type*) [Field R] (f : ι → Rule Bool) (π : ι → ℚ) (k : ℕ) :
    Online (market R f π k) := posted_online _

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem market_eq (online : ∀ j, Online (f j)) (π : ι → ℚ) (k : ℕ) :
    market R f π k = ahead R (vote f π) k := by
  rw [market, code, postedAhead, drive_program online]

/-- The posted quote reveals exactly the learned decision, independently
of how many extra simulation steps were taken. -/
theorem read_market (online : ∀ j, Online (f j)) (π : ι → ℚ) (k : ℕ) :
    readPrice (market R f π k) = vote f π := by
  rw [market_eq online]
  funext x i
  let y := rollout (vote f π) x i
  have pre : Same y x i := rollout_agrees _ _ _
  have rule := vote_online online π
  have bit : y i = vote f π x i := (rollout_follows rule x le_rfl).trans (rule _ _ i pre)
  have h := side (by omega : i < i + (i + k + 1)) (possible R y _)
  rw [center_online R _ _ i pre, bit] at h
  have pos := radius_pos R i
  change decide (center R x i ≤ center R y (i + (i + k + 1))) = vote f π x i
  cases e : vote f π x i <;> simp [e] at h ⊢ <;> linarith

/-- A trader risking one up to this date is capped in terms of the
errors of any one expert up to this same date. -/
theorem prefix_wealth (online : ∀ j, Online (f j)) (nn : ∀ i, 0 ≤ π i)
    (pos : 0 < π j) (share : ∑ i, π i ≤ π j * 2 ^ b) (k n : ℕ) (T : Trader Unit R)
    (risk : ∀ i ≤ n, ∀ w ∈ (stream R x).atDay i,
      -1 ≤ worldProfit (market R f π k x) payoff T w i) (w : R) (hw : w ∈ (stream R x).atDay n) :
    worldProfit (market R f π k x) payoff T w n ≤
      6 * (1 + (1 / 4 : R) ^ k) * 5 ^ (5 * (b + errors (f j) x n) / 2) - 1 := by
  rw [market_eq online] at risk ⊢
  exact ahead_prefix (vote_online online π) (mistakes nn pos share f x n) k T risk w hw

/-- One rule, simultaneously against all traders. The comparison expert
may change with the horizon. -/
theorem wealth (online : ∀ j, Online (f j)) (nn : ∀ i, 0 ≤ π i)
    (best : ∀ n, ∃ j, 0 < π j ∧ (∑ i, π i) ≤ π j * 2 ^ b ∧ errors (f j) x n ≤ d)
    (k : ℕ) :
    WealthAt (stream R x) payoff (market R f π k x) 0
      (6 * (1 + (1 / 4 : R) ^ k) * 5 ^ (5 * (b + d) / 2) - 1) := by
  rw [market_eq online]
  refine ahead_wealth (vote_online online π) (fun n => ?_) k
  obtain ⟨j, pos, share, fit⟩ := best n
  exact (mistakes nn pos share f x n).trans (by omega)

/-- A single positive-prior expert with finitely many mistakes is enough,
even if its identity and the bound are unknown when prices are published. -/
theorem safe (online : ∀ j, Online (f j)) (nn : ∀ i, 0 ≤ π i)
    (pos : 0 < π j) (fit : ∀ n, errors (f j) x n ≤ d) (k : ℕ) :
    IsLogicalInductorStream (stream R x) payoff Set.univ (market R f π k x) := by
  obtain ⟨b, share⟩ := exists_share pos
  have cap := wealth (R := R) (x := x) (b := b) (d := d) online nn
    (fun n => ⟨j, pos, share, fit n⟩) k
  exact cap.protects fun i => finiteUpside_of_initial (tree R x).bounded i

end Rati.LogicalInduction.Branching.Experts

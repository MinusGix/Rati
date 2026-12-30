/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.BranchProgram

/-!
# A single causal trader against every online price rule

Day n starts with the first n bits public. The market posts its quote,
the trader takes the opposite side of the midpoint comparison, then the
environment reveals that same opposite bit. Ties send the bit left.
Both responses use a discontinuous test of today's price. This timing
does not fit a class requiring continuous current-price orders.

The trader can reconstruct the public prefix from past quotes on this
play. Thus even a price-only strategy fixed before choosing the market
suffices. The guarantees concern this endogenous path. They need no
surviving world and do not assert profits on arbitrary exogenous paths.
-/

namespace Rati.LogicalInduction.Branching.Causal

open Universal Universal.Interval Effective Finset

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {M : Rule (Unit → R)} {x : Path} {n : ℕ} {w : R}

def response (M : Rule (Unit → R)) : Rule Bool := fun x n => !(readPrice M x n)

omit [IsStrictOrderedRing R] in
theorem response_online (h : Online M) : Online (response M) :=
  fun x y n pre => congrArg (!·) (read_online h x y n pre)

def play (M : Rule (Unit → R)) : Path := rollout (response M) (unpack []) 0

omit [IsStrictOrderedRing R] in
theorem follows (h : Online M) (n : ℕ) : play M n = !(readPrice M (play M) n) :=
  rollout_follows (response_online h) (unpack []) (Nat.zero_le n)

omit [IsStrictOrderedRing R] in
theorem unique (h : Online M) (eq : ∀ n, x n = !(readPrice M x n)) : x = play M :=
  rollout_unique (response_online h) (fun _ hi => (Nat.not_lt_zero _ hi).elim) (fun i _ => eq i)

omit [IsStrictOrderedRing R] in
theorem play_computable {g : List Bool → Bool} (program : Computable g)
    (reads : readPrice M = drive g) : Computable (play M) := by
  have comp : Computable (fun v => !(g v)) :=
    (program.cond (.const false) (.const true)).of_eq fun v => by cases g v <;> rfl
  unfold play response
  rw [reads]
  exact (continue_computable comp).comp (.const []) .id

/-- Replay the public bits using the price tape alone. -/
def implied (P : Market Unit R) : Path := play (fun _ => P)

omit [IsStrictOrderedRing R] in
theorem replay (h : Online M) : implied (M (play M)) = play M :=
  (unique (M := fun _ => M (play M)) (fun _ _ _ _ => rfl) (follows (M := M) h)).symm

omit [IsStrictOrderedRing R] in
theorem bit (P : Market Unit R) (n : ℕ) :
    implied P n = !(guess P (implied P) n) :=
  follows (M := fun _ => P) (fun _ _ _ _ => rfl) n

noncomputable def trade (P : Market Unit R) : Trader Unit R :=
  fun n => stake R (implied P n) n

omit [IsStrictOrderedRing R] in
/-- The price-only implementation agrees with trading directly from
the observed prefix and current quote on every induced play. -/
theorem trade_eq (h : Online M) (n : ℕ) :
    trade (M (play M)) n = stake R (!(readPrice M (play M) n)) n := by
  rw [trade, replay h, follows h]

noncomputable def compound (P : Market Unit R) : Trader Unit R :=
  fun n => (9 / 8 : R) ^ n • trade P n

omit [IsStrictOrderedRing R] in
theorem trade_causal : IsCausal (trade (R := R)) := by
  intro P Q n tape
  have agree (i) (hi : i ≤ n) : implied P i = implied Q i := by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      have pre : Same (implied P) (implied Q) i := fun j hj => ih j hj (hj.le.trans hi)
      rw [bit P i, bit Q i, guess, guess, center_online R _ _ i pre, tape i hi]
  unfold trade
  rw [agree n le_rfl]

omit [IsStrictOrderedRing R] in
theorem compound_causal : IsCausal (compound (R := R)) := by
  intro P Q n tape
  unfold compound
  rw [trade_causal P Q n tape]

variable (P : Market Unit R)

/-- Today's stake risks one and earns a quarter on every later live world. -/
theorem position (i : ℕ) :
    UnitRisk (stream R (implied P)) payoff P i (trade P i) ∧
    ∀ n > i, ∀ w ∈ (stream R (implied P)).atDay n, 1 / 4 ≤ dayProfit P payoff (trade P) w i := by
  have miss : guess P (implied P) i ≠ implied P i :=
    fun eq => (Bool.eq_not_self _).mp (eq.trans (bit P i))
  refine ⟨stake_risk miss, fun n hi w hw => ?_⟩
  rw [dayProfit, profit_value]
  exact stake_gain miss ((stream R (implied P)).anti hi hw)

private theorem floor_bound (s : ℕ → R) (nn : ∀ i, 0 ≤ s i)
    (hw : w ∈ (stream R (implied P)).atDay n) :
    (∑ i ∈ range n, s i * (1 / 4)) - s n ≤
      worldProfit P payoff (fun i => s i • trade P i) w n := by
  rw [worldProfit, sum_range_succ, sub_eq_add_neg]
  simp only [dayProfit, portfolioProfit_smul]
  refine add_le_add (sum_le_sum fun i hi => ?_) ?_
  · exact mul_le_mul_of_nonneg_left ((position P i).2 n (mem_range.mp hi) w hw) (nn i)
  · simpa using mul_le_mul_of_nonneg_left ((position P n).1 w hw) (nn n)

theorem linear (hw : w ∈ (stream R (implied P)).atDay n) :
    (n : R) / 4 - 1 ≤ worldProfit P payoff (trade P) w n := by
  simpa [nsmul_eq_mul, div_eq_mul_inv] using floor_bound P (fun _ => 1) (fun _ => zero_le_one) hw

/-- Reinvest half the guaranteed return. Even after accounting for today's
open risk, every live world certifies exponential growth. -/
theorem exponential (hw : w ∈ (stream R (implied P)).atDay n) :
    (9 / 8 : R) ^ n - 2 ≤ worldProfit P payoff (compound P) w n := by
  have total : (∑ i ∈ range n, (9 / 8 : R) ^ i * (1 / 4)) = 2 * ((9 / 8 : R) ^ n - 1) := by
    clear hw
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih, pow_succ]; ring
  apply le_trans _ (floor_bound P (fun i => (9 / 8 : R) ^ i) (fun i => by positivity) hw)
  rw [total]
  exact le_of_eq (by ring)

variable [Archimedean R]

private theorem exploits {T : Trader Unit R}
    (bound : ∀ n, ∀ w ∈ (stream R (implied P)).atDay n,
      (n : R) / 8 - 1 ≤ worldProfit P payoff T w n) :
    ExploitsStream (stream R (implied P)) payoff P T := by
  refine ⟨⟨1, fun n w hw => le_trans ?_ (bound n w hw)⟩, fun b => ?_⟩
  · linarith [Nat.cast_nonneg (α := R) n]
  obtain ⟨n, large⟩ := exists_nat_gt (8 * (b + 1))
  exact ⟨n, _, possible R _ n, lt_of_lt_of_le (by linarith) (bound n _ (possible R _ n))⟩

/-- Both strategies are fixed independently of the online market. -/
theorem both_exploit (h : Online M) :
    ExploitsStream (stream R (play M)) payoff (M (play M)) (trade (M (play M))) ∧
    ExploitsStream (stream R (play M)) payoff (M (play M)) (compound (M (play M))) := by
  let Q := M (play M)
  have first : ExploitsStream (stream R (implied Q)) payoff Q (trade Q) := by
    apply exploits
    intro n w hw
    linarith [linear Q hw, Nat.cast_nonneg (α := R) n]
  have second : ExploitsStream (stream R (implied Q)) payoff Q (compound Q) := by
    apply exploits
    intro n w hw
    have grow := one_add_mul_le_pow (show (-2 : R) ≤ 1 / 8 by norm_num) n
    rw [show (1 : R) + 1 / 8 = 9 / 8 by norm_num] at grow
    linarith [exponential Q hw]
  rw [show implied Q = play M from replay h] at first second
  exact ⟨first, second⟩

end Rati.LogicalInduction.Branching.Causal

/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveTraderWitness
import Rati.LogicalInduction.EffectiveBarrier

/-!
# Enumerable winners without enumerable risk certificates

Each claim (k,x) can pay one. A loss of 1/(k+2) is possible, and the
loss can reach one if a finite computation reports x below its current
bound for k. Large risk-normalized gains therefore require x to pass
the final bound. All worlds are present on every date. Prices are zero.
-/

namespace Rati.LogicalInduction.Universal.Effective.Hidden

open Finset
open scoped Groups.Program

abbrev Claim := ℕ × ℕ
abbrev Outcome := Claim × ℕ × Bool

def worlds : WorldStream Outcome := .const Set.univ

def factor (w : Outcome) : ℚ :=
  if w.2.2 then 1
  else if w.1.2 < approx w.1.1 w.2.1 then -1 else -1 / (w.1.1 + 2 : ℚ)

def payoff (w : Outcome) (j : Claim) : ℚ := if j = w.1 then factor w else 0

open Primrec in
theorem factor_prim : Primrec factor := by
  have loss : Primrec (fun w : Outcome => -1 / (w.1.1 + 2 : ℚ)) := by
    refine (Groups.Program.mkRat_prim.comp (const (-1))
      (nat_add.comp (fst.comp fst) (const 2))).of_eq fun w => ?_
    simp [Rat.mkRat_eq_div]
  exact Primrec.ite (Primrec.eq.comp (snd.comp snd) (const true)) (const 1)
    (Primrec.ite (nat_lt.comp (snd.comp fst) (approx_prim.comp (fst.comp fst) (fst.comp snd)))
      (const (-1)) loss)

open Primrec in
theorem payoff_prim : Primrec₂ payoff :=
  Primrec.ite (Primrec.eq.comp snd (fst.comp fst)) (factor_prim.comp fst) (const 0)

theorem bounds (w : Outcome) : -1 ≤ factor w ∧ factor w ≤ 1 := by
  unfold factor
  split
  · norm_num
  split
  · norm_num
  rw [le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  have : 0 ≤ (w.1.1 : ℚ) := by positivity
  constructor <;> linarith

theorem attainable : Winners worlds payoff :=
  winners_of_worlds payoff_prim.to_comp (true_re _)

variable {T : Trader Claim ℚ} {B : ℚ} {n : ℕ}

private noncomputable def quantity (T : Trader Claim ℚ) (n : ℕ) (j : Claim) : ℚ :=
  (∑ i ∈ range (n + 1), T i) j

private theorem account (T : Trader Claim ℚ) (w : Outcome) (n : ℕ) :
    worldProfit 0 payoff T w n = quantity T n w.1 * factor w := by
  change worldProfit (fun _ => 0) payoff T w n = _
  rw [const_profit, profit_value]
  let H := ∑ i ∈ range (n + 1), T i
  have none : value (0 : Claim → ℚ) H = 0 := by simp [value]
  rw [none, sub_zero]
  change (∑ j ∈ H.support, H j * payoff w j) = H w.1 * factor w
  rw [sum_eq_single w.1]
  · simp [payoff]
  · intro j _ ne
    simp [payoff, ne]
  · intro absent
    rw [Finsupp.notMem_support_iff.mp absent, zero_mul]

private theorem can_win (j : Claim) : factor (j, 0, true) = 1 := rfl

private theorem downside (j : Claim) (safe : barrier j.1 ≤ j.2) (s : ℕ) :
    factor (j, s, false) = -1 / (j.1 + 2 : ℚ) := by
  simp [factor, not_lt.mpr ((approx_le _ _).trans safe)]

/-- Positive profits above a trader's known loss budget require a
large positive holding, even in a world paying a negative amount. -/
private theorem long (risk : ∀ w, -B ≤ worldProfit 0 payoff T w n)
    {w : Outcome} (gain : B < worldProfit 0 payoff T w n) :
    worldProfit 0 payoff T w n ≤ quantity T n w.1 := by
  have low := risk (w.1, 0, true)
  rw [account, can_win, mul_one] at low
  change -B ≤ quantity T n w.1 at low
  rw [account] at gain ⊢
  rcases le_total 0 (quantity T n w.1) with pos | neg
  · exact mul_le_of_le_one_right pos (bounds w).2
  have bad := mul_le_mul_of_nonpos_left (bounds w).1 neg
  linarith

private theorem beyond (pos : 0 < B) (risk : ∀ w, -B ≤ worldProfit 0 payoff T w n)
    {w : Outcome} {k : ℕ} (gain : (k + 2 : ℚ) * B < worldProfit 0 payoff T w n) :
    barrier k ≤ w.1.2 := by
  have step : B ≤ (k + 2 : ℚ) * B := le_mul_of_one_le_left pos.le
    (by linarith [Nat.cast_nonneg (α := ℚ) k])
  have high := gain.trans_le (long risk (step.trans_lt gain))
  have safe : barrier w.1.1 ≤ w.1.2 := by
    by_contra! lt
    obtain ⟨s, lost⟩ := (lt_barrier_iff ..).mp lt
    have drop : factor (w.1, s, false) = -1 := by simp [factor, lost]
    have low := risk (w.1, s, false)
    rw [account, drop, mul_neg_one] at low
    exact (step.trans_lt high).not_ge (neg_le_neg_iff.mp low)
  have low := risk (w.1, 0, false)
  rw [account, downside _ safe, ← mul_div_assoc, mul_neg_one,
    le_div_iff₀ (by positivity)] at low
  change -B * (w.1.1 + 2 : ℚ) ≤ -quantity T n w.1 at low
  refine le_trans (barrier_strict.monotone ?_) safe
  by_contra! lt
  have le : (w.1.1 : ℚ) ≤ k := Nat.cast_le.mpr lt.le
  have cmp := mul_le_mul_of_nonneg_right (add_le_add_left le (2 : ℚ)) pos.le
  linarith

theorem safe : IsLogicalInductorStream worlds payoff (schedules Claim) 0 := by
  rintro T ht ⟨⟨b, risk⟩, big⟩
  have free : Computable₂ (0 : Market Claim ℚ) := Computable.const (0 : ℚ)
  have known : REPred (fun x : ℕ × Outcome => x.2 ∈ worlds.atDay x.1) := true_re _
  obtain ⟨f, comp, gain⟩ := witnesses (W := worlds) (T := T) (P := 0) payoff_prim.to_comp
    free known ht big
  let B := |b| + 1
  let target (k : ℕ) := (k + 2 : ℚ) * B
  have aim : Computable target := Groups.Program.mul_prim.to_comp.comp
    (Groups.Program.add_prim.to_comp.comp natCast_prim.to_comp (Computable.const 2))
    (Computable.const B)
  have eff : Computable (fun k => (f (target k)).2.1.2) :=
    Computable.snd.comp (Computable.fst.comp (Computable.snd.comp (comp.comp aim)))
  obtain ⟨N, large⟩ := barrier_dominates _ eff
  have enough (n) (w : Outcome) : -B ≤ worldProfit 0 payoff T w n :=
    (neg_le_neg ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))).trans
      (risk n w trivial)
  exact (large N le_rfl).not_ge (beyond (by unfold B; positivity)
    (enough (f (target N)).1) (w := (f (target N)).2) (gain (target N)).2)

/-- An unrestricted trader has access to arbitrarily large one-day
reward ratios. A high-ratio position uses just one claim. -/
theorem not_unrestricted : ¬ IsLogicalInductorStream worlds payoff Set.univ 0 := by
  intro safeAll
  obtain ⟨i, K, _, deep⟩ := depth_of_li safeAll
  obtain ⟨k, large⟩ := exists_nat_gt K
  let j := (k, barrier k)
  let q := Finsupp.single j (k + 2 : ℚ)
  have risk (w : Outcome) (_ : w ∈ worlds.atDay i) :
      -1 ≤ portfolioProfit (fun _ => (0 : Claim → ℚ)) payoff q w 0 := by
    simp only [q, profit_value, value_single, Pi.zero_apply, mul_zero, sub_zero, payoff]
    by_cases eq : j = w.1
    · rw [ite_eq_left eq]
      obtain ⟨x, s, b⟩ := w
      change j = x at eq
      subst x
      cases b
      · rw [downside j le_rfl, ← mul_div_assoc, mul_div_cancel_left₀ _ (by positivity)]
      simp [factor]
      linarith [(Nat.cast_nonneg (α := ℚ) k)]
    rw [ite_eq_right eq, mul_zero]
    norm_num
  have high := deep i le_rfl q risk (j, 0, true) trivial
  simp only [q, profit_value, value_single, Pi.zero_apply, mul_zero, sub_zero, payoff, ite_true,
    can_win, mul_one] at high
  linarith

end Rati.LogicalInduction.Universal.Effective.Hidden

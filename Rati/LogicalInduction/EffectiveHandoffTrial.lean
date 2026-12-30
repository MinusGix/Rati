/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveHandoffBlockCash
import Rati.LogicalInduction.EffectiveHandoffCapitalDefs
import Rati.LogicalInduction.EffectiveRelayChoice

/-!
# Choosing the opening date and the two private questions

Wait for a listing that reaches the end of the requested block. The
digit requested from each private price is always the date itself.
Waiting also ensures the questions are sufficiently precise for the
actual balances at the start of this block.
-/

namespace Rati.LogicalInduction.Universal.Effective.Corner.Handoff

open Existence Adaptive Reader Finset
open Relay (stake lot stake_pos lot_pos one_le_stake Step)
variable {h : ℕ → ℕ} {P Q : Prices} {r k i j n : ℕ}

/-- Arbitrarily long advances beyond every finite prefix. -/
def Long (h : ℕ → ℕ) : Prop := ∀ N L, ∃ n ≥ N, n + L ≤ h n

def Limited (h : ℕ → ℕ) : Prop := ∃ H, ∀ n, h n ≤ n + H

theorem long_iff : Long h ↔ ¬ Limited h := by
  constructor
  · rintro many ⟨H, cap⟩
    obtain ⟨n, _, le⟩ := many 0 (H + 1)
    have := cap n
    omega
  intro wide N L
  unfold Limited at wide
  push Not at wide
  obtain ⟨n, lt⟩ := wide (L + (range N).sup h)
  refine ⟨n, le_of_not_gt ?_, by omega⟩
  intro early
  have := le_sup (f := h) (mem_range.mpr early)
  omega

/-- Total even on histories outside the unit cube. -/
def budget (a : Account) := if 0 < a.fee then a.fee else 1

theorem budget_pos (a : Account) : 0 < budget a := by
  unfold budget
  split
  · assumption
  exact one_pos

/-- The first threshold is the smallest. Select a common lower bound on
digit precision by taking the maximum of the finitely many requirements. -/
noncomputable def need (a : Account) (i : ℕ) :=
  Classical.choose (Relay.scaled_uniform (Tape.level_pos a.stage (budget_pos a) i))

noncomputable def precision (a : Account) :=
  (range (length a.stage)).sup (need a)

structure Block (h : ℕ → ℕ) where
  money : Account
  day : ℕ
  reach : day + length money.stage ≤ h day
  fine : precision money ≤ day

namespace Block

noncomputable def make (many : Long h) (a : Account) (N : ℕ) : Block h :=
  let x := many (max N (precision a)) (length a.stage)
  ⟨a, Classical.choose x, (Classical.choose_spec x).2,
    (le_max_right ..).trans (Classical.choose_spec x).1⟩

theorem make_late (many : Long h) (a : Account) (N : ℕ) : N ≤ (make many a N).day :=
  (le_max_left ..).trans
    (Classical.choose_spec (many (max N (precision a)) (length a.stage))).1

variable (q : Block h)

def stage := q.money.stage
def target := q.day + (middle q.stage + 1)
def date (i : ℕ) := q.day + i

theorem endpoint (hi : i < length q.stage) : q.date i ≤ q.target := by
  unfold date target
  unfold length at hi
  omega

theorem listed : q.target ≤ h q.day := by
  have le := q.reach
  change q.day + length q.stage ≤ _ at le
  unfold target
  unfold length at le
  omega

theorem later (i : ℕ) : q.day ≤ q.date i := Nat.le_add_right ..

theorem order : StrictMono q.date := fun _ _ lt => Nat.add_lt_add_left lt _

noncomputable def choose (hi : i < length q.stage) :
    Relay.ScaledChoice (factor q.stage i) (q.date i) q.target q.stage
      (level q.stage (budget q.money) i) (q.date i) (q.date i) := by
  have fine : need q.money i ≤ q.date i :=
    (le_sup (f := need q.money) (mem_range.mpr hi)).trans (q.fine.trans (q.later i))
  exact Classical.choice
    ((Classical.choose_spec (Relay.scaled_uniform
      (Tape.level_pos q.stage (budget_pos q.money) i))) _ _ _ _ _ _ fine fine)

abbrev Feature := ExpressibleFeature Claim ℚ

noncomputable def orderAt (i : ℕ) (s z : Bool) : Feature :=
  if hi : i < length q.stage then
    if s then (q.choose hi).right z else (q.choose hi).left z
  else .const 0

theorem rank (i : ℕ) (s z : Bool) : (q.orderAt i s z).rank ≤ q.date i := by
  unfold orderAt
  split
  next hi =>
    cases s
    · exact (q.choose hi).rankLeft z
    exact (q.choose hi).rankRight z
  exact Nat.zero_le _

def observe (P : Prices) (i : ℕ) (s : Bool) :=
  digit (q.date i) (P (q.date i) (leg s (q.date i)))

noncomputable def tape (P : Prices) : Tape := fun i =>
  ⟨fun s => (q.orderAt i s (q.observe P i s)).eval P,
    fun s => if s then Relay.gap P (q.date i) (q.date i)
      else factor q.stage i * Relay.gap P (q.date i) q.target⟩

theorem valid (prices : UnitPrices P) : (q.tape P).Valid q.stage (budget q.money) := by
  intro i hi
  simp only [tape, orderAt, dite_eq_left hi]
  exact (q.choose hi).valid P prices

theorem tape_agree (same : ∀ n ≤ q.date i, P n = Q n) : q.tape P i = q.tape Q i := by
  have bit (s) : q.observe P i s = q.observe Q i s := by simp only [observe, same _ le_rfl]
  unfold tape
  refine congrArg₂ Relay.Record.mk (funext fun s => ?_) (funext fun s => ?_)
  · rw [bit s]
    exact (q.orderAt ..).eval_causal fun j hj => same j (hj.trans (q.rank ..))
  simp only [Relay.gap, same _ le_rfl]

end Block

end Rati.LogicalInduction.Universal.Effective.Corner.Handoff

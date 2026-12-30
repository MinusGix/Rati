/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveRelayPlay

/-!
# Two causal policies with one bit each

On a selected date each account trades its own multiple of a two-leg
spread. The calendar is fixed in advance. Every branch decision except
the one private bit can be made before seeing today's prices.
-/

namespace Rati.LogicalInduction.Universal.Effective.Corner.Relay

open Adaptive Reader Finset

namespace Plan

variable {h a b : ℕ → ℕ} {P Q : Prices} {r k i n : ℕ}
variable (p : Game h a b)

theorem index_eq {q : ℕ} (lo : p.start r ≤ n) (hi : n < p.start (r + 1))
    (lo' : p.start q ≤ n) (hi' : n < p.start (q + 1)) : r = q := by
  have u := p.inc.lt_iff_lt.mp (lo.trans_lt hi')
  have v := p.inc.lt_iff_lt.mp (lo'.trans_lt hi)
  omega

theorem cover (n : ℕ) : ∃ r, p.start r ≤ n ∧ n < p.start (r + 1) := by
  have existsNext : ∃ r, n < p.start (r + 1) := ⟨n, p.inc.id_le _⟩
  refine ⟨Nat.find existsNext, ?_, Nat.find_spec existsNext⟩
  generalize e : Nat.find existsNext = j
  cases j with
  | zero => rw [p.zero]; exact Nat.zero_le _
  | succ i =>
    have lt : i < Nat.find existsNext := e ▸ Nat.lt_succ_self _
    exact le_of_not_gt (Nat.find_min existsNext lt)

def Active (P : Prices) (n : ℕ) (v : ℕ × ℕ) :=
  v.2 ≤ p.last P v.1 ∧ p.date v.1 v.2 = n

theorem active_eq {v w : ℕ × ℕ} (left : p.Active P n v) (right : p.Active Q n w) : v = w := by
  have lt : p.date v.1 v.2 < p.start (v.1 + 1) :=
    p.earlier (left.1.trans_lt (p.last_lt _ _))
  have rt := p.earlier (right.1.trans_lt (p.last_lt _ _))
  have fr := p.index_eq ((p.early _ _).trans_eq left.2) (left.2 ▸ lt)
    ((p.early _ _).trans_eq right.2) (right.2 ▸ rt)
  exact Prod.ext fr ((p.order _).injective
    (left.2.trans (right.2.symm.trans (congrArg (fun q => p.date q w.2) fr.symm))))

theorem active_iff {v : ℕ × ℕ} (past : ∀ i < n, P i = Q i) :
    p.Active P n v ↔ p.Active Q n v := by
  by_cases eq : p.date v.1 v.2 = n
  · rw [← eq] at past
    exact and_congr_left fun _ => p.live_congr past
  simp [Active, eq]

noncomputable def post (P : Prices) (r i : ℕ) (s z : Bool) : DayStrategy Claim ℚ :=
  let x := p.account P r
  let order := ExpressibleFeature.mul (.const (x.scale s)) (p.orders r x.stage i s z)
  ⟨[(some (dest h (p.date r i) s), order), (none, .neg order)]⟩

open Classical in
noncomputable def output (P : Prices) (n : ℕ) (s z : Bool) : DayStrategy Claim ℚ :=
  if ex : ∃ v, p.Active P n v then
    p.post P (Classical.choose ex).1 (Classical.choose ex).2 s z
  else ⟨[]⟩

theorem output_on {v : ℕ × ℕ} (act : p.Active P n v) (s z : Bool) :
    p.output P n s z = p.post P v.1 v.2 s z := by
  have ex : ∃ u, p.Active P n u := ⟨v, act⟩
  rw [output, dite_eq_left ex, p.active_eq (Classical.choose_spec ex) act]

theorem output_off (idle : ¬ ∃ u, p.Active P n u) (s z : Bool) :
    p.output P n s z = ⟨[]⟩ := by rw [output, dite_eq_right idle]

theorem output_past (past : ∀ i < n, P i = Q i) (s z : Bool) :
    p.output P n s z = p.output Q n s z := by
  by_cases ex : ∃ v, p.Active P n v
  · obtain ⟨v, act⟩ := ex
    have future := (p.active_iff past).mp act
    have same := p.agree (r := v.1) fun i lt => past i
      (lt.trans_le ((p.early _ _).trans_eq act.2))
    rw [p.output_on act, p.output_on future]
    simp only [post, same]
  rw [p.output_off ex, p.output_off (fun ⟨v, hv⟩ => ex ⟨v, (p.active_iff past).mpr hv⟩)]

theorem output_rank (P : Prices) (n : ℕ) (s z : Bool) :
    (p.output P n s z).rank ≤ n := by
  by_cases ex : ∃ v, p.Active P n v
  · obtain ⟨v, act⟩ := ex
    rw [p.output_on act, ← act.2]
    simp [post, DayStrategy.rank, ExpressibleFeature.rank, p.rank]
  rw [p.output_off ex]
  exact Nat.zero_le _

theorem output_claim (P : Prices) (n : ℕ) (s z : Bool) (j : ℕ)
    (mem : some j ∈ (p.output P n s z).tradedClaims) : j = dest h n s := by
  by_cases ex : ∃ v, p.Active P n v
  · obtain ⟨v, act⟩ := ex
    rw [p.output_on act] at mem
    simpa [post, DayStrategy.tradedClaims, act.2] using mem
  simp [p.output_off ex, DayStrategy.tradedClaims] at mem

private def fill {n : ℕ} (hist : Fin n → Claim → ℚ) : Prices :=
  fun i => if lt : i < n then hist ⟨i, lt⟩ else 0

/-- The policy receives one private Boolean. Its order list is selected
from just that bit and the public history. -/
noncomputable def policy (s z : Bool) : Policy Claim where
  day n hist := p.output (fill hist) n s z
  causal n hist := p.output_rank (fill hist) n s z

theorem policy_claim (n : ℕ) (hist : Fin n → Claim → ℚ) (s z : Bool) (j : ℕ)
    (mem : some j ∈ ((p.policy s z).day n hist).tradedClaims) : j = dest h n s :=
  p.output_claim _ _ _ _ _ mem

theorem policy_day (P : Prices) (n : ℕ) (s z : Bool) :
    (p.policy s z).day n (fun i => P i.val) = p.output P n s z :=
  p.output_past (fun i lt => by simp [fill, lt]) _ _

noncomputable def run (P : Prices) (s : Bool) : Trader Claim ℚ :=
  fun n => (p.policy s (observe a b P n s)).toTrader P n

theorem run_eq (P : Prices) (s : Bool) (n : ℕ) :
    p.run P s n = (p.output P n s (observe a b P n s)).toPortfolio P := by
  rw [run, Policy.toTrader, p.policy_day]

end Plan
end Rati.LogicalInduction.Universal.Effective.Corner.Relay

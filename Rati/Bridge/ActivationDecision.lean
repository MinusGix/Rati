/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Bridge.ActivationMarket

/-!
# A decision audit using one comparison

Commit from the strict price history to a workload, a proposed trigger
and a rival. Compare today's quoted advantage with the advantage rebuilt
from today's signal gains and block fees. Fixed public incidence makes
this a linear portfolio with two trigger terms. The same critic can
change both triggers every day.

A tight allocation for the rival, checked *after* publication, makes the
comparison global. If today's trigger quotes favor the proposal, the
critic's loss bounds its squared regret against every trigger. The target
is optimality under the quoted primitives. It need not be optimality under
the realized workload, and a new winner selected after publication is
outside the scope of this particular comparison.
-/

namespace Rati.Bridge.ActivationDecision

open Rati.Math Rati.LogicalInduction Adaptive AdaptiveTests MovingClaims
open Activation
open ActivationMarket (Sheet)

variable {I S B : Type} {World : Type*}

/-- Each workload quotes its trigger table, signed gross gains in two
nonnegative parts and one fee per block, all at a common scale. -/
inductive Claim (I S B : Type)
  | trigger (i : I) (T : Finset S)
  | credit (i : I) (s : S)
  | debit (i : I) (s : S)
  | setup (i : I) (b : B)
  deriving DecidableEq

abbrev Prices (I S B : Type) := Claim I S B → ℚ

def gross (p : Prices I S B) (i : I) (s : S) := p (.credit i s) - p (.debit i s)
def fees (p : Prices I S B) (i : I) (b : B) := p (.setup i b)

variable [Fintype B] [DecidableEq S] (seen : I → B → Finset S)

def value (p : Prices I S B) (i : I) := net (seen i) (gross p i) (fees p i)

/-- Within each workload the offset cancels on taking differences. -/
def Consistent (p : Prices I S B) :=
  ∀ i T, p (.trigger i T) = p (.trigger i ∅) + value seen p i T

section Worlds

variable (sheets : World → I → Sheet B S)

def payout (w : World) : Prices I S B
  | .trigger i T => (sheets w i).value T
  | .credit i s => (sheets w i).scale * max ((sheets w i).gross s) 0
  | .debit i s => (sheets w i).scale * max (-(sheets w i).gross s) 0
  | .setup i b => (sheets w i).scale * (sheets w i).fee b

theorem payout_consistent (w : World) (fixed : ∀ i, (sheets w i).seen = seen i) :
    Consistent seen (payout sheets w) := by
  intro i T
  have signed (s : S) : gross (payout sheets w) i s =
      (sheets w i).scale * (sheets w i).gross s := by
    simp only [gross, payout, ← mul_sub]
    congr 1
    simp only [max_def]
    split_ifs <;> linarith
  simp only [payout, Sheet.value, net_empty, mul_zero, add_zero, value, fixed]
  simp only [net, signed, fees, payout, mul_sub, Finset.mul_sum]

variable [Fintype S]

theorem payout_unit (w : World) (h : ∀ i, (sheets w i).Affordable) (φ : Claim I S B) :
    0 ≤ payout sheets w φ ∧ payout sheets w φ ≤ 1 := by
  have budget (i) : (sheets w i).scale *
      ((∑ s, |(sheets w i).gross s|) + ∑ b, (sheets w i).fee b) ≤ 1 := by
    refine (h i).1.trans (le_trans (le_add_of_nonneg_right ?_) (h i).2)
    exact mul_nonneg (sheets w i).scale_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have part (i s) {q : ℚ} (hq : q ≤ |(sheets w i).gross s|) :
      0 ≤ (sheets w i).scale * max q 0 ∧ (sheets w i).scale * max q 0 ≤ 1 := by
    refine ⟨mul_nonneg (sheets w i).scale_nonneg (le_max_right _ _),
      le_trans (mul_le_mul_of_nonneg_left ?_ (sheets w i).scale_nonneg) (budget i)⟩
    refine le_trans (max_le hq (abs_nonneg _)) (le_trans ?_
      (le_add_of_nonneg_right (Finset.sum_nonneg fun b _ => (sheets w i).nonneg b)))
    exact Finset.single_le_sum (f := fun j => |(sheets w i).gross j|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ s)
  cases φ with
  | trigger i T => exact (sheets w i).value_unit (h i) T
  | credit i s => exact part i s (le_abs_self _)
  | debit i s => exact part i s (neg_le_abs _)
  | setup i b =>
    refine ⟨mul_nonneg (sheets w i).scale_nonneg ((sheets w i).nonneg b),
      le_trans (mul_le_mul_of_nonneg_left ?_ (sheets w i).scale_nonneg) (budget i)⟩
    exact le_trans (Finset.single_le_sum (fun j _ => (sheets w i).nonneg j) (Finset.mem_univ b))
      (le_add_of_nonneg_left (Finset.sum_nonneg (f := fun j => |(sheets w i).gross j|)
        fun _ _ => abs_nonneg _))

end Worlds

structure Comparison (I S : Type) where
  workload : I
  proposed : Finset S
  rival : Finset S

/-- Explicit lists keep the critic executable. No list of triggers is needed. -/
structure Listing (A : Type) [Fintype A] [DecidableEq A] where
  rows : List A
  unique : rows.Nodup
  complete : rows.toFinset = Finset.univ

private def diff {A : Type} [DecidableEq A] (T U : Finset A) (a : A) : ℚ :=
  (if a ∈ T then 1 else 0) - (if a ∈ U then 1 else 0)

private theorem sum_diff {A : Type} [DecidableEq A] [Fintype A] (L : Listing A)
    (T U : Finset A) (f : A → ℚ) :
    (L.rows.map fun a => diff T U a * f a).sum = (∑ a ∈ T, f a) - ∑ a ∈ U, f a := by
  rw [← List.sum_toFinset _ L.unique, L.complete]
  simp [diff, sub_mul, Finset.sum_sub_distrib, Finset.sum_ite_mem]

variable [Fintype S] [DecidableEq B] (signals : Listing S) (blocks : Listing B)

namespace Comparison

variable (r : Comparison I S) (p : Prices I S B)

def advantage := p (.trigger r.workload r.proposed) - p (.trigger r.workload r.rival)

def excessQuote :=
  r.advantage p - (value seen p r.workload r.proposed - value seen p r.workload r.rival)

def test : Test (Claim I S B) :=
  ⟨[(.trigger r.workload r.proposed, 1), (.trigger r.workload r.rival, -1)] ++
    signals.rows.map (fun s => (.credit r.workload s, diff r.rival r.proposed s)) ++
    signals.rows.map (fun s => (.debit r.workload s, diff r.proposed r.rival s)) ++
    blocks.rows.map (fun b => (.setup r.workload b,
      diff (active (seen r.workload) r.proposed) (active (seen r.workload) r.rival) b)),
    0, 1, zero_le_one⟩

theorem test_size :
    (r.test seen signals blocks).terms.length = 2 + 2 * Fintype.card S + Fintype.card B := by
  have size {A : Type} [Fintype A] [DecidableEq A] (L : Listing A) :
      L.rows.length = Fintype.card A := by
    rw [← List.toFinset_card_of_nodup L.unique, L.complete, Finset.card_univ]
  simp [test, size]
  omega

theorem test_quote : (r.test seen signals blocks).quote p = r.excessQuote seen p := by
  simp only [Test.quote, test, List.map_append, List.sum_append, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, List.map_map, Function.comp_def]
  rw [sum_diff signals _ _ (fun s => p (.credit r.workload s)),
    sum_diff signals _ _ (fun s => p (.debit r.workload s)),
    sum_diff blocks _ _ (fun b => p (.setup r.workload b))]
  simp only [excessQuote, advantage, value, net, gross, fees, Finset.sum_sub_distrib]
  ring

theorem balanced (h : Consistent seen p) :
    (r.test seen signals blocks).quote p = 0 := by
  rw [test_quote, excessQuote, advantage, h, h r.workload r.rival]
  ring

theorem valid (h : Consistent seen p) :
    (r.test seen signals blocks).quote p ≤ (r.test seen signals blocks).upper :=
  (r.balanced seen signals blocks p h).le

def regret := finMax (value seen p r.workload) - value seen p r.workload r.proposed

def checked (x : B → S → ℚ) : Bool :=
  decide (0 ≤ r.advantage p) &&
    check (seen r.workload) (gross p r.workload) (fees p r.workload) r.rival x

/-- A feasible allocation bounds every trigger simultaneously. Charge
only the part of its slack that the proposed quote lead does not cover.
A reversal of the quoted order increases the charge. -/
def allowance (x : B → S → ℚ) :=
  max 0 (dual (gross p r.workload) x - value seen p r.workload r.rival - r.advantage p)

omit [DecidableEq B] in
theorem regret_le {x : B → S → ℚ} (ok : Feasible (seen r.workload) (fees p r.workload) x) :
    r.regret seen p ≤ max 0 (r.excessQuote seen p) + r.allowance seen p x := by
  have upper : finMax (value seen p r.workload) ≤ dual (gross p r.workload) x :=
    finMax_le_iff.mpr (weak_duality _ _ _ ok)
  unfold regret excessQuote allowance
  exact le_trans (by linarith : _ ≤
    r.advantage p - (value seen p r.workload r.proposed - value seen p r.workload r.rival) +
      (dual (gross p r.workload) x - value seen p r.workload r.rival - r.advantage p))
    (add_le_add (le_max_right _ _) (le_max_right _ _))

omit [DecidableEq B] in
theorem checked_bound {x : B → S → ℚ} (ok : r.checked seen p x = true) :
    r.regret seen p ^ 2 ≤ (max 0 (r.excessQuote seen p)) ^ 2 := by
  obtain ⟨win, cert⟩ := Bool.and_eq_true_iff.mp ok
  have win' := of_decide_eq_true win
  have best : finMax (value seen p r.workload) ≤ value seen p r.workload r.rival :=
    finMax_le_iff.mpr (check_sound _ _ _ _ x cert)
  refine pow_le_pow_left₀ (sub_nonneg.mpr (le_finMax _ _)) (le_trans ?_ (le_max_right _ _)) 2
  unfold regret excessQuote
  linarith

end Comparison

abbrev Pick (I S B : Type) := (n : ℕ) → (Fin n → Prices I S B) → Comparison I S

def audit (pick : Pick I S B) : Audit (Claim I S B) := fun n h =>
  (pick n h).test seen signals blocks

def chosen (pick : Pick I S B) (P : Market (Claim I S B) ℚ) (n : ℕ) :=
  pick n (fun d => P d.val)

variable {W : WorldStream World} {eval : World → Prices I S B}
    {P : Market (Claim I S B) ℚ} (base : ℕ → Policy (Claim I S B))
    (pool : ℕ → Audit (Claim I S B)) (pick : Pick I S B)

theorem bounded_excess (live : ∀ n, (W.atDay n).Nonempty)
    (link : ∀ w ∈ W.atDay 0, Consistent seen (eval w))
    (li : Protected base pool W eval P)
    (registered : ∃ k, pool k = audit seen signals blocks pick) :
    ∃ C : ℚ, ∀ N, ∑ n ∈ Finset.range (N+1),
      (max 0 ((chosen pick P n).excessQuote seen (P n))) ^ 2 ≤ C := by
  obtain ⟨k, hk⟩ := registered
  have h := bounded base pool live li k (fun n w hw => by
    rw [hk, selected, audit]
    exact Comparison.valid _ _ _ _ _ (link w (W.anti (Nat.zero_le n) hw)))
  simp only [hk, selected, audit, Test.loss, Test.excess, Comparison.test_quote] at h
  simpa only [chosen, Comparison.test, sub_zero, one_mul] using h

/-- The receipt may be supplied after publication. The bound is uniform
over all receipts and counts just those days passing both checks. -/
theorem bounded_checked (live : ∀ n, (W.atDay n).Nonempty)
    (link : ∀ w ∈ W.atDay 0, Consistent seen (eval w))
    (li : Protected base pool W eval P)
    (registered : ∃ k, pool k = audit seen signals blocks pick) :
    ∃ C : ℚ, ∀ (x : ℕ → B → S → ℚ) N, ∑ n ∈ Finset.range (N+1),
      (if (chosen pick P n).checked seen (P n) (x n)
        then (chosen pick P n).regret seen (P n) ^ 2 else 0) ≤ C := by
  obtain ⟨C, h⟩ := bounded_excess seen signals blocks base pool pick live link li registered
  refine ⟨C, fun x N => le_trans (Finset.sum_le_sum fun n _ => ?_) (h N)⟩
  split
  · exact Comparison.checked_bound _ _ _ ‹_›
  · exact sq_nonneg _

/-- A successful comparison on every day gives a single bound on total
squared regret. No other trigger prices enter the audit. -/
theorem bounded_regret (live : ∀ n, (W.atDay n).Nonempty)
    (link : ∀ w ∈ W.atDay 0, Consistent seen (eval w))
    (li : Protected base pool W eval P)
    (registered : ∃ k, pool k = audit seen signals blocks pick)
    (success : ∀ n, ∃ x, (chosen pick P n).checked seen (P n) x = true) :
    ∃ C : ℚ, ∀ N, ∑ n ∈ Finset.range (N+1), (chosen pick P n).regret seen (P n) ^ 2 ≤ C := by
  choose x hx using success
  obtain ⟨C, h⟩ := bounded_checked seen signals blocks base pool pick live link li registered
  exact ⟨C, fun N => by simpa only [hx, ↓reduceIte] using h x N⟩

/-- With an approximate rival or a stale quote comparison, bound all
days by the same critic plus the observed squared allowances. -/
theorem bounded_approx (live : ∀ n, (W.atDay n).Nonempty)
    (link : ∀ w ∈ W.atDay 0, Consistent seen (eval w))
    (li : Protected base pool W eval P)
    (registered : ∃ k, pool k = audit seen signals blocks pick) :
    ∃ C : ℚ, ∀ (x : ℕ → B → S → ℚ),
      (∀ n, Feasible (seen (chosen pick P n).workload)
        (fees (P n) (chosen pick P n).workload) (x n)) →
      ∀ N, ∑ n ∈ Finset.range (N+1), (chosen pick P n).regret seen (P n) ^ 2 ≤ C +
        2 * ∑ n ∈ Finset.range (N+1), (chosen pick P n).allowance seen (P n) (x n) ^ 2 := by
  obtain ⟨C, h⟩ := bounded_excess seen signals blocks base pool pick live link li registered
  refine ⟨2*C, fun x ok N => le_trans ?_ (add_le_add
    (mul_le_mul_of_nonneg_left (h N) (by norm_num : (0 : ℚ) ≤ 2)) le_rfl)⟩
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun n _ => le_trans (pow_le_pow_left₀
    (sub_nonneg.mpr (le_finMax _ _)) ((chosen pick P n).regret_le seen (P n) (ok n)) 2) ?_
  nlinarith [sq_nonneg (max 0 ((chosen pick P n).excessQuote seen (P n)) -
    (chosen pick P n).allowance seen (P n) (x n))]

/-- Existence with a single additional critic repeated throughout the
audit slots. This does not force the precommitted triggers to pass the
checks. Only the conditional bound follows. -/
theorem single_market (W : WorldStream World) (tables : World → I → Sheet B S)
    (live : ∀ n, (W.atDay n).Nonempty)
    (unit : ∀ w ∈ W.atDay 0, ∀ i, (tables w i).Affordable)
    (fixed : ∀ w ∈ W.atDay 0, ∀ i, (tables w i).seen = seen i) :
    ∃ Q : Market (Claim I S B) ℚ, (∀ n φ, 0 ≤ Q n φ ∧ Q n φ ≤ 1) ∧
      Protected base (fun _ => audit seen signals blocks pick) W (payout tables) Q ∧
      ∃ C : ℚ, ∀ (x : ℕ → B → S → ℚ) N, ∑ n ∈ Finset.range (N+1),
        (if (chosen pick Q n).checked seen (Q n) (x n)
          then (chosen pick Q n).regret seen (Q n) ^ 2 else 0) ≤ C := by
  let single := fun _ : ℕ => audit seen signals blocks pick
  obtain ⟨Q, hQ, li⟩ := AdaptiveGraded.exists_market (bank base single)
    (W := W) (eval := payout tables) (fun w hw => payout_unit tables w (unit w hw))
  exact ⟨Q, hQ, li, bounded_checked seen signals blocks base single pick live
    (fun w hw => payout_consistent seen tables w (fixed w hw)) li ⟨0, rfl⟩⟩

end Rati.Bridge.ActivationDecision

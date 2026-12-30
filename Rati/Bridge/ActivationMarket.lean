/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Bridge.Activation
import Rati.LogicalInduction.AdaptiveBounds

/-!
# Market tests for first-use setup charges

A possible world gives a table for each workload. Within a table the
normalization must be common to all triggers. The market can quote both
trigger values and the setup cost shared by two triggers. Their relation
is pointwise, regardless of uncertainty about the underlying tables.

The price identities need not hold for arbitrary proposals, or exactly on
any given publication day. A registered critic can choose a new workload
and pair of triggers using the strict history of published prices.
-/

namespace Rati.Bridge.ActivationMarket

open Rati.LogicalInduction Adaptive AdaptiveTests MovingClaims Activation

variable {B S I : Type} {World : Type*}

/-- The signed gross margins and setup fees already include block weights.
A constant normalization across worlds keeps prices in comparable units. -/
structure Sheet (B S : Type) where
  seen : B → Finset S
  gross : S → ℚ
  fee : B → ℚ
  nonneg : ∀ b, 0 ≤ fee b
  scale : ℚ
  scale_nonneg : 0 ≤ scale
  offset : ℚ

/-- The workload identifier may distinguish dates, proof plans or populations. -/
abbrev Claim (I S : Type) := I × (Finset S ⊕ (Finset S × Finset S))

def trigger (i : I) (T : Finset S) : Claim I S := (i, .inl T)
def shared (i : I) (T U : Finset S) : Claim I S := (i, .inr (T, U))

variable [Fintype B] [DecidableEq B] [DecidableEq S]

namespace Sheet

variable (t : Sheet B S)

def value (T : Finset S) := t.offset + t.scale * net t.seen t.gross t.fee T

/-- A block contributes only when the two triggers both fire but no signal
common to them fires. -/
def saving (T U : Finset S) :=
  t.scale * ∑ b ∈ (active t.seen T ∩ active t.seen U) \ active t.seen (T ∩ U), t.fee b

omit [DecidableEq B] in
theorem supermodular (T U : Finset S) :
    t.value T + t.value U ≤ t.value (T ∪ U) + t.value (T ∩ U) := by
  unfold value
  linarith [mul_le_mul_of_nonneg_left
    (Activation.supermodular t.seen t.gross t.fee t.nonneg T U) t.scale_nonneg]

theorem gap (T U : Finset S) :
    t.value (T ∪ U) + t.value (T ∩ U) - (t.value T + t.value U) = t.saving T U := by
  unfold value saving
  rw [← complementarity t.seen t.gross]
  ring

omit [DecidableEq B] in
/-- The singleton gap measures a fee-weighted co-occurrence, even when
the two gross gains have different signs. -/
theorem singletons {x y : S} (hne : x ≠ y) :
    t.value {x, y} + t.value ∅ - (t.value {x} + t.value {y}) =
      t.scale * ∑ b with x ∈ t.seen b ∧ y ∈ t.seen b, t.fee b := by
  classical
  have h : ({x} : Finset S) ∩ {y} = ∅ := by
    ext s
    simp
    grind
  have eq : active t.seen {x} ∩ active t.seen {y} =
      Finset.univ.filter (fun b => x ∈ t.seen b ∧ y ∈ t.seen b) := by
    ext b
    simp
  have empty : active t.seen ∅ = ∅ := by simp [active]
  simpa only [saving, h, empty, eq, Finset.sdiff_empty, Finset.singleton_union] using
    t.gap {x} {y}

variable [Fintype S]

/-- Sufficient headroom for both kinds of claims, checkable without
enumerating triggers. -/
def Affordable : Prop :=
  t.scale * ((∑ s, |t.gross s|) + ∑ b, t.fee b) ≤ t.offset ∧
    t.offset + t.scale * (∑ s, |t.gross s|) ≤ 1

omit [DecidableEq B] in
theorem value_unit (h : t.Affordable) (T : Finset S) :
    0 ≤ t.value T ∧ t.value T ≤ 1 := by
  have gain := (Finset.abs_sum_le_sum_abs t.gross T).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T) fun s _ _ => abs_nonneg _)
  obtain ⟨lo, hi⟩ := abs_le.mp gain
  have c := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (active t.seen T))
    (f := t.fee) fun b _ _ => t.nonneg b
  have nc := Finset.sum_nonneg (s := active t.seen T) (f := t.fee) (fun b _ => t.nonneg b)
  unfold value net
  constructor
  · linarith [h.1, mul_le_mul_of_nonneg_left (sub_le_sub lo c) t.scale_nonneg]
  · linarith [h.2, mul_le_mul_of_nonneg_left ((sub_le_self _ nc).trans hi) t.scale_nonneg]

theorem saving_unit (h : t.Affordable) (T U : Finset S) :
    0 ≤ t.saving T U ∧ t.saving T U ≤ 1 := by
  unfold saving
  refine ⟨mul_nonneg t.scale_nonneg (Finset.sum_nonneg fun b _ => t.nonneg b), ?_⟩
  have pos := mul_nonneg t.scale_nonneg
    (Finset.sum_nonneg (s := Finset.univ) (f := fun s => |t.gross s|) fun s _ => abs_nonneg _)
  refine le_trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun b _ _ => t.nonneg b)
    t.scale_nonneg) ?_
  linarith [h.1, h.2]

end Sheet

def payout (sheets : World → I → Sheet B S) (w : World) : Claim I S → ℚ
  | (i, .inl T) => (sheets w i).value T
  | (i, .inr (T, U)) => (sheets w i).saving T U

theorem payout_unit [Fintype S] {sheets : World → I → Sheet B S} {w : World}
    (h : ∀ i, (sheets w i).Affordable) (φ : Claim I S) :
    0 ≤ payout sheets w φ ∧ payout sheets w φ ≤ 1 := by
  rcases φ with ⟨i, T | ⟨T, U⟩⟩
  · exact (sheets w i).value_unit (h i) T
  · exact (sheets w i).saving_unit (h i) T U

structure Comparison (I S : Type) where
  workload : I
  left : Finset S
  right : Finset S

namespace Comparison

variable (r : Comparison I S) (p : Claim I S → ℚ)

def gap :=
  p (trigger r.workload (r.left ∪ r.right)) + p (trigger r.workload (r.left ∩ r.right)) -
    (p (trigger r.workload r.left) + p (trigger r.workload r.right))

def disagreement := r.gap p - p (shared r.workload r.left r.right)

def inequality : Test (Claim I S) :=
  ⟨[(trigger r.workload r.left, 1), (trigger r.workload r.right, 1),
    (trigger r.workload (r.left ∪ r.right), -1), (trigger r.workload (r.left ∩ r.right), -1)],
    0, 1, zero_le_one⟩

def equation : Test (Claim I S) :=
  ⟨[(trigger r.workload (r.left ∪ r.right), 1), (trigger r.workload (r.left ∩ r.right), 1),
    (trigger r.workload r.left, -1), (trigger r.workload r.right, -1),
    (shared r.workload r.left r.right, -1)], 0, 1, zero_le_one⟩

theorem inequality_quote : r.inequality.quote p = -r.gap p := by
  simp [Test.quote, inequality, gap]
  ring

theorem equation_quote : r.equation.quote p = r.disagreement p := by
  simp [Test.quote, equation, disagreement, gap]
  ring

theorem valid (sheets : World → I → Sheet B S) (w : World) :
    r.inequality.quote (payout sheets w) ≤ r.inequality.upper := by
  rw [inequality_quote]
  exact neg_nonpos.mpr (sub_nonneg.mpr ((sheets w r.workload).supermodular r.left r.right))

theorem exact_quote (sheets : World → I → Sheet B S) (w : World) :
    r.equation.quote (payout sheets w) = r.equation.upper := by
  rw [equation_quote]
  exact sub_eq_zero.mpr ((sheets w r.workload).gap r.left r.right)

theorem squared :
    r.equation.loss p + r.equation.reverse.loss p = r.disagreement p ^ 2 := by
  rw [Test.loss_pair, equation_quote]
  change 1 * (r.disagreement p - 0) ^ 2 = _
  simp

end Comparison

abbrev Selector (I S : Type) := (n : ℕ) → (Fin n → Claim I S → ℚ) → Comparison I S

def chosen (s : Selector I S) (P : Market (Claim I S) ℚ) (n : ℕ) :=
  s n (fun d => P d.val)

def discrepancy (s : Selector I S) (P : Market (Claim I S) ℚ) (n : ℕ) :=
  (chosen s P n).disagreement (P n)

variable (base : ℕ → Policy (Claim I S)) (choose : ℕ → Selector I S)
  {W : WorldStream World} {P : Market (Claim I S) ℚ} {sheets : World → I → Sheet B S}

/-- A critic using just the four trigger prices. -/
def orderAudit (s : Selector I S) : Audit (Claim I S) := fun n h => (s n h).inequality

theorem bounded_violations (live : ∀ n, (W.atDay n).Nonempty)
    (li : Protected base (fun k => orderAudit (choose k)) W (payout sheets) P) (k : ℕ) :
    ∃ C : ℚ, ∀ N, ∑ n ∈ Finset.range (N+1),
      (max 0 (-(chosen (choose k) P n).gap (P n))) ^ 2 ≤ C := by
  have h := bounded base (fun i => orderAudit (choose i)) live li k
    (fun _ w _ => Comparison.valid _ sheets w)
  simp only [Test.loss, Test.excess, selected, orderAudit, Comparison.inequality_quote] at h
  simpa only [Comparison.inequality, chosen, sub_zero, one_mul] using h

/-- Two separate registered critics take opposite sides of the same
adaptively chosen equation. Neither sees the current price before choosing. -/
def audits (j : ℕ) : Audit (Claim I S) := fun n h =>
  let t := (choose (j / 2) n h).equation
  if j % 2 = 0 then t else t.reverse

@[simp] theorem even_test (k : ℕ) (n : ℕ) :
    selected (audits choose (2*k)) P n = (chosen (choose k) P n).equation := by
  simp [selected, audits, chosen]

@[simp] theorem odd_test (k : ℕ) (n : ℕ) :
    selected (audits choose (2*k+1)) P n = (chosen (choose k) P n).equation.reverse := by
  simp [selected, audits, chosen, show (2*k+1) / 2 = k by omega]

private theorem valid_side (j n : ℕ) (w : World) :
    (selected (audits choose j) P n).quote (payout sheets w) ≤
      (selected (audits choose j) P n).upper := by
  simp only [selected, audits]
  split
  · exact (Comparison.exact_quote _ sheets w).le
  · rw [Test.reverse_quote, Comparison.exact_quote]
    exact le_rfl

/-- A single bound for the total squared disagreement along each registered
path. No convergence of the selector or settlement of the workload is needed. -/
theorem bounded_disagreement (live : ∀ n, (W.atDay n).Nonempty)
    (li : Protected base (audits choose) W (payout sheets) P) (k : ℕ) :
    ∃ C : ℚ, ∀ N, ∑ n ∈ Finset.range (N+1), discrepancy (choose k) P n ^ 2 ≤ C := by
  have both (j) := bounded base (audits choose) live li j (fun n w _ => valid_side choose j n w)
  obtain ⟨a, ha⟩ := both (2*k)
  obtain ⟨b, hb⟩ := both (2*k+1)
  refine ⟨a + b, fun N => ?_⟩
  simpa only [even_test, odd_test, ← Finset.sum_add_distrib, Comparison.squared, discrepancy]
    using add_le_add (ha N) (hb N)

/-- Existence for arbitrary base policies and registered comparisons,
including an infinite workload vocabulary. -/
theorem exists_market [Fintype S] (W : WorldStream World)
    (tables : World → I → Sheet B S)
    (h : ∀ w ∈ W.atDay 0, ∀ i, (tables w i).Affordable) :
    ∃ Q : Market (Claim I S) ℚ, (∀ d φ, 0 ≤ Q d φ ∧ Q d φ ≤ 1) ∧
      Protected base (audits choose) W (payout tables) Q :=
  AdaptiveGraded.exists_market (bank base (audits choose)) (W := W) (eval := payout tables)
    (fun w hw => payout_unit (h w hw))

/-- For an explicitly checked finite projection market, start counting
when the second critic is active. The two audit indices are 2k and 2k+1.
The bank doubles these indices when interleaving with the base policies. -/
theorem prefix_disagreement [DecidableEq I] {N : ℕ}
    {fp : Existence.FiniteProjectionStream W (payout sheets)}
    (live : (W.atDay N).Nonempty)
    (ok : CheckedThrough fp (bank base (audits choose)) P N) (k : ℕ) :
    (∑ n ∈ Finset.range (N+1),
      if 2*(2*k+1) ≤ n then discrepancy (choose k) P n ^ 2 else 0) <
        12 * 4^(2*k) + 12 * 4^(2*k+1) := by
  have both (j) := checked_loss base (audits choose) ok live j
    (fun n _ w _ => valid_side choose j n w)
  refine lt_of_le_of_lt ?_ (add_lt_add (both (2*k)) (both (2*k+1)))
  unfold activeLoss
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun n _ => ?_
  rw [even_test, odd_test]
  by_cases active : 2*(2*k+1) ≤ n
  · simp only [active, show 2*(2*k) ≤ n by omega, ↓reduceIte, Comparison.squared, discrepancy]
    exact le_rfl
  · simp only [active, ↓reduceIte, add_zero]
    split
    · exact mul_nonneg (MovingClaims.Test.nonneg _) (sq_nonneg _)
    · exact le_rfl

end Rati.Bridge.ActivationMarket

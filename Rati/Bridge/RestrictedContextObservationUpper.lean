/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Bridge.RestrictedContextObservation

/-!
# Logarithmic observation order for Boolean record feasibility

For any positive observation order d, all panels of that size or smaller
determine record feasibility on every support of size at most 2^d. At the
endpoint the entire law need not be known. If the laws differ, any feasible
merger can be priced using equal weights on all rows of the other table.

The teacher distribution supplies observations only. The weights certifying
market feasibility are independent variables.
-/

namespace Rati.Bridge.RestrictedContext.Observation

open Finset
open Rati.LogicalInduction Rati.Math.Stiemke

variable {H K Q X Z M : Type}

def bit (b : Bool) : ℚ := if b then 1 else 0

def total (s : Sample H Q) (μ : H → ℚ) (i : Q) : ℚ :=
  ∑ w ∈ s.support, μ w * bit (s.table w i)

variable (s : Sample H (X × Z)) (store : X → M)

/-- The record must work for all queries under one positive weight vector. -/
def Feasible : Prop :=
  ∃ μ, (∀ w ∈ s.support, 0 < μ w) ∧ Reads store (total s μ)

def payoff (w : H) (i : X × Z) : ℚ := bit (s.table w i)

/-- The finite table test is exactly the market problem on its support. -/
theorem feasible_iff [Finite H] :
    Feasible s store ↔ Joint store (payoff s) (↑s.support) := by
  have eq : points (↑s.support) = s.support := Finset.ext (by simp)
  have repr (μ : H → ℚ) : aggregate (payoff s) (↑s.support) μ = total s μ := by
    funext i
    simp only [aggregate, eq, payoff, total]
  simp only [Feasible, Joint, repr, mem_coe]

theorem market_iff [Finite H] :
    SupportsOn store (payoff s) {.const (↑s.support)} ↔ Feasible s store := by
  simp only [supports_iff, Set.mem_singleton_iff, forall_eq, WorldStream.const_limit, feasible_iff]

private theorem balances_iff :
    Feasible s store ↔ ∃ μ, Balances s.support (gap (payoff s) (spread store)) μ := by
  have eq (μ : H → ℚ) (j : Test store Z) :
      (∑ w ∈ s.support, μ w * gap (payoff s) (spread store) j w) = 0 ↔
        total s μ (j.left, j.query) = total s μ (j.right, j.query) := by
    simp only [spread_gap, payoff, total, mul_sub, sum_sub_distrib, sub_eq_zero]
  constructor
  · rintro ⟨μ, pos, read⟩
    exact ⟨μ, pos, fun j => (eq μ j).mpr (read j.query j.same)⟩
  rintro ⟨μ, pos, h⟩
  exact ⟨μ, pos, fun z x y hit => (eq μ ⟨x, y, hit, z⟩).mp (h _)⟩

variable {s store} {t : Sample K (X × Z)}

/-- Identical profile supports preserve the obstruction, including its
strictly profitable row. Repetitions of a row are immaterial. -/
theorem Same.transfer (same : Same s t) (ok : Feasible s store) : Feasible t store := by
  rw [balances_iff] at ok ⊢
  by_contra no
  obtain ⟨u, _, c, bad⟩ := (not_exists_iff _ _).mp no
  obtain ⟨μ, pos, eq⟩ := ok
  have profit (x : H) (y : K) (e : s.table x = t.table y) :
      (∑ j ∈ u, c j * gap (payoff s) (spread store) j x) =
      ∑ j ∈ u, c j * gap (payoff t) (spread store) j y := by
    simp only [spread_gap, payoff, e]
  apply incompatible_on s.support (gap (payoff s) (spread store)) pos
    (s := u) (c := c) (fun i _ => eq i)
  constructor
  · intro x hx
    obtain ⟨y, hy, e⟩ := same.support x hx
    exact (profit x y e).trans_ge (bad.1 y hy)
  obtain ⟨y, hy, high⟩ := bad.2
  obtain ⟨x, hx, e⟩ := same.symm.support y hy
  exact ⟨x, hx, (profit x y e.symm).trans_gt high⟩

private theorem force {a : Sample H Q} {μ : H → ℚ} {i j : Q} {b : Bool}
    (pos : ∀ w ∈ a.support, 0 < μ w) (eq : total a μ i = total a μ j)
    (fixed : Constant a i b) : Constant a j b := by
  have same : ∀ w ∈ a.support, μ w * bit (a.table w i) = μ w * bit (a.table w j) := by
    cases b
    · refine (sum_eq_sum_iff_of_le (fun w hw => ?_)).mp eq
      rw [fixed w hw]
      cases a.table w j <;> simp [bit, (pos w hw).le]
    · have e : ∀ w ∈ a.support, μ w * bit (a.table w j) = μ w * bit (a.table w i) := by
        refine (sum_eq_sum_iff_of_le (fun w hw => ?_)).mp eq.symm
        rw [fixed w hw]
        cases a.table w j <;> simp [bit, (pos w hw).le]
      exact fun w hw => (e w hw).symm
  intro w hw
  have bit_eq := mul_left_cancel₀ (pos w hw).ne' (same w hw)
  rw [fixed w hw] at bit_eq
  cases e : a.table w j <;> cases b <;> simp_all only [bit, Bool.false_eq_true,
    ↓reduceIte, one_ne_zero, zero_ne_one]

private theorem Half.count {a : Sample H Q} {i : Q} (half : Half a i) :
    2 * total a (fun _ => 1) i = a.support.card := by
  have eq : total a (fun _ => 1) i = ((slice a i true).support.card : ℚ) := by
    simp [total, bit, slice]
  rw [eq, two_mul, ← Nat.cast_add, ← card_split a i, half]

private theorem const_total {a : Sample H Q} {i j : Q} {b : Bool}
    (fi : Constant a i b) (fj : Constant a j b) :
    total a (fun _ => 1) i = total a (fun _ => 1) j :=
  sum_congr rfl fun w hw => by rw [fi w hw, fj w hw]

variable {d : ℕ}

/-- At a genuine discrepancy only uniform row weights are needed to
transfer a feasible record. No recovery of the unknown joint law is used. -/
theorem uniform_of_difference (h : Agree s t (d + 1)) (diff : ¬ Same s t)
    (small : t.support.card ≤ 2 ^ (d + 1)) (ok : Feasible s store) :
    Reads store (total t (fun _ => 1)) := by
  obtain ⟨μ, pos, read⟩ := ok
  intro z x y hit
  let i := (x, z)
  let j := (y, z)
  have eq : total s μ i = total s μ j := read z hit
  have left {b} (fixed : Constant t i b) : total t (fun _ => 1) i = total t (fun _ => 1) j :=
    const_total fixed ((force pos eq (fixed.transfer h.symm)).transfer h)
  have right {b} (fixed : Constant t j b) : total t (fun _ => 1) i = total t (fun _ => 1) j :=
    const_total ((force pos eq.symm (fixed.transfer h.symm)).transfer h) fixed
  have diff' : ¬ Same t s := fun e => diff e.symm
  rcases rigid h.symm diff' small i with hi | hi | hi
  · exact left hi
  · exact left hi
  rcases rigid h.symm diff' small j with hj | hj | hj
  · exact right hj
  · exact right hj
  exact mul_left_cancel₀ (by norm_num : (2 : ℚ) ≠ 0) (hi.count.trans hj.count.symm)

theorem transfer (h : Agree s t (d + 1)) (small : t.support.card ≤ 2 ^ (d + 1))
    (ok : Feasible s store) : Feasible t store := by
  by_cases same : Same s t
  · exact same.transfer ok
  exact ⟨fun _ => 1, fun _ _ => zero_lt_one, uniform_of_difference h same small ok⟩

/-- On two supports of size at most 2^d, the observed laws of order d
determine feasibility of every proposed record for d at least one. -/
theorem upper (pos : 0 < d) (h : Agree s t d)
    (a : s.support.card ≤ 2 ^ d) (b : t.support.card ≤ 2 ^ d) :
    Feasible s store ↔ Feasible t store := by
  cases d with
  | zero => omega
  | succ _ => exact ⟨transfer h b, transfer h.symm a⟩

/-- The order identifies every feasibility verdict at a given support
budget. Both teachers use full-support probability distributions. -/
def Determines (h d : ℕ) : Prop :=
  ∀ {H K X Z M : Type} (s : Sample H (X × Z)) (t : Sample K (X × Z)) (store : X → M),
    s.support.card ≤ h → t.support.card ≤ h →
    (∑ w ∈ s.support, s.weight w) = 1 → (∑ w ∈ t.support, t.weight w) = 1 →
    Agree s t d → (Feasible s store ↔ Feasible t store)

theorem determines {h : ℕ} (pos : 0 < d) (small : h ≤ 2 ^ d) : Determines h d :=
  fun _ _ _ a b _ _ law => upper pos law (a.trans small) (b.trans small)

end Rati.Bridge.RestrictedContext.Observation

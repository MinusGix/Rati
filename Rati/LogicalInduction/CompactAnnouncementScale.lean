/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactAnnouncementOrders

/-!
# Scaling against finitely many marks

One continuous expression multiplies a whole order. Large
profitable marks saturate at the target. Negative marks close
the order off within the chosen tolerance. Nothing changes on
a nonnegative book unless a sample reaches the target.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Announcement

open BooleanFrontier
open Barrier (Solvent Family)
open Game (Funded Defeats Delayed Strategy High)
open Adaptive (Policy)
open Universal (FiniteUpside)

variable {Φ World C V I : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {D : ℕ → Set (Φ → ℚ)} {P Q H : Market Φ ℚ} {s : Set World}
  {p : Φ → ℚ} {a b : Gamble Φ ℚ} {n m i : ℕ} {c d K ε : ℚ}

open Game.Replay (Request request)

variable {x y : (Φ → ℚ) → ℚ} {L M : Request Φ} {z : Strategy Φ}

variable {T : Finset I} {h : I → (Φ → ℚ) → ℚ}

theorem Scalar.peak (T : Finset I) (marks : ∀ i, Scalar Φ (h i)) :
    ∃ f, Scalar Φ f ∧ ∀ p,
      0 ≤ f p ∧ (∀ i ∈ T, h i p ≤ f p) ∧ (0 < f p → ∃ i ∈ T, f p = h i p) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨_, .const 0, fun _ => by simp⟩
  | @insert i T miss ih =>
    obtain ⟨f, run, good⟩ := ih
    refine ⟨_, (marks i).max run, fun p => ?_⟩
    obtain ⟨nn, cap, hit⟩ := good p
    refine ⟨nn.trans (le_max_right ..), ?_, ?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl | mem
      · exact le_max_left ..
      exact (cap _ mem).trans (le_max_right ..)
    rcases le_total (f p) (h i p) with le | le
    · exact fun _ => ⟨i, mem_insert_self .., max_eq_left le⟩
    rw [max_eq_right le]
    intro pos
    obtain ⟨j, mem, eq⟩ := hit pos
    exact ⟨j, mem_insert_of_mem mem, eq⟩

theorem Scalar.limit_above (T : Finset I) (marks : ∀ i, Scalar Φ (h i)) (pos : 0 < K) :
    ∃ u, Scalar Φ u ∧ ∀ p, (0 < u p ∧ u p ≤ 1) ∧
      (∀ i ∈ T, u p * h i p ≤ K) ∧ (u p = 1 ∨ ∃ i ∈ T, u p * h i p = K) := by
  obtain ⟨f, run, good⟩ := peak T marks
  refine ⟨_, (run.mul (.const K⁻¹)).safeInv, fun p => ?_⟩
  obtain ⟨_, cap, hit⟩ := good p
  simp only [← div_eq_mul_inv]
  rcases le_or_gt (f p) K with le | high
  · rw [max_eq_left ((div_le_one pos).mpr le), div_one]
    exact ⟨⟨one_pos, le_rfl⟩, fun i hi => by rw [one_mul]; exact (cap i hi).trans le,
      .inl rfl⟩
  rw [max_eq_right ((one_le_div pos).mpr high.le), one_div, inv_div]
  have fp := pos.trans high
  obtain ⟨i, mem, eq⟩ := hit fp
  have last := div_mul_cancel₀ K fp.ne'
  exact ⟨⟨div_pos pos fp, (div_le_one fp).mpr high.le⟩,
    fun j hj => (mul_le_mul_of_nonneg_left (cap j hj) (div_pos pos fp).le).trans_eq last,
    .inr ⟨i, mem, by rw [← eq]; exact last⟩⟩

theorem Scalar.limit_below (T : Finset I) (marks : ∀ i, Scalar Φ (h i)) (pos : 0 < ε) :
    ∃ r, Scalar Φ r ∧ ∀ p, (0 ≤ r p ∧ r p ≤ 1) ∧
      (∀ i ∈ T, -ε ≤ r p * h i p) ∧ ((∀ i ∈ T, 0 ≤ h i p) → r p = 1) := by
  obtain ⟨f, run, good⟩ := peak T (h := fun i p => 0 - h i p)
    (fun i => (Scalar.const _).sub (marks i))
  refine ⟨_, (Scalar.const 0).max ((Scalar.const 1).sub (run.mul (.const ε⁻¹))),
    fun p => ?_⟩
  obtain ⟨nn, cap, hit⟩ := good p
  let r := Max.max 0 (1 - f p * ε⁻¹)
  have low : 0 ≤ r := le_max_left ..
  have le : r ≤ 1 := max_le zero_le_one
    (sub_le_self _ (mul_nonneg nn (inv_nonneg.mpr pos.le)))
  refine ⟨⟨low, le⟩, fun i hi => ?_, fun all => ?_⟩
  · change -ε ≤ r * h i p
    rcases low.eq_or_lt with zero | rp
    · rw [← zero, zero_mul]
      exact neg_nonpos.mpr pos.le
    have lt : f p < ε := by
      rw [← div_lt_one pos, div_eq_mul_inv]
      exact sub_pos.mp ((lt_max_iff.mp rp).resolve_left (lt_irrefl _))
    have lim := mul_le_of_le_one_left nn le
    have side := mul_le_mul_of_nonneg_left (cap i hi) low
    linarith only [side, lim, lt]
  have zero : f p = 0 := by
    apply le_antisymm _ nn
    by_contra! bad
    obtain ⟨j, mem, eq⟩ := hit bad
    linarith only [bad, eq, all j mem]
  simp [zero]

theorem scale_samples (T : Finset I) (marks : ∀ i, Scalar Φ (h i)) (pos : 0 < ε)
    (le : ε ≤ K) :
    ∃ x, Scalar Φ x ∧ ∀ p, (0 ≤ x p ∧ x p ≤ 1) ∧
      (∀ i ∈ T, -ε ≤ x p * h i p ∧ |x p * h i p| ≤ K) ∧
      ((∀ i ∈ T, 0 ≤ h i p) → x p = 1 ∨ ∃ i ∈ T, x p * h i p = K) := by
  obtain ⟨u, use, high⟩ := Scalar.limit_above T marks (pos.trans_le le)
  obtain ⟨r, run, low⟩ := Scalar.limit_below T (fun i => use.mul (marks i)) pos
  refine ⟨_, run.mul use, fun p => ?_⟩
  obtain ⟨⟨up, ul⟩, cap, hit⟩ := high p
  obtain ⟨⟨rp, rl⟩, floor, good⟩ := low p
  refine ⟨⟨mul_nonneg rp up.le, (mul_le_of_le_one_right rp ul).trans rl⟩, ?_, ?_⟩
  · intro i hi
    rw [mul_assoc]
    have lt := (mul_le_mul_of_nonneg_left (cap i hi) rp).trans
      (mul_le_of_le_one_left (pos.trans_le le).le rl)
    exact ⟨floor i hi, abs_le.mpr ⟨(neg_le_neg le).trans (floor i hi), lt⟩⟩
  intro nonneg
  rw [good fun i hi => mul_nonneg up.le (nonneg i hi), one_mul]
  exact hit

end Announcement

end Rati.LogicalInduction.Compact

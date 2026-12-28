/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.BinaryAlarm
import Rati.Learning.StreamStopping
import RatiSLTExamples.JointPoint

/-!
# A single sequential sign test for unknown decay

For scale s = m+1 use amplitude 1/s and a speed mesh of size 1/s⁵.
Only finitely many tests need to be consulted at each time.
The lifetime error guarantee holds for all speeds, even when the
total information is finite.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Ages.SignTest

open Rati.Learning Classification BinaryEvidence Waiting SpeedBand MeasureTheory Filter Set

def positive (x : ℝ) := decide (0 < x)

def grid (m : ℕ) := (m + 1) ^ 5

def rate (m : ℕ) (k : Fin (grid m + 1)) := (k.val : ℝ) / grid m

def reserve (δ : ℝ) (m : ℕ) := δ / ((m + 1 : ℝ) * (m + 2))

def budget (δ : ℝ) (m : ℕ) := reserve δ m / (grid m + 1 : ℝ)

def candidate (z : Bool) (m : ℕ) (k : Fin (grid m + 1)) :=
  path (sign z / (m + 1 : ℝ)) (rate m k)

def fires (δ : ℝ) (z : Bool) : Events := fun n a =>
  ∃ m : ℕ, m ≤ n ∧ ∃ k, alarm (candidate z m k) (budget δ m) n a

open Classical in
def rule (δ : ℝ) : Decision Bool Bool := fun n a =>
  if fires δ true n a then some true else if fires δ false n a then some false else none

def SafeAt (D : Decision Bool Bool) (δ b : ℝ) :=
  ∀ x : ℝ, |x| ≤ 1 → x ≠ 0 →
    (actions (x,b)).real (D.wrong (positive x)).ever ≤ δ

variable {δ x b : ℝ} {z : Bool} {n : ℕ} {a : Row n}

theorem reserve_pos (hδ : 0 < δ) (m : ℕ) : 0 < reserve δ m := by unfold reserve; positivity

theorem budget_pos (hδ : 0 < δ) (m : ℕ) : 0 < budget δ m :=
  div_pos (reserve_pos hδ m) (by positivity)

theorem reserve_sum (hδ : 0 < δ) : HasSum (reserve δ) δ := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun m => (reserve_pos hδ m).le)]
  have he (m : ℕ) :
      reserve δ m = δ * (1 / (m + 1 : ℝ)) - δ * (1 / ((↑(m+1) : ℝ) + 1)) := by
    rw [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two]
    unfold reserve
    field_simp
    ring
  simp_rw [he, Finset.sum_range_sub' (fun m : ℕ => δ * (1 / (m + 1 : ℝ)))]
  simpa using (tendsto_const_nhds (x := δ)).sub
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul δ)

theorem budget_sum (δ : ℝ) (m : ℕ) :
    HasSum (fun _ : Fin (grid m + 1) => budget δ m) (reserve δ m) := by
  convert hasSum_fintype (fun _ : Fin (grid m + 1) => budget δ m) using 1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one, budget]
  field_simp

theorem opposite (h : z ≠ positive x) : x * sign z ≤ 0 := by
  cases z <;> simp [positive,sign] at h ⊢ <;> linarith

theorem fires_safe (hδ : 0 < δ) (h : z ≠ positive x) (b : ℝ) :
    (actions (x,b)).real (PrefixEvent.ever (fires δ z)) ≤ δ := by
  let F (m : ℕ) : Events := fun n a => ∃ k, alarm (candidate z m k) (budget δ m) n a
  have hm (m : ℕ) : (actions (x,b)).real (PrefixEvent.ever (F m)) ≤ reserve δ m := by
    refine union_safe (F := fun k => alarm (candidate z m k) (budget δ m))
      (fun k => alarm_safe (fun i => ?_) (budget_pos hδ m)) (budget_sum δ m)
    change decay b (i+1) * x * (decay (rate m k) (i+1) * (sign z / (m+1 : ℝ))) ≤ 0
    rw [← mul_div_assoc, ← mul_div_assoc, mul_mul_mul_comm]
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
      (by unfold decay; positivity) (opposite h)) (by positivity)
  refine le_trans (measureReal_mono ?_) (union_safe (F := F) hm (reserve_sum hδ))
  rintro s ⟨j,m,_,k,hk⟩
  exact ⟨j,m,k,hk⟩

theorem wrong_fires (δ : ℝ) (z : Bool) :
    ((rule δ).wrong z).ever ⊆ PrefixEvent.ever (fires δ (!z)) := by
  rintro s ⟨n,w,hw,hn⟩
  refine ⟨n,?_⟩
  unfold rule at hw
  split_ifs at hw with ht hf
  · cases hw
    cases z <;> simp_all
  · cases hw
    cases z <;> simp_all

theorem rule_safe (hδ : 0 < δ) (b : ℝ) : SafeAt (rule δ) δ b :=
  fun x _ _ => (measureReal_mono (wrong_fires δ (positive x))).trans
    (fires_safe hδ (Bool.not_ne_self _) b)

theorem answers_of_fires (h : fires δ z n a) : (rule δ).answers n a := by
  unfold Decision.answers rule
  cases z <;> split_ifs <;> simp_all

end Rati.SLT.DiscountProbe.Ages.SignTest

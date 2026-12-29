/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.BatchJoint
import RatiSLTExamples.PanelPowers
import Rati.Learning.BinaryLinkExamples

/-!
# Sharp thresholds for polynomially weakening reports

At stage n, the total strength of ceil(n^β) links is their count
times n^(−λ). Local access adds the exponents needed for observation
and transmission. Joint access takes their maximum.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence LawFamily
open Experiments Real
open scoped ENNReal Topology

open BinaryLink

variable {α β γ l : ℝ} {k : ℕ} {Y : ℕ → Type*} [∀ i, Fintype (Y i)]
    {L : Links (powers α β) Y}

/-- The loss of total strength, as a power of the batch index. -/
def PowerLoss {α β : ℝ} {Y : ℕ → Type*} [∀ i, Fintype (Y i)]
    (L : Links (powers α β) Y) (l : ℝ) : Prop :=
  ∀ᶠ n in atTop, BinaryLink.total (L n) = ((powers α β).N n : ℝ) * decay l n

theorem PowerLoss.budget (h : PowerLoss L l) (hb : 0 < β) (k : ℕ) :
    Tendsto (fun n => BinaryLink.total (L n) * info n (decay α n) ^ k) atTop atTop ↔
      0 < β - l + (1 - 2 * α) * k := by
  let z := β - l + (1 - 2 * α) * k
  have hB : ∀ᶠ n : ℕ in atTop,
      let A := (n : ℝ) ^ z
      let B := BinaryLink.total (L n) * info n (decay α n) ^ k
      A ≤ B ∧ B ≤ 2 * A := by
    filter_upwards [eventually_ge_atTop 1, h] with n hn he
    have hp : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n from hn)
    have ha : (n : ℝ) ^ z = decay l n * (n : ℝ) ^ (β + (1 - 2 * α) * k) := by
      rw [decay, ← Real.rpow_add hp]; congr 1; unfold z; ring
    have hl : 0 ≤ decay l n := by unfold decay; positivity
    dsimp only
    rw [ha, he, mul_comm _ (decay l n), mul_assoc, mul_left_comm 2]
    exact ⟨mul_le_mul_of_nonneg_left (powers_budget α hb k hn).1 hl,
      mul_le_mul_of_nonneg_left (powers_budget α hb k hn).2 hl⟩
  constructor
  · intro ht
    by_contra! e
    obtain ⟨n, ⟨hn, hu⟩, hx⟩ := (((eventually_ge_atTop (1 : ℕ)).and hB).and
      (ht.eventually (eventually_gt_atTop 2))).exists
    have hh : (n : ℝ) ^ z ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
      (by exact_mod_cast hn) e
    exact hx.not_ge (hu.2.trans (by linarith))
  intro hp
  exact tendsto_atTop_mono' _ (hB.mono fun _ hu => hu.1)
    ((tendsto_rpow_atTop hp).comp tendsto_natCast_atTop_atTop)

theorem PowerLoss.grows (h : PowerLoss L l) (hb : 0 < β) :
    Tendsto (fun n => BinaryLink.total (L n)) atTop atTop ↔ l < β := by
  simpa [sub_pos] using h.budget hb 0

def observationCost (α : ℝ) (k : ℕ) := (k : ℝ) * max 0 (2 * α - 1)

private theorem cost_iff (b α : ℝ) (k : ℕ) :
    observationCost α k < b ↔ 0 < b ∧ 0 < b + (1 - 2 * α) * k := by
  rw [observationCost, mul_max_of_nonneg _ _ (Nat.cast_nonneg k), mul_zero, max_lt_iff]
  exact and_congr_right fun _ => by constructor <;> intro h <;> linarith

theorem PowerLoss.local_order (h : PowerLoss L l) (hb : 0 < β) (k : ℕ) :
    LinkAvailable (powers α β) L k ↔ l + observationCost α k < β := by
  rw [LinkAvailable, and_iff_right ((powers_length _ _).eventually (eventually_ge_atTop k)),
    linkEnough_iff, h.grows hb]
  change (_ ∧ Tendsto (fun n => BinaryLink.total (L n) * info n (decay α n) ^ k)
    atTop atTop) ↔ _
  rw [h.budget hb, add_comm l, ← lt_sub_iff_add_lt, cost_iff, sub_pos]

theorem PowerLoss.joint_order (h : PowerLoss L l) (hb : 0 < β) (k : ℕ) :
    JointAvailable (powers α β) L k ↔ max l (observationCost α k) < β := by
  rw [JointAvailable, Available,
    and_iff_right ((powers_length _ _).eventually (eventually_ge_atTop k)),
    powers_enough α hb, h.grows hb, max_lt_iff, cost_iff, and_iff_right hb, and_comm]

theorem PowerLoss.local_moment (h : PowerLoss L l) (ha : 0 < α) (hb : 0 < β) (hk : 0 < k) :
    Adaptive L (powers α β).individual (moment k) ↔ l + observationCost α k < β :=
  (adaptive_moment_iff (powers_vanish ha β) hk).trans (h.local_order hb _)

theorem PowerLoss.joint_moment (h : PowerLoss L l) (ha : 0 < α) (hb : 0 < β) (hk : 0 < k) :
    Joint L (powers α β).experiments (moment k) ↔ max l (observationCost α k) < β :=
  (joint_moment_iff (powers_vanish ha β) hk).trans (h.joint_order hb _)

end Rati.SLT.DiscountProbe.FreshPanel

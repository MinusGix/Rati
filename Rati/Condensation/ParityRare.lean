/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityRectangle

/-!
# Bounding all rare shared labels at once

On the most probable label, erase both reports. On all other labels keep
each report paired with the label. Submodularity for these two records
charges the rare outcomes using only their joint atom bound.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Converse
open Real

variable {E S : Type} [Fintype E] {μ : Law E} {n : Noise} {X Y : E → Report}

variable (s : E → S) (z : S)
open Classical in
private def erase (X : E → Report) (e : E) : S × Report :=
  (s e, if s e = z then (false, false) else X e)

omit [Fintype E] in
private theorem erase_common (X : E → Report) (e : E) (he : s e = z) :
    ∀ w, erase s z X w = erase s z X e ↔ s w = z := by
  intro w
  by_cases hw : s w = z <;> simp [erase, he, hw]

private theorem erase_rare (μ : Law E) (X : E → Report) (e : E) (he : s e ≠ z) :
    μ.mass (erase s z X) (erase s z X e) =
      μ.mass (fun w => (s w, X w)) (s e, X e) := by
  classical
  apply Finset.sum_congr rfl
  intro w _
  by_cases hw : s w = z <;> simp [erase, he, hw, Ne.symm he]

/-- Erasure merges just the report atoms with label z. -/
private theorem erase_cost (μ : Law E) (X : E → Report) :
    μ.H (fun w => (s w, X w)) - μ.H (erase s z X) =
      (∑ i, negMulLog (μ.mass (fun w => (s w, X w)) (z, i))) - negMulLog (μ.mass s z) := by
  classical
  let p := fun i => μ.mass (fun w => (s w, X w)) (z, i)
  have common (i : Report) : negMulLog (p i) =
      ∑ w, if s w = z ∧ X w = i then μ.p w * (-log (p i)) else 0 := by
    rw [negMulLog, neg_mul, ← mul_neg]
    conv_lhs => lhs; unfold p Law.mass
    simp only [Finset.sum_mul, ite_mul, zero_mul, Prod.mk.injEq]
  have last : negMulLog (μ.mass s z) =
      ∑ w, if s w = z then μ.p w * (-log (μ.mass s z)) else 0 := by
    rw [negMulLog, neg_mul, ← mul_neg]
    conv_lhs => lhs; unfold Law.mass
    simp only [Finset.sum_mul, ite_mul, zero_mul]
  change _ = (∑ i, negMulLog (p i)) - _
  simp_rw [common]
  rw [Finset.sum_comm, last, Law.H, Law.H, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro w _
  by_cases hw : s w = z
  · have mass : μ.mass (erase s z X) (erase s z X w) = μ.mass s z := by
      simp only [Law.mass, erase_common s z X w hw]
    simp [mass, hw, p]
  · simp [erase_rare s z μ X w hw, hw]

private theorem common_mass (μ : Law E) :
    1 - volume μ (fun w => s w ≠ z) / 4 = μ.mass s z := by
  rw [volume_compl μ (fun w => s w = z), volume_fibre]
  ring

private theorem row_mass (hx : Uniform μ X) (i : Report) :
    1 - row μ (fun w => s w ≠ z) X i = 4 * μ.mass (fun w => (s w, X w)) (z, i) := by
  rw [← volume_fibre, ← hx.volume_eq i, row, sub_eq_iff_eq_add]
  simp only [volume, ← Finset.sum_add_distrib, Prod.mk.injEq]
  apply Finset.sum_congr rfl
  intro w _
  by_cases h : s w = z <;> by_cases e : X w = i <;> simp [h, e]

private theorem side_cost (hx : Uniform μ X) (r : Rows μ (fun w => s w ≠ z) X) :
    4 * μ.given s X = r.sum F + 4 * μ.H (erase s z X) -
      4 * F (volume μ (fun w => s w ≠ z) / 4) - volume μ (fun w => s w ≠ z) * log 4 := by
  have uniform : μ.H X = log 4 := by
    simp only [Law.H, hx _, ← Finset.sum_mul, μ.p.sum_eq_one, one_div, log_inv, neg_neg, one_mul]
  have sum : ∑ i, μ.mass (fun w => (s w, X w)) (z, i) = μ.mass s z := by
    unfold Law.mass
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    by_cases h : s e = z <;> simp [h]
  rw [Law.given, uniform, r.sum_eq]
  simp only [F, row_mass s z hx, common_mass s z μ, negMulLog_mul]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum, ← Finset.mul_sum]
  have eq := erase_cost s z μ X
  have h := common_mass s z μ
  rw [show negMulLog 4 = -4 * log 4 from rfl]
  linarith only [eq, congrArg (· * log 4) h]

/-- The retained joint atoms are contained in single report pairs and
therefore have probability at most K/4, regardless of the label alphabet. -/
private theorem joint_cost (h : Table n μ X Y) (B : Bounds n) :
    4 * F (volume μ (fun w => s w ≠ z) / 4) -
      volume μ (fun w => s w ≠ z) * log (B.K / 4) ≤
      4 * μ.H (fun w => (erase s z X w, erase s z Y w)) := by
  classical
  let J := fun w => (erase s z X w, erase s z Y w)
  have common : F (volume μ (fun w => s w ≠ z) / 4) =
      ∑ w, if s w = z then μ.p w * (-log (μ.mass s z)) else 0 := by
    rw [F, common_mass, negMulLog, neg_mul, ← mul_neg]
    conv_lhs => lhs; unfold Law.mass
    simp only [Finset.sum_mul, ite_mul, zero_mul]
  change _ ≤ 4 * μ.H J
  rw [common, Law.H, volume, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro w _
  by_cases hw : s w = z
  · have eq : μ.mass J (J w) = μ.mass s z := by
      simp only [Law.mass, J, Prod.mk.injEq, erase_common s z X w hw, erase_common s z Y w hw,
        and_self]
    simp [hw, eq]
  · have cap : 4 * μ.mass J (J w) ≤ B.K := by
      rw [← volume_fibre]
      refine (volume_mono μ ?_).trans ((h.cap (X w) (Y w)).trans B.cap)
      intro v hv
      by_cases he : s v = z
      · exact (hw ((congrArg (fun j => j.1.1) hv).symm.trans he)).elim
      · simpa only [J, erase, he, hw, ↓reduceIte, Prod.mk.injEq, true_and] using
          And.intro (congrArg (fun j => j.1.2) hv) (congrArg (fun j => j.2.2) hv)
    have log_bound := log_le_log (μ.mass_pos J w)
      (show μ.mass J (J w) ≤ B.K / 4 by linarith only [cap])
    simp only [hw, ne_eq, not_false_eq_true, ↓reduceIte, mul_zero]
    linarith only [mul_le_mul_of_nonneg_left log_bound (μ.p.nonneg w)]

private theorem gain_bound (h : Table n μ X Y) (B : Bounds n)
    (r : Rows μ (fun w => s w ≠ z) X) (u : Rows μ (fun w => s w ≠ z) Y) :
    4 * (μ.H s - μ.given s X - μ.given s Y) ≤
      volume μ (fun w => s w ≠ z) * log (4 * B.K) +
      4 * F (volume μ (fun w => s w ≠ z) / 4) - r.sum F - u.sum F := by
  have sub := (μ.submodular_iff (f := erase s z X) (g := erase s z Y) (z := s)
    (fun _ _ he => congrArg Prod.fst he) (fun _ _ he => congrArg Prod.fst he)).1
  have joint := joint_cost s z h B
  rw [log_div B.pos.ne' (by norm_num)] at joint
  rw [log_mul (by norm_num) B.pos.ne']
  linarith only [side_cost s z h.first r, side_cost s z h.second u, sub, joint]

/-- A nonempty set of exceptional labels that is small in total forces
the joint excess alone strictly over budget. -/
theorem rare (h : Table n μ X Y) (B : Bounds n)
    (pos : 0 < volume μ (fun w => s w ≠ z)) (small : volume μ (fun w => s w ≠ z) ≤ B.d) :
    n.target < log 2 - binEntropy n.p + μ.given s X + μ.given s Y - μ.H s := by
  obtain ⟨r⟩ := sorted (fun w => s w ≠ z) h.first
  obtain ⟨u⟩ := sorted (fun w => s w ≠ z) h.second
  have joint := gain_bound s z h B r u
  have side := common_bound B r.toSide u.toSide small (r.overlap_le u h B)
  have strict := gain_lt B pos small
  unfold gain slack at strict
  linarith only [joint, side, strict]

end Rati.Condensation.NoisyParity.Converse

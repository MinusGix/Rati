/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityBinaryReserve

/-!
# Two ways to pay for a collision in a randomized record
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Binary
open Real Set Weak Weak.FlagBound Rati.Learning

namespace Channel

variable {n : Noise} {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
    (T : Channel n I J S)

theorem swap_room : T.swap.room = T.room := by
  have e : T.swap.P.expect (fun w => T.swap.d w * log (T.swap.grid.ratio w)) =
      T.P.expect (fun w => T.d w * log (T.grid.ratio w)) := by
    rw [show T.swap.P = T.grid.swap.P from rfl,T.grid.mean_swap]
    apply congrArg T.P.expect
    funext w
    rw [show T.swap.grid = T.grid.swap from rfl,T.grid.ratio_swap]
    rfl
  rw [room,room,swap_joint,swap_mass,e,show T.swap.swap = T from rfl,
    show T.swap.z = T.z from rfl]
  ring

/-- The entropy of a randomized cell is still available to pay for a
collision, even after the cost of the silent label has been removed. -/
theorem uncertainty (s : S) (w : I × J) :
    T.P w * negMulLog (T.law w s) ≤ T.defect s w := by
  have p : 0 < T.P w := (Axis.table n T.x T.y).pos w
  by_cases z : T.law w s = 0
  · simpa [defect,piece,z] using T.ref_nn s w
  have a : T.piece s w ≠ 0 := mul_ne_zero p.ne' z
  have b := (T.supported_ref a).ne'
  have k := sub_le_mul_log_div (T.piece_nn s w) (T.ref_nn s w) (fun _ => b)
  rw [log_div a b,piece,log_mul p.ne' z] at k
  rw [defect,log_div p.ne' b,piece,negMulLog]
  linarith only [k]

theorem defect_nn (s : S) (w : I × J) : 0 ≤ T.defect s w :=
  (mul_nonneg (T.P.nonneg _) (negMulLog_nonneg ((T.law w).nonneg s)
    (unit _ _).2)).trans (T.uncertainty s w)

theorem reserve_nn (s : S) : 0 ≤ T.reserve s := by
  rw [← defect_sum]
  exact Finset.sum_nonneg (fun _ _ => T.defect_nn _ _)

theorem room_nn : 0 ≤ T.room := by
  rw [room_eq]
  exact Finset.sum_nonneg (fun _ _ => T.reserve_nn _)

theorem one_reserve {s : S} (ne : s ≠ T.z) : T.reserve s ≤ T.room := by
  classical
  rw [room_eq]
  exact Finset.single_le_sum (f := T.reserve) (fun i _ => T.reserve_nn i)
    (Finset.mem_erase.mpr ⟨ne,Finset.mem_univ s⟩)

theorem two_reserves {s t : S} (hs : s ≠ T.z) (ht : t ≠ T.z) (ne : s ≠ t) :
    T.reserve s + T.reserve t ≤ T.room := by
  classical
  rw [room_eq,← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hs,Finset.mem_univ _⟩)]
  exact add_le_add le_rfl (Finset.single_le_sum (f := T.reserve) (fun i _ => T.reserve_nn i)
    (Finset.mem_erase.mpr ⟨ne.symm,Finset.mem_erase.mpr ⟨ht,Finset.mem_univ _⟩⟩))

theorem defect_le (s : S) (w : I × J) : T.defect s w ≤ T.reserve s := by
  rw [← defect_sum]
  exact Finset.single_le_sum (f := T.defect s)
    (fun i _ => T.defect_nn _ _) (Finset.mem_univ w)

/-- Use the log-sum inequality at half the product mass. -/
theorem defect_floor (s : S) (w : I × J) :
    T.ref s w / 2 - 0.6932 * T.P w ≤ T.defect s w := by
  have u : T.piece s w ≤ T.P w :=
    mul_le_of_le_one_right (T.P.nonneg _) (unit _ _).2
  by_cases a : T.piece s w = 0
  · rw [defect,a]
    linarith only [T.ref_nn s w,T.P.nonneg w]
  have c := T.supported_ref a
  have b := lt_of_le_of_ne (T.piece_nn s w) (Ne.symm a)
  have p := b.trans_le u
  have k := sub_le_mul_log_div b.le (half_pos c).le (fun _ => (half_pos c).ne')
  rw [log_div a (half_pos c).ne',log_div c.ne' two_ne_zero] at k
  rw [defect,log_div p.ne' c.ne']
  linarith only [k,u,mul_le_mul_of_nonneg_left ln_two.2 b.le,
    mul_le_mul_of_nonneg_left (log_le_log b u) b.le]

theorem common_label {s : S} {i : I} {j : J} {u K : ℝ} (ne : s ≠ T.z)
    (r : u ≤ T.line i s) (c : u ≤ T.swap.line j s) (p : 0 < u)
    (pos : 0 ≤ K) (bound : K * T.mass ≤ u * u) :
    T.x.marginal.p i * T.y.marginal.p j * K / 2 - 0.6932 * T.P (i,j) ≤ T.room := by
  have a : T.total s ≤ T.mass := by
    unfold mass
    linarith only [pair_le T.total ne]
  have b : 0 < T.total s := by
    rw [← mean_label]
    exact (mul_pos (T.x.marginal.pos i) (p.trans_le r)).trans_le
      (Finset.single_le_sum (f := fun k => T.x.marginal.p k * T.line k s)
        (fun k _ => mul_nonneg (T.x.marginal.p.nonneg _) ((T.line k).nonneg _))
        (Finset.mem_univ i))
  refine le_trans ?_ (((T.defect_floor s (i,j)).trans (T.defect_le s (i,j))).trans
    (T.one_reserve ne))
  refine sub_le_sub ?_ le_rfl
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    ((le_div_iff₀ b).mpr (((mul_le_mul_of_nonneg_left a pos).trans bound).trans
      (mul_le_mul r c p.le (p.le.trans r)))) (mul_nonneg (T.x.marginal.p.nonneg _)
        (T.y.marginal.p.nonneg _))) (by norm_num)

private theorem linear_floor {x y : ℝ} (p : 0 ≤ x) (a : x ≤ y) (b : y ≤ 1 - x) :
    0.693 * x ≤ negMulLog y := by
  have first : 0.693 * x ≤ negMulLog x := by
    rcases p.eq_or_lt with e|l
    · simp [← e]
    have h := log_le_log l (show x ≤ 2⁻¹ by linarith only [a,b])
    rw [log_inv] at h
    rw [negMulLog]
    linarith only [mul_le_mul_of_nonneg_left h p,mul_le_mul_of_nonneg_left ln_two.1 p]
  have last : 0.693 * x ≤ negMulLog (1 - x) := by
    have e := concaveOn_negMulLog.2 (mem_Ici.mpr (by norm_num : (0:ℝ) ≤ 2⁻¹))
      (mem_Ici.mpr zero_le_one) (show 0 ≤ 2*x by linarith)
      (show 0 ≤ 1-2*x by linarith) (by ring)
    simp only [smul_eq_mul,mul_one,negMulLog_one,mul_zero,add_zero] at e
    rw [show 2*x*2⁻¹+(1-2*x) = 1-x by ring,negMulLog,log_inv] at e
    linarith only [e,mul_le_mul_of_nonneg_left ln_two.1 p]
  exact between (concaveOn_negMulLog.subset Icc_subset_Ici_self (convex_Icc (0:ℝ) 1))
    p (sub_le_self _ p) ⟨a,b⟩ first last

/-- Distinct favorite labels. The less probable one in this cell can
be charged twice its mass times a lower bound on log two. -/
theorem split_label {s t : S} (hs : s ≠ T.z) (ht : t ≠ T.z) (ne : s ≠ t)
    (w : I × J) (le : T.law w s ≤ T.law w t) :
    T.P w * (1.386 * T.law w s) ≤ T.room := by
  have a := pair_le (T.law w) ne
  have b := linear_floor ((T.law w).nonneg s) le (by linarith only [a])
  have c := linear_floor ((T.law w).nonneg s) le_rfl (by linarith only [le,a])
  refine le_trans ?_ ((add_le_add ((T.uncertainty _ w).trans (T.defect_le s w))
    ((T.uncertainty _ w).trans (T.defect_le t w))).trans (T.two_reserves hs ht ne))
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (by linarith only [b,c]) (T.P.nonneg _)

end Channel

end Rati.Condensation.NoisyParity.Masks.Binary

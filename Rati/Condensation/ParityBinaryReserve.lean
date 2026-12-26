/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityBinaryChannel

/-!
# Exact cost of the shared record outside its most frequent label
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Binary
open Real Set Weak Weak.FlagBound Rati.Learning

namespace Channel

variable {n : Noise} {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
    (T : Channel n I J S)

/-- Part of a singleton cost paid by one label. -/
def charge (s : S) := T.x.marginal.p.expect (fun i => negMulLog (T.line i s))

/-- Residual cost of one label after removing its likelihood contribution. -/
def reserve (s : S) := T.charge s + T.swap.charge s - negMulLog (T.total s) +
  T.P.expect (fun w => T.law w s * log (T.grid.ratio w))

def room := T.joint - (information n + T.charge T.z + T.swap.charge T.z -
  negMulLog (1 - T.mass) - T.P.expect (fun w => T.d w * log (T.grid.ratio w)))

theorem cost_sum : ∑ s, T.charge s = T.cost := by
  simp only [charge,cost,entropy,ProbDist.expect,Finset.mul_sum]
  rw [Finset.sum_comm]

theorem total_reserve : ∑ s, T.reserve s = T.joint := by
  simp only [reserve,Finset.sum_add_distrib,Finset.sum_sub_distrib,cost_sum]
  have r : ∑ s, T.P.expect (fun w => T.law w s * log (T.grid.ratio w)) = information n := by
    rw [← T.grid.mean_info]
    simp only [ProbDist.expect]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum,← Finset.sum_mul,ProbDist.sum_eq_one,one_mul]
  rw [r,joint,entropy]
  ring

open Classical in
theorem room_eq : T.room = ∑ s ∈ Finset.univ.erase T.z, T.reserve s := by
  have h := T.total_reserve
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ T.z)] at h
  have k : T.P.expect (fun w => T.law w T.z * log (T.grid.ratio w)) +
      T.P.expect (fun w => T.d w * log (T.grid.ratio w)) = information n := by
    rw [← T.grid.mean_info,← ProbDist.expect_add]
    apply congrArg T.P.expect
    funext w
    unfold d
    ring
  rw [room,show 1 - T.mass = T.total T.z by unfold mass; ring]
  change T.charge T.z + T.swap.charge T.z - _ + _ + _ = _ at h
  linarith only [h,k]

def piece (s : S) (w : I × J) := T.P w * T.law w s

def ref (s : S) (w : I × J) := T.x.marginal.p w.1 * T.y.marginal.p w.2 *
  (T.line w.1 s * T.swap.line w.2 s / T.total s)

/-- The KL remainder also includes uncertainty inside the cell. -/
def defect (s : S) (w : I × J) := T.ref s w - T.piece s w +
    T.piece s w * log (T.P w / T.ref s w)

theorem pieces (s : S) : ∑ w, T.piece s w = T.total s := rfl

theorem refs (s : S) : ∑ w, T.ref s w = T.total s := by
  have e (w : I × J) : T.ref s w = (T.x.marginal.p w.1 * T.line w.1 s) *
      (T.swap.x.marginal.p w.2 * T.swap.line w.2 s) / T.total s := by
    unfold ref
    rw [show T.swap.x = T.y from rfl]
    ring
  simp only [e,← Finset.sum_div,Fintype.sum_prod_type,← Finset.mul_sum,← Finset.sum_mul]
  change T.x.marginal.p.expect (fun i => T.line i s) *
    T.swap.x.marginal.p.expect (fun j => T.swap.line j s) / T.total s = _
  rw [mean_label,mean_label,swap_total,mul_self_div_self]

theorem piece_nn (s : S) (w : I × J) : 0 ≤ T.piece s w :=
  mul_nonneg (T.P.nonneg _) ((T.law w).nonneg _)

theorem ref_nn (s : S) (w : I × J) : 0 ≤ T.ref s w :=
  mul_nonneg (mul_nonneg (T.x.marginal.p.nonneg _) (T.y.marginal.p.nonneg _))
    (div_nonneg (mul_nonneg ((T.line w.1).nonneg _) ((T.swap.line w.2).nonneg _))
      (T.total.nonneg _))

theorem supported {s : S} {w : I × J} (a : T.piece s w ≠ 0) :
    0 < T.total s ∧ 0 < T.line w.1 s ∧ 0 < T.swap.line w.2 s := by
  have p := lt_of_le_of_ne (T.piece_nn s w) (Ne.symm a)
  have c := pos_of_mul_pos_right p (T.P.nonneg _)
  refine ⟨p.trans_le ((Finset.single_le_sum (f := T.piece s)
    (fun i _ => T.piece_nn s i) (Finset.mem_univ w)).trans_eq (T.pieces s)),?_,?_⟩
  · exact (mul_pos (mul_pos (T.y.marginal.pos _) (T.grid.ratio_pos _)) c).trans_le
      (T.at_cell w.1 w.2 s)
  exact (mul_pos (mul_pos (T.x.marginal.pos _) (T.swap.grid.ratio_pos _)) c).trans_le
    (T.swap.at_cell w.2 w.1 s)

theorem supported_ref {s : S} {w : I × J} (a : T.piece s w ≠ 0) : 0 < T.ref s w := by
  obtain ⟨m,i,j⟩ := T.supported a
  exact mul_pos (mul_pos (T.x.marginal.pos _) (T.y.marginal.pos _)) (div_pos (mul_pos i j) m)

private theorem entry (s : S) (w : I × J) :
    T.piece s w * log (T.P w / T.ref s w) =
      T.piece s w * (log (T.grid.ratio w) + log (T.total s) -
        log (T.line w.1 s) - log (T.swap.line w.2 s)) := by
  by_cases eq : T.piece s w = 0
  · rw [eq,zero_mul,zero_mul]
  obtain ⟨m,i,j⟩ := T.supported eq
  have a := T.grid.ratio_pos w
  have b := mul_pos (T.x.marginal.pos w.1) (T.y.marginal.pos w.2)
  have p : 0 < T.P w := (Axis.table n T.x T.y).pos w
  have d : T.P w = T.x.marginal.p w.1 * T.y.marginal.p w.2 * T.grid.ratio w := rfl
  rw [log_div p.ne' (T.supported_ref eq).ne',ref,d,
    log_mul b.ne' a.ne',log_mul b.ne' (div_pos (mul_pos i j) m).ne',
    log_div (mul_pos i j).ne' m.ne',log_mul i.ne' j.ne']
  ring

private theorem by_line (s : S) :
    ∑ w, T.piece s w * log (T.line w.1 s) = -T.charge s := by
  rw [Fintype.sum_prod_type,charge,ProbDist.expect,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [← Finset.sum_mul,piece,← line_eq,negMulLog]
  ring

theorem defect_sum (s : S) : ∑ w, T.defect s w = T.reserve s := by
  have b : ∑ w, T.piece s w * log (T.swap.line w.2 s) = -T.swap.charge s := by
    rw [← T.swap.by_line]
    simp only [piece,mul_assoc]
    exact (Axis.swap n T.x T.y).expect
      (fun w => T.swap.law w s * log (T.swap.line w.1 s))
  have h : ∑ w, T.piece s w * log (T.grid.ratio w) =
      T.P.expect (fun w => T.law w s * log (T.grid.ratio w)) := by
    simp only [piece,ProbDist.expect,mul_assoc]
  simp only [defect,Finset.sum_add_distrib,Finset.sum_sub_distrib,refs,pieces,
    sub_self,zero_add,entry]
  simp only [mul_sub,mul_add,Finset.sum_add_distrib,Finset.sum_sub_distrib,by_line,b,h,
    ← Finset.sum_mul,pieces,reserve,negMulLog]
  ring

end Channel

end Rati.Condensation.NoisyParity.Masks.Binary

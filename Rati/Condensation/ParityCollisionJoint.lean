/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityCollisionTable
import Rati.Condensation.ParityFlagRectangle
import Rati.Condensation.ParityCorrelation

/-!
# The joint charge for a missed intersection

If the same rare label is a strict majority in both a row and a column,
its product reference mass is very large compared with the cell mass.
This pays for every collision charged by neither reader.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak
open Real Set Rati.Learning Cells

namespace Labeling

variable {n : Noise} {I J S : Type} [Fintype I] [Fintype J] (T : Labeling n I J S)

private def unpaid (w : I × J) :=
  T.x.marginal.p w.1 * T.y.marginal.p w.2 * T.E.majority w.1 * T.E.swap.majority w.2 *
    (1-T.pay w.1 w.2) * (1-T.swap.pay w.2 w.1)

private theorem unpaid_sum : ∑ w, T.unpaid w = T.missed := by
  have a := T.posX.ne'
  have b := T.posY.ne'
  change T.E.size ≠ 0 at a
  change T.E.swap.size ≠ 0 at b
  rw [Fintype.sum_prod_type,missed,ProbDist.expect,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [ProbDist.expect,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  change T.unpaid (i,j) = T.E.size * T.E.swap.size *
    (T.x.marginal.p i * T.E.majority i / T.E.size *
      (T.y.marginal.p j * T.E.swap.majority j / T.E.swap.size *
        ((1-T.pay i j)*(1-T.swap.pay j i))))
  unfold unpaid
  dsimp only
  field_simp

def defect (l : S) (w : I × J) :=
  let p := piece T.law T.s l
  p w * log (p w / reference p w) + (reference p w - p w)

private theorem piece_nn (l : S) (w : I × J) : 0 ≤ piece T.law T.s l w := by
  unfold piece
  split
  · exact T.law.p.nonneg w
  · exact le_rfl

theorem defect_sum (l : S) :
    ∑ w, T.defect l w = contribution (piece T.law T.s l) := by
  simp only [defect,Finset.sum_add_distrib,Finset.sum_sub_distrib,total_ref,
    sub_self,add_zero,contribution]

theorem defect_nn (l : S) (w : I × J) : 0 ≤ T.defect l w := by
  let p := piece T.law T.s l
  have hr : 0 ≤ row p w.1 := Finset.sum_nonneg (fun _ _ => T.piece_nn _ _)
  have hc : 0 ≤ col p w.2 := Finset.sum_nonneg (fun _ _ => T.piece_nn _ _)
  have ref : 0 ≤ reference p w := div_nonneg (mul_nonneg hr hc)
    (Finset.sum_nonneg (fun _ _ => T.piece_nn _ _))
  change 0 ≤ p w * log (p w / reference p w) + _
  have le := sub_le_mul_log_div (T.piece_nn l w) ref (fun ne =>
    (support p (T.piece_nn l) ((T.piece_nn l w).lt_of_ne ne.symm)).ne')
  change 0 ≤ p w * log (p w / reference p w) + (reference p w - p w)
  unfold p at *
  linarith only [le]

variable {K D : ℝ}

private theorem large_ref {u : ℝ} (nn : 0 ≤ u) {l : S} (w : I × J)
    (hl : T.s w = l) (other : l ≠ T.z)
    (a : u < T.prob w.1 l) (b : u < T.swap.prob w.2 l) (small : K * T.E.mass ≤ u * u)
    (pos : 0 ≤ K) :
    K * (T.x.marginal.p w.1 * T.y.marginal.p w.2) ≤ reference (piece T.law T.s l) w := by
  have px := T.x.marginal.pos w.1
  have v := T.y.marginal.pos w.2
  have m : T.law.mass T.s l ≤ T.E.mass := by
    apply Finset.sum_le_sum
    intro z _
    by_cases e : T.s z = l
    · simp [E,RareEvent.away,e,other,law,RareEvent.P]
    · simp only [e,↓reduceIte]
      exact mul_nonneg (T.law.p.nonneg z) (T.E.d_mem z).1
  have r : 0 < T.law.mass T.s l := (T.law.mass_pos_iff _ _).mpr ⟨w,hl⟩
  rw [reference,row_eq,col_eq]
  change _ ≤ _ / T.law.mass T.s l
  rw [le_div_iff₀ r]
  have k := mul_le_mul_of_nonneg_left (mul_le_mul a.le b.le nn (nn.trans a.le))
    (mul_pos px v).le
  linarith only [k,mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left m pos).trans small) (mul_pos px v).le]

theorem large_defect {u : ℝ} (nn : 0 ≤ u) (w : I × J) (other : T.s w ≠ T.z)
    (a : u < T.prob w.1 (T.s w)) (b : u < T.swap.prob w.2 (T.s w))
    (small : K * T.E.mass ≤ u * u) (pos : 0 < K)
    (margin : D ≤ K / 2 - 0.6932 * (1 + corr n)) :
    D * T.x.marginal.p w.1 * T.y.marginal.p w.2 ≤ T.defect (T.s w) w := by
  let p := piece T.law T.s (T.s w)
  let q := reference p w
  let m := T.x.marginal.p w.1 * T.y.marginal.p w.2
  have c : K*m ≤ q := T.large_ref nn w rfl other a b small pos.le
  have m0 : 0 < m := mul_pos (T.x.marginal.pos _) (T.y.marginal.pos _)
  have d : p w = T.law.p w := by simp [p,piece]
  have z : p w ≤ (1+corr n)*m := by
    rw [d,show T.law.p w = m * T.E.ratio w from rfl,mul_comm m]
    exact mul_le_mul_of_nonneg_right (T.E.ratio_mem w).2 m0.le
  have hp : 0 < p w := d.trans_gt (T.law.pos w)
  have hq : 0 < q := (mul_pos pos m0).trans_le c
  have k := sub_le_mul_log_div hp.le (half_pos hq).le (fun _ => (half_pos hq).ne')
  rw [log_div hp.ne' (half_pos hq).ne',log_div hq.ne' two_ne_zero] at k
  rw [mul_assoc D]
  change D*m ≤ p w * log (p w / q) + (q - p w)
  rw [log_div hp.ne' hq.ne']
  linarith only [k,z,c,mul_le_mul_of_nonneg_left ln_two.2 hp.le,
    mul_le_mul_of_nonneg_right margin m0.le]

private theorem defect_lower [Fintype S] (small : K * T.E.mass ≤ 1 / 4) (pos : 0 < K)
    (margin : D ≤ K / 2 - 0.6932 * (1 + corr n)) (w : I × J) :
    T.defect T.z w + D * T.unpaid w ≤ ∑ l, T.defect l w := by
  classical
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ T.z)]
  apply add_le_add_right
  have un : 0 ≤ ∑ l ∈ Finset.univ.erase T.z, T.defect l w :=
    Finset.sum_nonneg (fun _ _ => T.defect_nn _ _)
  rcases T.E.majority_binary w.1 with x|x
  · simpa [unpaid,x] using un
  rcases T.E.swap.majority_binary w.2 with y|y
  · simpa [unpaid,y] using un
  by_cases a : T.prob w.1 (T.s w) ≤ 1/2
  · have f : T.pay w.1 w.2 = 1 := ite_eq_left a
    simpa [unpaid,f] using un
  by_cases b : T.swap.prob w.2 (T.s w) ≤ 1/2
  · have f : T.swap.pay w.2 w.1 = 1 := ite_eq_left b
    simpa [unpaid,f] using un
  have other : T.s w ≠ T.z := by
    intro eq
    have f : 1/2 ≤ T.E.freq w.1 := of_not_not (fun low => by
      rw [RareEvent.majority,ite_eq_right low] at x
      exact zero_ne_one x)
    rw [eq,T.prob_z] at a
    linarith
  have e : T.pay w.1 w.2 = 0 := ite_eq_right a
  have f : T.swap.pay w.2 w.1 = 0 := ite_eq_right b
  simp only [unpaid,x,y,e,f,sub_zero,mul_one,← mul_assoc]
  exact (T.large_defect (by norm_num : (0:ℝ) ≤ 1/2) w other (not_le.mp a) (not_le.mp b)
    (by linarith only [small]) pos margin).trans
    (Finset.single_le_sum (f := fun l => T.defect l w)
      (fun l _ => T.defect_nn l w) (Finset.mem_erase.mpr ⟨other,Finset.mem_univ _⟩))

/-- Unpaid collisions force a joint cost on top of the cost of the
frequent label. K is a lower bound on the product reference density. -/
theorem rare_charge [Finite S] (small : K * T.E.mass ≤ 1 / 4) (pos : 0 < K)
    (margin : D ≤ K / 2 - 0.6932 * (1 + corr n)) :
    contribution T.E.retained + D * T.missed ≤
      information n + T.law.given T.s Prod.fst + T.law.given T.s Prod.snd - T.law.H T.s := by
  let := Fintype.ofFinite S
  have h₂ := Finset.sum_le_sum (s := Finset.univ) (fun w _ =>
    T.defect_lower small pos margin w)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,unpaid_sum,defect_sum,Finset.sum_comm] at h₂
  simp_rw [defect_sum] at h₂
  rw [E,RareEvent.away_retained]
  exact h₂.trans_eq (Cells.joint T.s n T.x T.y)

theorem joint_lower [Finite S] (h : VeryHigh n) (hx : Close n T.E.size) (hy : Close n T.E.swap.size)
    (small : T.E.mass ≤ 2 * information n) :
    Priority.joint n.p (2*T.E.size) (2*T.E.swap.size) + T.E.error/32 + T.missed ≤
      information n + T.law.given T.s Prod.fst + T.law.given T.s Prod.snd - T.law.H T.s := by
  have a := T.rare_charge (K := 8) (D := 1) (by linarith only [small,h.tiny])
    (by norm_num) (by linarith only [h.weak])
  linarith only [a,T.E.rectangle_lower h hx hy small]

end Labeling
end Rati.Condensation.NoisyParity.Masks.Weak

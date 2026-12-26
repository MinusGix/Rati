/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityLocalLikelihood
import Rati.Condensation.ParityCells

/-!
# Information in any product of local events

A single formula for one label rectangle, without any size, orientation,
or majority hypotheses.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Local
open Real Set Priority

variable {I J : Type} [Fintype I] [Fintype J] (n : Noise) (x : Axis I) (y : Axis J)
  (u : I → Bool) (v : J → Bool)

/-- The unnormalized law restricted to a rectangle. -/
def cut (w : I × J) := if u w.1 && v w.2 then (Axis.table n x y).p w else 0

theorem cut_mass :
    (∑ w, cut n x y u v w) =
      mass n.p (rate x u false) (rate x u true) (rate y v false) (rate y v true) := by
  simpa only [cut,integrate_one,mul_one] using rectangle_sum n x y u v (fun _ _ => 1)

theorem cut_row {i : I} (h : u i = true) :
    Cells.row (cut n x y u v) i = x.marginal.p i * chance n y v (x.bit i) := by
  simp only [Cells.row,cut,h,Bool.true_and,row]

theorem cut_col {j : J} (h : v j = true) :
    Cells.col (cut n x y u v) j = y.marginal.p j * chance n x u (y.bit j) := by
  rw [← cut_row n y x v u h,Cells.col,Cells.row]
  apply Finset.sum_congr rfl
  intro i _
  simp only [cut,h,Bool.and_true,Bool.true_and,Axis.table_apply,cell,
    eq_comm,mul_comm (x.marginal.p i)]

private theorem chance_pos (hu : ∃ i, u i = true) (b : Bool) : 0 < chance n x u b := by
  obtain ⟨i,hi⟩ := hu
  have pos (k : I) : 0 < x.marginal.p k * (4 * cell n b (x.bit k)) :=
    mul_pos (x.marginal.pos _) (mul_pos (by norm_num) ((square n).pos (b,x.bit k)))
  rw [← chance_sum]
  exact Finset.sum_pos' (fun k _ => ite_nonneg (pos k).le le_rfl)
    ⟨i,Finset.mem_univ _,by rw [ite_eq_left hi]; exact pos _⟩

/-- The contribution of one message pair depends only on the two rates
of each of its components. This includes unused messages. -/
theorem cut_contribution :
    Cells.contribution (cut n x y u v) =
      rect n.p (rate x u false) (rate x u true) (rate y v false) (rate y v true) := by
  by_cases hu : ∃ i, u i = true
  swap
  · simp only [not_exists,Bool.not_eq_true] at hu
    simp [Cells.contribution,cut,rect,rate,Law.mass,hu,mix,
      pairEntropy]
  by_cases hv : ∃ j, v j = true
  swap
  · simp only [not_exists,Bool.not_eq_true] at hv
    simp [Cells.contribution,cut,rect,rate,Law.mass,hv,mix,
      pairEntropy]
  let m := mass n.p (rate x u false) (rate x u true) (rate y v false) (rate y v true)
  have hm : 0 < m := by
    unfold m
    rw [← cut_mass]
    obtain ⟨i,hi⟩ := hu
    obtain ⟨j,hj⟩ := hv
    exact Finset.sum_pos' (fun w _ => ite_nonneg ((Axis.table n x y).p.nonneg w) le_rfl)
      ⟨(i,j),Finset.mem_univ _,by simpa [cut,hi,hj] using (Axis.table n x y).pos (i,j)⟩
  rw [← rect_log n (a := rate x u false) (b := rate x u true) (c := rate y v false)
    (d := rate y v true) (chance_pos n x u hu false) (chance_pos n x u hu true)
    (chance_pos n y v hv false) (chance_pos n y v hv true) hm,← rectangle_sum,Cells.contribution]
  apply Finset.sum_congr rfl
  rintro ⟨i,j⟩ _
  by_cases h : u i && v j
  · obtain ⟨a,b⟩ := Bool.and_eq_true _ _ |>.mp h
    have e (k : Bool) : (if k then mix n.p (rate y v true) (rate y v false)
        else mix n.p (rate y v false) (rate y v true)) = chance n y v k := by cases k <;> rfl
    have f (k : Bool) : (if k then mix n.p (rate x u true) (rate x u false)
        else mix n.p (rate x u false) (rate x u true)) = chance n x u k := by cases k <;> rfl
    simp only [h,↓reduceIte,Cells.reference,cut_row n x y u v a,cut_col n x y u v b,cut_mass,e,f]
    rw [cut,ite_eq_left h,Axis.table_apply]
    congr 2
    rw [div_div_eq_mul_div,show x.marginal.p i * chance n y v (x.bit i) *
        (y.marginal.p j * chance n x u (y.bit j)) =
      (x.marginal.p i * y.marginal.p j) *
        (chance n y v (x.bit i) * chance n x u (y.bit j)) by ring,
      mul_assoc (_ * y.marginal.p _),mul_div_mul_left _ _
        (mul_pos (x.marginal.pos i) (y.marginal.pos j)).ne']
  · simp [cut,h]

end Rati.Condensation.NoisyParity.Masks.Local

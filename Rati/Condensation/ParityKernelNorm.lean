/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityBlockShape
import Rati.Condensation.ParitySquare

/-!
# Two-point kernel certificates for a range of decision budgets
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words
open Real Set

/-- Parameters certifying a sharp kernel bound with minority
probability t. This includes supports away from the unconstrained
compression optimum. -/
structure Certificate where
  t : Noise
  price : ℝ
  off : ℝ
  scale : ℝ
  price_mem : price ∈ Ioo (1 / 2 : ℝ) 1
  off_mem : off ∈ Ioo (0 : ℝ) 1
  scale_pos : 0 < scale
  critical : slope price off t.p = 0
  tight : diagonal price off t.p = scale

namespace Certificate
variable (c : Certificate)

theorem price_pos : 0 < c.price := by linarith only [c.price_mem.1]

theorem sharp {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    diagonal c.price c.off z ≤ c.scale ∧
      (diagonal c.price c.off z = c.scale ↔ z = c.t.p ∨ z = 1-c.t.p) := by
  rw [← c.tight]
  exact diagonal_peak c.price_mem ⟨c.t.pos,c.t.small⟩ c.critical hz

/-- Trial weight with the given two marginals. -/
def kernel (u v : Bool → ℝ) (w : Bool × Bool) :=
  (if w.1 = w.2 then 1 else c.off) * (u w.1)^c.price * (v w.2)^c.price

theorem kernel_nonneg {u v : Bool → ℝ} (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (w : Bool × Bool) : 0 ≤ kernel c u v w := by
  have a : 0 < (if w.1 = w.2 then 1 else c.off) := by
    split
    exacts [one_pos,(c.off_mem).1]
  exact mul_nonneg (mul_nonneg a.le (rpow_nonneg (hu _) _)) (rpow_nonneg (hv _) _)

private theorem polarize (u v : Bool → ℝ) :
    let r := (u true)^c.price - (v true)^c.price
    let s := (u false)^c.price - (v false)^c.price
    (∑ w, kernel c u u w) + (∑ w, kernel c v v w) - 2 * (∑ w, kernel c u v w) =
      (1-c.off) * (r^2 + s^2) + c.off * (r+s)^2 := by
  simp [kernel,Fintype.sum_prod_type]
  ring

/-- The norm bound holds for arbitrary left and right marginals.
Equality forces them to agree and have minority probability p. -/
theorem kernel_bound {u v : Bool → ℝ} (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (su : ∑ i, u i = 1) (sv : ∑ i, v i = 1) :
    (∑ w, kernel c u v w) ≤ c.scale ∧
      ((∑ w, kernel c u v w) = c.scale → u = v ∧ (u true = c.t.p ∨ u true = 1-c.t.p)) := by
  have diag {f : Bool → ℝ} (nonneg : ∀ i, 0 ≤ f i) (tot : ∑ i, f i = 1) :
      (∑ w, kernel c f f w) ≤ c.scale ∧
      ((∑ w, kernel c f f w) = c.scale ↔ f true = c.t.p ∨ f true = 1-c.t.p) := by
    rw [Fintype.sum_bool] at tot
    have eq : (∑ w, kernel c f f w) = diagonal (c.price) (c.off) (f true) := by
      simp [kernel,Fintype.sum_prod_type,diagonal,
        show f false = 1-f true by linarith]
      ring
    rw [eq]
    exact sharp c ⟨nonneg _,by linarith only [nonneg false,tot]⟩
  obtain ⟨l,m⟩ := diag hu su
  have r := (diag hv sv).1
  let a := (u true)^c.price - (v true)^c.price
  let b := (u false)^c.price - (v false)^c.price
  have p := polarize c u v
  have k := sub_pos.mpr (c.off_mem).2
  have t := mul_nonneg (c.off_mem).1.le (sq_nonneg (a+b))
  have e := mul_nonneg k.le (add_nonneg (sq_nonneg a) (sq_nonneg b))
  constructor
  · linarith only [p,l,r,t,e]
  intro eq
  have z : a = 0 := by
    by_contra ne
    have pos := mul_pos k (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ne) (sq_nonneg b))
    linarith only [p,l,r,t,pos,eq]
  have same := (rpow_left_inj (hu true) (hv true) (c.price_pos).ne').mp (sub_eq_zero.mp z)
  refine ⟨?_,m.mp (by linarith only [p,l,r,t,e,eq])⟩
  rw [Fintype.sum_bool] at su sv
  funext i
  cases i
  · linarith only [su,sv,same]
  exact same

end Certificate

end Rati.Condensation.NoisyParity.Words

/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityBlockShape
import Rati.Condensation.ParitySquare
import Rati.Condensation.BlockGap

/-!
# A sharp two-point kernel for the binary source
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words
open Real Set TwoReader Masks Rati.Learning

variable (n : Noise)

def odds := (1-n.p)/n.p

/-- Weight on each private entropy in the supporting inequality. -/
def price := log (2*odds n - 1) / (2*log (odds n))

/-- Off-diagonal entry of the kernel. -/
def off := n.p ^ price n / (1-n.p) ^ price n

/-- Sharp normalization of the binary kernel. -/
def scale := 2 * (n.p ^ price n)^2 / n.p

theorem odds_gt : 1 < odds n := by
  rw [odds,lt_div_iff₀ n.pos]
  linarith only [n.small]

theorem price_mem : price n ∈ Ioo (1 / 2 : ℝ) 1 := by
  have h := odds_gt n
  have pos := log_pos h
  have lower := log_lt_log (zero_lt_one.trans h) (show odds n < 2*odds n - 1 by linarith)
  have upper := log_lt_log (by linarith : 0 < 2*odds n - 1)
    (show 2*odds n - 1 < (odds n)^2 by nlinarith)
  rw [log_pow] at upper
  norm_num at upper
  rw [price,mem_Ioo,lt_div_iff₀ (by positivity),div_lt_iff₀ (by positivity)]
  exact ⟨by linarith,by linarith⟩

theorem price_pos : 0 < price n := by linarith only [(price_mem n).1]

theorem off_mem : off n ∈ Ioo (0 : ℝ) 1 := by
  have h := n.pos
  have hi : n.p < 1 - n.p := by linarith only [n.small]
  have a := rpow_pos_of_pos h (price n)
  have b := rpow_lt_rpow h.le hi (price_pos n)
  exact ⟨div_pos a (a.trans b),(div_lt_one (a.trans b)).mpr b⟩

theorem scale_pos : 0 < scale n :=
  div_pos (mul_pos two_pos (sq_pos_of_pos (rpow_pos_of_pos n.pos _))) n.pos

theorem minor : (n.p ^ price n)^2 = scale n * (n.p / 2) := by
  rw [scale]
  have h := n.pos
  field_simp

theorem cross : off n * n.p ^ price n * (1-n.p) ^ price n = scale n * (n.p / 2) := by
  rw [off,← minor]
  have h := rpow_pos_of_pos (show 0 < 1 - n.p by linarith only [n.small]) (price n)
  field_simp

theorem major : ((1-n.p) ^ price n)^2 = scale n * (1 - 3*n.p/2) := by
  have p := n.pos
  have q : 0 < 1 - n.p := by linarith only [n.small]
  have h := odds_gt n
  have hp : 0 < 2*odds n - 1 := by linarith
  have key : (odds n ^ price n)^2 = 2*odds n - 1 := by
    rw [rpow_def_of_pos (zero_lt_one.trans h),sq,← exp_add,
      show log (odds n)*price n + log (odds n)*price n = log (2*odds n - 1) by
        unfold price
        have := log_pos h
        field_simp
        ring,exp_log hp]
  rw [odds,Real.div_rpow q.le p.le,div_pow,div_eq_iff
    (sq_pos_of_pos (rpow_pos_of_pos p (price n))).ne'] at key
  rw [key,scale]
  field_simp
  ring

theorem critical : slope (price n) (off n) n.p = 0 := by
  rw [slope,minor,major,cross]
  have p := n.pos
  have q : 0 < 1 - n.p := by linarith only [n.small]
  field_simp
  ring

theorem sharp {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    diagonal (price n) (off n) z ≤ scale n ∧
      (diagonal (price n) (off n) z = scale n ↔ z = n.p ∨ z = 1-n.p) := by
  have eq : diagonal (price n) (off n) n.p = scale n := by
    rw [diagonal,minor,major,
      show 2*off n*n.p^price n*(1-n.p)^price n = 2*(off n*n.p^price n*(1-n.p)^price n)
        by ring,cross]
    ring
  simpa only [eq] using diagonal_peak (price_mem n) ⟨n.pos,n.small⟩ (critical n) hz

/-- Trial weight with the given two marginals. -/
def kernel (u v : Bool → ℝ) (w : Bool × Bool) :=
  (if w.1 = w.2 then 1 else off n) * (u w.1)^price n * (v w.2)^price n

theorem kernel_nonneg {u v : Bool → ℝ} (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (w : Bool × Bool) : 0 ≤ kernel n u v w := by
  have a : 0 < (if w.1 = w.2 then 1 else off n) := by
    split
    exacts [one_pos,(off_mem n).1]
  exact mul_nonneg (mul_nonneg a.le (rpow_nonneg (hu _) _)) (rpow_nonneg (hv _) _)

private theorem polarize (u v : Bool → ℝ) :
    let r := (u true)^price n - (v true)^price n
    let s := (u false)^price n - (v false)^price n
    (∑ w, kernel n u u w) + (∑ w, kernel n v v w) - 2 * (∑ w, kernel n u v w) =
      (1-off n) * (r^2 + s^2) + off n * (r+s)^2 := by
  simp [kernel,Fintype.sum_prod_type]
  ring

/-- The norm bound holds for arbitrary left and right marginals.
Equality forces them to agree and have minority probability p. -/
theorem kernel_bound {u v : Bool → ℝ} (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (su : ∑ i, u i = 1) (sv : ∑ i, v i = 1) :
    (∑ w, kernel n u v w) ≤ scale n ∧
      ((∑ w, kernel n u v w) = scale n → u = v ∧ (u true = n.p ∨ u true = 1-n.p)) := by
  have diag {f : Bool → ℝ} (nonneg : ∀ i, 0 ≤ f i) (tot : ∑ i, f i = 1) :
      (∑ w, kernel n f f w) ≤ scale n ∧
      ((∑ w, kernel n f f w) = scale n ↔ f true = n.p ∨ f true = 1-n.p) := by
    rw [Fintype.sum_bool] at tot
    have eq : (∑ w, kernel n f f w) = diagonal (price n) (off n) (f true) := by
      simp [kernel,Fintype.sum_prod_type,diagonal,
        show f false = 1-f true by linarith]
      ring
    rw [eq]
    exact sharp n ⟨nonneg _,by linarith only [nonneg false,tot]⟩
  obtain ⟨l,m⟩ := diag hu su
  have r := (diag hv sv).1
  let a := (u true)^price n - (v true)^price n
  let b := (u false)^price n - (v false)^price n
  have p := polarize n u v
  have k := sub_pos.mpr (off_mem n).2
  have t := mul_nonneg (off_mem n).1.le (sq_nonneg (a+b))
  have e := mul_nonneg k.le (add_nonneg (sq_nonneg a) (sq_nonneg b))
  constructor
  · linarith only [p,l,r,t,e]
  intro eq
  have z : a = 0 := by
    by_contra ne
    have pos := mul_pos k (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ne) (sq_nonneg b))
    linarith only [p,l,r,t,pos,eq]
  have same := (rpow_left_inj (hu true) (hv true) (price_pos n).ne').mp (sub_eq_zero.mp z)
  refine ⟨?_,m.mp (by linarith only [p,l,r,t,e,eq])⟩
  rw [Fintype.sum_bool] at su sv
  funext i
  cases i
  · linarith only [su,sv,same]
  exact same

/-- The two extremal posterior tables have one distinguished cell. -/
def spike (b : Bool) (w : Bool × Bool) := if w = (b,b) then 1 - 3*n.p/2 else n.p/2

/-- Marginal law of either bit given the distinguished bit b. -/
def side (b i : Bool) := if i = b then 1-n.p else n.p

theorem kernel_spike (b : Bool) (w : Bool × Bool) :
    kernel n (side n b) (side n b) w = scale n * spike n b w := by
  have swap := cross n
  rw [mul_right_comm] at swap
  rcases w with ⟨i,j⟩
  cases b <;> cases i <;> cases j <;>
    simp [kernel,side,spike,← sq,major n,minor n,cross n,swap]

end Rati.Condensation.NoisyParity.Words

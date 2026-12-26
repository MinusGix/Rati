/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The sharp two-point norm behind the binary block formula
-/

@[expose] public section

noncomputable section
namespace Rati.Condensation.NoisyParity.Words
open Real Set

/-- Strict decrease of the ratio controlling the two-point norm. -/
theorem sinh_ratio {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    StrictAntiOn (fun x => sinh (a*x) / sinh x) (Ioi 0) := by
  let w := fun x => a*cosh (a*x)*sinh x - sinh (a*x)*cosh x
  have neg : StrictAntiOn w (Ici 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici _) (by unfold w; fun_prop) ?_
    rw [interior_Ici]
    intro x hx
    have p : 0 < x := hx
    have d : HasDerivAt w ((a^2-1)*sinh (a*x)*sinh x) x := by
      have h : HasDerivAt (fun t => a*t) a x := by simpa using (hasDerivAt_id' x).const_mul a
      convert ((h.cosh.const_mul a).mul (hasDerivAt_sinh x)).sub
        (h.sinh.mul (hasDerivAt_cosh x)) using 1
      ring
    rw [d.deriv]
    exact mul_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (by nlinarith only [ha.1,ha.2]) (sinh_pos_iff.mpr (mul_pos ha.1 p)))
      (sinh_pos_iff.mpr p)
  have den : ∀ x ∈ Ioi (0 : ℝ), sinh x ≠ 0 := fun _ p => (sinh_pos_iff.mpr p).ne'
  refine strictAntiOn_of_deriv_neg (convex_Ioi _)
    ((by fun_prop : Continuous (fun t => sinh (a*t))).continuousOn.div
      continuous_sinh.continuousOn den) ?_
  rw [isOpen_Ioi.interior_eq]
  intro x hx
  have h : HasDerivAt (fun t => a*t) a x := by simpa using (hasDerivAt_id' x).const_mul a
  change deriv ((fun x => sinh (a*x)) / sinh) x < 0
  rw [(h.sinh.div (hasDerivAt_sinh x) (den x hx)).deriv]
  apply div_neg_of_neg_of_pos _ (sq_pos_of_ne_zero (den x hx))
  have s : w x < w 0 := neg (le_refl _) (le_of_lt hx) hx
  simpa [w,mul_comm a (cosh _)] using s

/-- Quadratic form of the two-point kernel with diagonal one
and off-diagonal g, applied to fractional powers of a law. -/
def diagonal (l g z : ℝ) : ℝ :=
  (z^l)^2 + ((1-z)^l)^2 + 2*g*z^l*(1-z)^l

def slope (l g z : ℝ) : ℝ :=
  2*l * ((z^l)^2/z - ((1-z)^l)^2/(1-z) + g*z^l*(1-z)^l*(1/z-1/(1-z)))

theorem diagonal_deriv (l g : ℝ) {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (diagonal l g) (slope l g z) z := by
  have a := hz.1.ne'
  have b := (sub_pos.mpr hz.2).ne'
  have u := (hasDerivAt_id' z).rpow_const (p := l) (Or.inl a)
  have v := ((hasDerivAt_id' z).const_sub (1 : ℝ)).rpow_const (p := l) (Or.inl b)
  unfold diagonal
  simp only [sq]
  convert! ((u.mul u).add (v.mul v)).add ((u.const_mul (2*g)).mul v) using 1
  simp only [slope,rpow_sub_one a,rpow_sub_one b]
  ring

private theorem products (l : ℝ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x^l * y^l / x = exp ((log x + log y)*l - log x) := by
  rw [exp_sub,exp_log hx,add_mul,exp_add,rpow_def_of_pos hx,rpow_def_of_pos hy]

private theorem difference (u v : ℝ) :
    exp u - exp v = 2 * exp ((u+v)/2) * sinh ((u-v)/2) := by
  rw [sinh_eq]
  have a : exp ((u+v)/2) * exp ((u-v)/2) = exp u := by
    rw [← exp_add]; congr 1; ring
  have b : exp ((u+v)/2) * exp (-((u-v)/2)) = exp v := by
    rw [← exp_add]; congr 1; ring
  linarith only [a,b]

/-- Half the log odds of the more frequent outcome. -/
def bias (z : ℝ) := (log (1-z) - log z) / 2

theorem bias_pos {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) (1 / 2)) : 0 < bias z :=
  half_pos (sub_pos.mpr (log_lt_log hz.1 (by linarith only [hz.2])))

theorem bias_anti : StrictAntiOn bias (Ioo (0 : ℝ) (1 / 2)) := by
  intro u hu v hv lt
  unfold bias
  linarith only [log_lt_log hu.1 lt,log_lt_log (show 0 < 1-v by linarith only [hv.2])
    (show 1-v < 1-u by linarith only [lt])]

def ratio (l z : ℝ) := sinh ((2*l-1)*bias z) / sinh (bias z)

theorem ratio_strict {l : ℝ} (hl : l ∈ Ioo (1 / 2 : ℝ) 1) :
    StrictMonoOn (ratio l) (Ioo (0 : ℝ) (1 / 2)) := by
  intro x hx y hy lt
  exact sinh_ratio (a := 2*l-1) ⟨by linarith only [hl.1],by linarith only [hl.2]⟩
    (bias_pos hy) (bias_pos hx) (bias_anti hx hy lt)

/-- The derivative is a positive factor times the distance to a
strictly increasing ratio. This also controls the boundary by continuity. -/
theorem factor_slope {l : ℝ} (hl : 0 < l) {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) (1 / 2)) (g : ℝ) :
    ∃ c : ℝ, 0 < c ∧ slope l g z = c * (g - ratio l z) := by
  have p := hz.1
  have q : 0 < 1-z := by linarith only [hz.2]
  let u := log z
  let v := log (1-z)
  let m := exp ((2*l-1)*(u+v)/2)
  have h : 0 < sinh (bias z) := sinh_pos_iff.mpr (bias_pos hz)
  have e : 0 < m := exp_pos _
  have a : ((1-z)^l)^2/(1-z) - (z^l)^2/z = 2 * m * sinh ((2*l-1)*bias z) := by
    rw [sq,sq,products _ q q,products _ p p,difference]
    unfold m bias v u
    ring_nf
  have b : z^l * (1-z)^l * (1/z-1/(1-z)) = 2 * m * sinh (bias z) := by
    rw [mul_sub,← mul_div_assoc,← mul_div_assoc,mul_one,
      products _ p q,mul_comm (z^l),products _ q p,difference]
    unfold m bias v u
    ring_nf
  refine ⟨2*l*(2*m*sinh (bias z)),by positivity,?_⟩
  rw [slope,show g*z^l*(1-z)^l*(1/z-1/(1-z)) = g*(2*m*sinh (bias z)) by
    rw [← b];ring,← neg_sub (((1-z)^l)^2/(1-z)) ((z^l)^2/z),a,ratio]
  field_simp
  ring

private theorem half_bound {l p g : ℝ} (hl : l ∈ Ioo (1 / 2 : ℝ) 1)
    (hp : p ∈ Ioo (0 : ℝ) (1 / 2)) (stationary : slope l g p = 0)
    {z : ℝ} (hz : z ∈ Icc (0 : ℝ) (1 / 2)) (ne : z ≠ p) : diagonal l g z < diagonal l g p := by
  have pos : 0 < l := by linarith only [hl.1]
  have cont : Continuous (diagonal l g) := by
    have a : Continuous (fun x => x^l) := continuous_rpow_const pos.le
    have b : Continuous (fun x : ℝ => (1-x)^l) :=
      (continuous_const.sub continuous_id').rpow_const fun _ => Or.inr pos.le
    exact ((a.pow 2).add (b.pow 2)).add ((continuous_const.mul a).mul b)
  obtain ⟨c,hc,e⟩ := factor_slope pos hp g
  have crit := sub_eq_zero.mp ((mul_eq_zero.mp (e.symm.trans stationary)).resolve_left hc.ne')
  rcases lt_or_gt_of_ne ne with lt|lt
  · have up : StrictMonoOn (diagonal l g) (Icc 0 p) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _) cont.continuousOn ?_
      rw [interior_Icc]
      intro x hx
      have small : x ∈ Ioo (0 : ℝ) (1 / 2) := ⟨hx.1,hx.2.trans hp.2⟩
      obtain ⟨d,hd,k⟩ := factor_slope pos small g
      rw [(diagonal_deriv l g (z := x) ⟨hx.1,by linarith [small.2]⟩).deriv,k]
      exact mul_pos hd (sub_pos.mpr ((ratio_strict hl small hp hx.2).trans_eq crit.symm))
    exact up ⟨hz.1,lt.le⟩ ⟨hp.1.le,le_rfl⟩ lt
  have down : StrictAntiOn (diagonal l g) (Icc p (1 / 2)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) cont.continuousOn ?_
    rw [interior_Icc]
    intro x hx
    have small : x ∈ Ioo (0 : ℝ) (1 / 2) := ⟨hp.1.trans hx.1,hx.2⟩
    obtain ⟨d,hd,k⟩ := factor_slope pos small g
    rw [(diagonal_deriv l g (z := x) ⟨small.1,by linarith [small.2]⟩).deriv,k]
    exact mul_neg_of_pos_of_neg hd (sub_neg.mpr (crit.trans_lt (ratio_strict hl hp small hx.1)))
  exact down ⟨le_rfl,hp.2.le⟩ ⟨lt.le,hz.2⟩ lt

theorem diagonal_flip (l g z : ℝ) : diagonal l g (1-z) = diagonal l g z := by
  rw [diagonal,diagonal,sub_sub_cancel]
  ring

/-- Exactly two probability vectors maximize the quadratic form. -/
theorem diagonal_peak {l p g : ℝ} (hl : l ∈ Ioo (1 / 2 : ℝ) 1)
    (hp : p ∈ Ioo (0 : ℝ) (1 / 2)) (stationary : slope l g p = 0)
    {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    diagonal l g z ≤ diagonal l g p ∧ (diagonal l g z = diagonal l g p ↔ z = p ∨ z = 1-p) := by
  rcases eq_or_ne z p with rfl|h
  · simp
  rcases eq_or_ne z (1-p) with rfl|k
  · simp [diagonal_flip]
  have lt : diagonal l g z < diagonal l g p := by
    rcases le_total z (1/2) with a|a
    · exact half_bound hl hp stationary ⟨hz.1,a⟩ h
    rw [← diagonal_flip]
    exact half_bound hl hp stationary ⟨sub_nonneg.mpr hz.2,by linarith⟩
      (fun e => k (by linarith))
  exact ⟨lt.le,by simp [lt.ne,h,k]⟩

end Rati.Condensation.NoisyParity.Words

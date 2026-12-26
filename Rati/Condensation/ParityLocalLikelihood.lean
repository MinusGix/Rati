/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityLocalFlags

/-!
# Expected log likelihood on a rectangle

On any finite axes, the information of an event defined by one
predicate on each axis depends only on four bit-conditional rates.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Local
open Real Set Priority

variable (p a b c d : ℝ)

/-- Expectation restricted to a rectangle, without normalizing. -/
def integrate (p a b c d : ℝ) (f : Bool → Bool → ℝ) :=
  (a * (c * (1-p) * f false false + d * p * f false true) +
    b * (c * p * f true false + d * (1-p) * f true true)) / 2

theorem integrate_one : integrate p a b c d (fun _ _ => 1) = mass p a b c d := by
  unfold integrate mass mix
  ring

variable {I J : Type} [Fintype I] [Fintype J] (n : Noise) (x : Axis I) (y : Axis J)
    (u : I → Bool) (v : J → Bool)

theorem rectangle_sum (f : Bool → Bool → ℝ) :
    (∑ w, if u w.1 && v w.2 then (Axis.table n x y).p w * f (x.bit w.1) (y.bit w.2) else 0) =
      integrate n.p (rate x u false) (rate x u true) (rate y v false) (rate y v true) f := by
  let g (b : Bool) := (rate y v false * (4 * cell n b false * f b false) +
    rate y v true * (4 * cell n b true * f b true)) / 2
  have h (i : I) :
      (∑ j, if u i && v j then (Axis.table n x y).p (i,j) * f (x.bit i) (y.bit j) else 0) =
        if u i then x.marginal.p i * g (x.bit i) else 0 := by
    by_cases z : u i = true
    · have e : (∑ j, if v j then y.marginal.p j *
          (4 * cell n (x.bit i) (y.bit j) * f (x.bit i) (y.bit j)) else 0) = g (x.bit i) :=
        average y v (fun k => 4 * cell n (x.bit i) k * f (x.bit i) k)
      rw [← e]
      simp only [z,Bool.true_and,↓reduceIte,Axis.table_apply,Finset.mul_sum,
        mul_ite,mul_zero,mul_assoc]
    · simp [Bool.eq_false_iff.mpr z]
  rw [Fintype.sum_prod_type]
  simp_rw [h]
  rw [average x u g]
  norm_num [g,cell,integrate]
  ring

private def term (g t r s : ℝ) := log (g*t/(r*s))

private theorem term_eq {g t r s : ℝ} (hg : 0 < g) (ht : 0 < t) (hr : 0 < r) (hs : 0 < s) :
    term g t r s = log g + log t - log r - log s := by
  rw [term,log_div (by positivity) (by positivity),log_mul hg.ne' ht.ne',log_mul hr.ne' hs.ne']
  ring

variable {a b c d}

/-- Four cells suffice to evaluate the average log likelihood. The
individual rates may vanish. Only the conditional survival probabilities
and the total retained mass have to be positive. -/
theorem rect_log (ha : 0 < mix n.p a b) (hb : 0 < mix n.p b a)
    (hc : 0 < mix n.p c d) (hd : 0 < mix n.p d c) (hm : 0 < mass n.p a b c d) :
    integrate n.p a b c d (fun i j => log (4 * cell n i j * mass n.p a b c d /
      ((if i then mix n.p d c else mix n.p c d) * (if j then mix n.p b a else mix n.p a b)))) =
      rect n.p a b c d := by
  have k : 0 < 1-n.p := by linarith [n.small]
  have l := mul_pos two_pos k
  have r := mul_pos two_pos n.pos
  have x : c * mix n.p a b + d * mix n.p b a = 2 * mass n.p a b c d := by
    rw [mass_swap,mass,mul_div_cancel₀ _ two_ne_zero]
  have y : n.p*c + (1-n.p)*d = mix n.p d c := by unfold mix; ring
  have z : (1-n.p)*c + n.p*d = mix n.p c d := rfl
  simp only [integrate,cell,Bool.false_eq_true,Bool.true_eq_false,↓reduceIte,
    show 4 * ((1-n.p)/2) = 2*(1-n.p) by ring,show 4 * (n.p/2) = 2*n.p by ring]
  rw [← term,← term,← term,← term,
    term_eq l hm hc ha,term_eq r hm hc hb,term_eq r hm hd ha,term_eq l hm hd hb,
    log_mul two_ne_zero k.ne',log_mul two_ne_zero n.pos.ne',rect]
  unfold pairEntropy
  rw [x,y,z]
  simp only [negMulLog_mul]
  unfold negMulLog mass mix
  ring

end Rati.Condensation.NoisyParity.Masks.Local

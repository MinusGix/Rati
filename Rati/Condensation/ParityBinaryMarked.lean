/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityBinaryTerms

/-!
# Bounding the credits on marked lines

An almost complete single mark can pay for holes using the entropy
of silence. On the whole light face, use all four extreme points
for the two possible bit relations.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Binary
open Real Set Weak Weak.FlagBound Rati.Learning

namespace Tangent
open Priority

variable {n : Noise} {x y z a b : ℝ}

variable {g r K : ℝ}

private theorem unit_cap (hr : 0 ≤ r) (hz : z ∈ Ioc (0 : ℝ) 0.14) :
    Contact.unit r z ≤ 1 + r * (1 - log z) := by
  rw [Contact.unit_eq,Contact.per_eq hz.1]
  have m : Contact.meanLoss z ≤ 1 := by
    linarith only [(Contact.meanLoss_bounds hz.1 (by linarith only [hz.2])).2,hz.1]
  linarith only [m,mul_le_mul_of_nonneg_left m hr]

private theorem log_budget (hg : 0.32 ≤ g) (hx : x ≤ 0.08) :
    -1.32 ≤ log (1 - 2 * x) + log g := by
  have a : (-1.32:ℝ) ≤ log 0.2688 := by
    have t := (Fast.logs_spec (by decide +kernel : (0:ℚ) < 0.2688)).1
    have l := (Rat.cast_le (K := ℝ) |>.mpr
      (show (-1.32:ℚ) ≤ (Fast.logs 0.2688).lo by decide +kernel)).trans t
    norm_num at l ⊢
    exact l
  rw [← log_mul (by linarith only [hx]) (by linarith only [hg])]
  apply a.trans
  apply log_le_log (by norm_num)
  linarith only [mul_le_mul (show 0.84 ≤ 1-2*x by linarith) hg (by norm_num) (by linarith)]

theorem holes {w : ℝ} (lo : 0 ≤ w) (hi : w ≤ 0.06) :
    w * 2.8 ≤ negMulLog w := by
  rcases lo.eq_or_lt with eq|pos
  · simp [← eq]
  have t := (Fast.logs_spec (by decide +kernel : (0:ℚ) < 0.06)).2
  have l := t.trans (Rat.cast_le (K := ℝ) |>.mpr
    (show (Fast.logs 0.06).hi ≤ (-2.8:ℚ) by decide +kernel))
  norm_num at l
  have u := (log_le_log pos (show w ≤ 3/50 by linarith)).trans l
  rw [negMulLog]
  linarith only [mul_le_mul_of_nonneg_left u pos.le]

namespace Terms

variable (h : Terms n x) (low : 1 + log (1 - 2 * x) ≤ K)
include h low

theorem fee (hg : g ∈ Icc (2 * n.p) (2 * (1 - n.p))) (hr : r ∈ Icc 0 (whole n x)) :
    rebate false K x r g ≤ 2.75 := by
  have t : x*g ∈ Ioc (0:ℝ) 0.14 := h.cell false hg
  have f := log_budget (show 0.32 ≤ g by linarith only [hg.1,h.noise.1]) h.width.2
  have m := mul_le_mul_of_nonneg_right hr.2
    (show 0 ≤ 1-log (x*g) by linarith only [log_nonpos t.1.le (by linarith [t.2])])
  change Contact.unit r (x*g) - K - log g ≤ _
  linarith only [unit_cap hr.1 t,low,h.loss hg,m,f]

theorem corners :
    let A := offer n true K x (splitRate n x) (splitRate n x)
    Corners n.p (1 / 2) A.rate 1 A.off A.on A.lower := by
  let a := splitRate n x
  let w := Contact.unit a x - K
  let b := 2*(1-n.p)
  let c := 2*n.p
  have pos : 0 < a := h.split_pos
  have u := unit_cap pos.le (show x ∈ Ioc (0:ℝ) 0.14 from
    ⟨h.width.1,h.width.2.trans (by norm_num)⟩)
  have t : w ≤ excess x a + 2*a*log 2 := by
    unfold w excess
    linarith only [low,u]
  have d : 0 ≤ log b := le_trans (by norm_num) (density_log h.density)
  have m : w ≤ (1+2*a)*log 2 := by
    have g : excess x a ≤ log 2 := h.first
    linarith only [t,g]
  have k : 2*information n = b*log b+c*log c := by
    rw [Weak.info_eq,show 1 + corr n = b by unfold corr b; ring,
      show 1 - corr n = c by unfold corr c; ring]
    ring
  have e : log c = log 2 + log n.p := log_mul two_ne_zero n.pos.ne'
  have i : payment a (1-n.p) = -(n.p*log n.p) + a*binEntropy n.p := by
    rw [payment,sub_sub_cancel,binEntropy_one_sub,negMulLog]
    ring
  have f : excess x a + log b ≤ log 2 + 2 * information n := h.second
  have j : n.p * (w-log c) ≤ payment a (1 - n.p) := by
    rw [i,e]
    linarith only [mul_le_mul_of_nonneg_left m n.pos.le,
      mul_le_mul_of_nonneg_left (binary_chord n.pos.le n.small.le) pos.le]
  have l : n.p * (w-log c) + (1/2-n.p)*(w-log b) ≤ payment a (1/2) := by
    rw [half_payment]
    unfold b c at k ⊢
    unfold b at f
    linarith only [k,t,f]
  simp only [Corners,offer,rebate,scale,↓reduceIte,mul_one,one_mul]
  change n.p*(w-log c)+(1-n.p)*(w-log b) ≤ _ ∧
    n.p*(w-log c)+(1-n.p)*(w-log b) ≤ payment a (1-n.p)+(1-n.p)*(w-log b) ∧
    n.p*(w-log c)+(1-n.p)*(w-log b) ≤ payment a (1/2)+1/2*(w-log b) ∧
    n.p*(w-log c)+(1-n.p)*(w-log b) ≤ payment a (1/2)+n.p*(w-log c)+(1/2-n.p)*(w-log b)
  refine ⟨le_rfl,add_le_add j le_rfl,by linarith only [l],?_⟩
  rw [half_payment]
  linarith only [m,d]

end Terms

end Tangent

end Rati.Condensation.NoisyParity.Masks.Binary

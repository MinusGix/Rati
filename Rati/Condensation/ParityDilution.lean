/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityTransport
import Rati.Condensation.ParityBracket

/-!
# Moving probability from both announcements to silence

At fixed announcement probabilities the change in each singleton
cost is controlled by the corresponding mark rate. If both messages
are rare, thinning their announcement probabilities by the same
factor pays for this change.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Priority
open Real Set

namespace Dilution
open Rati.Learning Rati.Condensation.Bracket
variable {x y : ℝ}

private theorem exact_rat (z : ℚ) : Holds ⟨z,z⟩ z := ⟨le_rfl,le_rfl⟩

theorem entropy_window : binEntropy 0.15 ∈ Ioo (0.4 : ℝ) 0.44 := by
  have h := binary_spec (show (0.15 : ℚ) ∈ Ioo 0 1 by decide +kernel)
  have a := (exact_rat 0.4).lt h (by decide +kernel)
  have b := h.lt (exact_rat 0.44) (by decide +kernel)
  norm_num at a b ⊢
  exact ⟨a,b⟩

theorem log_cap : log 2 < 0.7 := by
  have h := (ln_spec (show (0 : ℚ) < 2 by decide +kernel)).lt (exact_rat 0.7) (by decide +kernel)
  norm_num at h ⊢
  exact h

private theorem log_floor : (1.7 : ℝ) < log (17 / 3) := by
  have h := (exact_rat 1.7).lt (ln_spec (show (0 : ℚ) < 17 / 3 by decide +kernel))
    (by decide +kernel)
  norm_num at h ⊢
  exact h

/-- Below 0.15 the entropy slope is at least 1.7 nats. -/
theorem slope (hx : 0 < x) (xy : x ≤ y) (hy : y ≤ 0.15) :
    1.7 * (y - x) ≤ binEntropy y - binEntropy x := by
  have u := hx.trans_le xy
  have v : 0 < 1 - y := by linarith
  have z : 0 < 1 - x := by linarith
  have l := log_floor.trans_le (log_le_log (by norm_num) (show (17 : ℝ) / 3 ≤ (1 - y) / y by
    rw [le_div_iff₀ u]
    linarith))
  have a := sub_le_mul_log_div hx.le u.le (fun _ => u.ne')
  have b := sub_le_mul_log_div z.le v.le (fun _ => v.ne')
  rw [log_div hx.ne' u.ne'] at a
  rw [log_div z.ne' v.ne'] at b
  rw [log_div v.ne' u.ne'] at l
  simp only [binEntropy_eq_negMulLog_add_negMulLog_one_sub,negMulLog]
  linarith only [a,b,mul_le_mul_of_nonneg_right l.le (sub_nonneg.mpr xy)]

variable {a r f : ℝ} {n m : Noise}

/-- Losing a fraction of both marks saves entropy on the second
announcement. Lowering the first mark costs at most 0.44 per unit,
because even on agreement the second mark is rare. -/
private theorem drop (m : Noise) (ha : a ∈ Icc (0 : ℝ) 0.15)
    (hy : y ∈ Ioc (0 : ℝ) 0.15) (hf : f ∈ Ioo (0 : ℝ) 1)
    (hx : x ∈ Ioc (0 : ℝ) (f * y)) :
    (1 - f) * (1.7 * ((1 - (1 - m.p) * a) * y) - 0.44 * a) ≤
      2 * (left m.p a y - left m.p (f * a) x) := by
  have d : 0 < 1 - m.p := by linarith [m.small]
  have xy : x ≤ y := hx.2.trans (mul_le_of_le_one_left hy.1.le hf.2.le)
  have ht (b : ℝ) (hb : b ∈ Ioc (0 : ℝ) 1) :
      1.7 * (b * ((1 - f) * y)) ≤ binEntropy (b * y) - binEntropy (b * x) := by
    refine le_trans ?_ (slope (mul_pos hb.1 hx.1) (mul_le_mul_of_nonneg_left xy hb.1.le)
      ((mul_le_of_le_one_left hy.1.le hb.2).trans hy.2))
    linarith only [mul_le_mul_of_nonneg_left hx.2 hb.1.le]
  have e : binEntropy ((1 - m.p) * x) ≤ 0.44 := by
    apply le_trans _ entropy_window.2.le
    exact binEntropy_strictMonoOn.monotoneOn
      ⟨(mul_pos d hx.1).le,by nlinarith only [xy,hy.2,mul_nonneg m.pos.le hx.1.le]⟩
      (by norm_num) ((mul_le_of_le_one_left hx.1.le (by linarith [m.pos])).trans (xy.trans hy.2))
  have b := ht (1 - m.p) ⟨d,by linarith [m.pos]⟩
  unfold left
  linarith only [ht m.p ⟨m.pos,by linarith [m.small]⟩,
    mul_le_mul_of_nonneg_left b (show 0 ≤ 1 - a by linarith [ha.2]),
    mul_le_mul_of_nonneg_left e (mul_nonneg (sub_nonneg.mpr hf.2.le) ha.1)]

/-- Keep a fraction f of each announcement's probability. The
second mark accounts for misses of the new first test. -/
def thin (n m : Noise) (f a r : ℝ) :=
  carried (f * a) (f * ((1 - (1 - n.p) * a) * r)) m.p

private theorem thin_bound (n m : Noise) (ha : a ∈ Icc (0 : ℝ) 0.15)
    (hr : 0 < r) (hf : f ∈ Ioo (0 : ℝ) 1) :
    thin n m f a r ∈ Ioc (0 : ℝ) (f * carried a ((1 - (1 - n.p) * a) * r) m.p) := by
  have d : 0 < 1 - m.p := by linarith [m.small]
  have b : 0 < 1 - (1 - m.p) * a := by linarith only [ha.2,mul_nonneg m.pos.le ha.1]
  have c : 0 < 1 - (1 - n.p) * a := by linarith only [ha.2,mul_nonneg n.pos.le ha.1]
  have z : 1 - (1 - m.p) * a ≤ 1 - (1 - m.p) * (f * a) :=
    sub_le_sub_left (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left ha.1 hf.2.le) d.le) _
  have e := mul_pos hf.1 (mul_pos c hr)
  unfold thin carried
  rw [← mul_div_assoc]
  exact ⟨div_pos e (b.trans_le z),div_le_div_of_nonneg_left e.le b z⟩

/-- Fraction of each announcement retained when the noise increases. -/
def keep (n m : Noise) := 1 - 2 * (binEntropy m.p - binEntropy n.p)

theorem keep_mem (lo : 0.15 ≤ n.p) (up : n.p < m.p) : keep n m ∈ Ioo (0 : ℝ) 1 := by
  have x : n.p ∈ Icc (0 : ℝ) 2⁻¹ := ⟨n.pos.le,by linarith [n.small]⟩
  have y : m.p ∈ Icc (0 : ℝ) 2⁻¹ := ⟨m.pos.le,by linarith [m.small]⟩
  have a := binEntropy_strictMonoOn.monotoneOn (by norm_num) x lo
  unfold keep
  exact ⟨by linarith only [a,entropy_window.1,log_cap,binEntropy_le_log_two (p := m.p)],
    by linarith only [binEntropy_strictMonoOn x y up]⟩

theorem singleton (up : n.p ≤ m.p) (ha : a ∈ Icc (0 : ℝ) r)
    (hr : r ∈ Ioc (0 : ℝ) 0.15) (hf : f ∈ Ioo (0 : ℝ) 1) (eq : f = keep n m) :
    thin n m f a r ∈ Ioc (0 : ℝ) 0.15 ∧
      left m.p (f * a) (thin n m f a r) < left n.p a r := by
  let y := carried a ((1 - (1 - n.p) * a) * r) m.p
  have small : a ∈ Icc (0 : ℝ) 0.15 := ⟨ha.1,ha.2.trans hr.2⟩
  have ha' : a ∈ Ico (0 : ℝ) 1 := ⟨ha.1,by linarith [small.2]⟩
  have hr' : r ∈ Ioc (0 : ℝ) (1 / 2) := ⟨hr.1,by linarith [hr.2]⟩
  have hy : y ∈ Ioc (0 : ℝ) r := carried_bounds ha' n.pos up hr'
  have h := thin_bound n m small hr.1 hf
  refine ⟨⟨h.1,h.2.trans ((mul_le_of_le_one_left hy.1.le hf.2.le).trans
    (hy.2.trans hr.2))⟩,?_⟩
  have k := drop m small ⟨hy.1,hy.2.trans hr.2⟩ hf h
  have same : (1 - (1 - m.p) * a) * y = (1 - (1 - n.p) * a) * r := by
    exact mul_div_cancel₀ _ (show 0 < 1 - (1 - m.p) * a by
      linarith only [small.2,mul_nonneg m.pos.le ha.1]).ne'
  rw [same] at k
  have margin : r < 1.7 * ((1 - (1 - n.p) * a) * r) - 0.44 * a := by
    have bound : 0.85 ≤ 1 - (1 - n.p) * a := by linarith only [small.2,mul_nonneg n.pos.le ha.1]
    linarith only [mul_le_mul_of_nonneg_right bound hr.1.le,ha.2,hr.1]
  have pay : left m.p a y - left n.p a r ≤ r * (binEntropy m.p - binEntropy n.p) :=
    carried_growth ha' n.pos (by linarith [m.small]) up hr'
  have e := mul_lt_mul_of_pos_left margin (sub_pos.mpr hf.2)
  have z : 1 - f = 2 * (binEntropy m.p - binEntropy n.p) := by rw [eq,keep]; ring
  linarith only [e,k,pay,congrArg (· * r) z]

variable {q : ℝ}

/-- The new law of the message is a mixture with a point mass on
silence. Both announcement probabilities scale by the same factor. -/
theorem entropy_bound (n m : Noise) (hf : f ∈ Ioo (0 : ℝ) 1)
    (hq : q ∈ Icc (0 : ℝ) 1) (hr : r ∈ Icc (0 : ℝ) 1) :
    f * entropy n.p q r ≤ entropy m.p (f * q) (thin n m f q r) := by
  have pos : 0 < 1 - (1 - m.p) * (f * q) := by
    linarith only [mul_le_of_le_one_right hf.1.le hq.2,hf.2,
      mul_nonneg m.pos.le (mul_nonneg hf.1.le hq.1)]
  have e : second m.p (f * q) (thin n m f q r) = f * second n.p q r := by
    unfold second thin carried
    rw [mul_div_cancel₀ _ pos.ne']
    ring
  have b : 1 - (1 - n.p) * q ∈ Icc (0 : ℝ) 1 := by
    constructor
    · linarith only [hq.2,mul_nonneg n.pos.le hq.1]
    exact sub_le_self _ (mul_nonneg (by linarith [n.small]) hq.1)
  have a : 0 ≤ second n.p q r := div_nonneg (mul_nonneg b.1 hr.1) (by norm_num)
  have c : 0 ≤ 1 - q / 2 - second n.p q r := by
    unfold second
    linarith only [hq.2,mul_le_of_le_one_right b.1 hr.2,b.2]
  have conc (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :=
    concaveOn_negMulLog.2 (mem_Ici.mpr hx) (mem_Ici.mpr hy) hf.1.le
      (sub_nonneg.mpr hf.2.le) (show f + (1 - f) = 1 by ring)
  have atom (x : ℝ) (hx : 0 ≤ x) : f * negMulLog x ≤ negMulLog (f * x) := by
    simpa [smul_eq_mul] using conc x 0 hx le_rfl
  have z := conc _ 1 c zero_le_one
  simp only [smul_eq_mul,negMulLog_one,mul_zero,add_zero,mul_one] at z
  rw [show f * (1 - q / 2 - second n.p q r) + (1 - f) =
    1 - f * (q / 2) - f * second n.p q r by ring] at z
  unfold entropy
  rw [e,mul_div_assoc]
  linarith only [atom (q / 2) (div_nonneg hq.1 (by norm_num)),atom _ a,z]

/-- Thinning the announcements contracts the second mark at least as much
in relative terms as the first. This also covers equal initial marks. -/
theorem improve_ratio (lo : 0.15 ≤ n.p) (up : n.p < m.p) (hq : q ∈ Ioc (0 : ℝ) r)
    (hr : r ≤ 0.15) (small : entropy n.p q r ≤ 1 / 2) :
    ∃ x ∈ Icc (0 : ℝ) 1, ∃ y ∈ Icc (0 : ℝ) 1,
      y * q ≤ x * r ∧ cost m.p x y < cost n.p q r := by
  let f := keep n m
  have hf : f ∈ Ioo (0 : ℝ) 1 := keep_mem lo up
  obtain ⟨hy,a⟩ := singleton up.le ⟨hq.1.le,hq.2⟩ ⟨hq.1.trans_le hq.2,hr⟩ hf rfl
  obtain ⟨_,b⟩ := singleton up.le ⟨le_rfl,hq.1.le⟩ ⟨hq.1,hq.2.trans hr⟩ hf rfl
  simp only [thin,carried,mul_zero,sub_zero,one_mul,div_one,left_zero] at b
  have hq' : q ∈ Icc (0 : ℝ) 1 := ⟨hq.1.le,by linarith [hq.2]⟩
  have hr' : r ∈ Icc (0 : ℝ) 1 := ⟨hq.1.le.trans hq.2,by linarith⟩
  have h := entropy_bound n m hf hq' hr'
  have z := mul_le_mul_of_nonneg_left small (sub_nonneg.mpr hf.2.le)
  have eq : 1 - f = 2 * (binEntropy m.p - binEntropy n.p) := by unfold f keep; ring
  have j : joint m.p (f * q) (thin n m f q r) < joint n.p q r := by
    unfold joint
    linarith only [a,b,h,z,eq]
  refine ⟨f * q,⟨mul_nonneg hf.1.le hq.1.le,
    (mul_le_of_le_one_left hq.1.le hf.2.le).trans hq'.2⟩,thin n m f q r,
    ⟨hy.1.le,by linarith [hy.2]⟩,?_,?_⟩
  · have cap := thin_bound n m ⟨hq.1.le,hq.2.trans hr⟩ (hq.1.trans_le hq.2) hf
    have t := carried_bounds ⟨hq.1.le,by linarith [hq.2]⟩ n.pos up.le
      (show r ∈ Ioc (0:ℝ) (1/2) from ⟨hq.1.trans_le hq.2,by linarith⟩)
    exact (mul_le_mul_of_nonneg_right
      (cap.2.trans (mul_le_mul_of_nonneg_left t.2 hf.1.le)) hq.1.le).trans_eq (by ring)
  exact max_lt (lt_of_lt_of_le (max_lt
    (a.trans_le (le_max_left _ _)) (b.trans_le (le_max_right _ _))) (le_max_left _ _))
    (j.trans_le (le_max_right _ _))

/-- Any rare ordered rule with message entropy at most half a nat can
be improved strictly on all three costs when noise rises. -/
theorem improve (lo : 0.15 ≤ n.p) (up : n.p < m.p) (hq : q ∈ Ioc (0 : ℝ) r)
    (hr : r ≤ 0.15) (small : entropy n.p q r ≤ 1 / 2) :
    ∃ x ∈ Icc (0 : ℝ) 1, ∃ y ∈ Icc (0 : ℝ) 1, cost m.p x y < cost n.p q r := by
  obtain ⟨x,hx,y,hy,_,lt⟩ := improve_ratio lo up hq hr small
  exact ⟨x,hx,y,hy,lt⟩

end Dilution

end Rati.Condensation.NoisyParity.Masks.Priority

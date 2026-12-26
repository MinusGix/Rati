/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityDistortionTable

/-!
# Supporting the binary prediction curve by conditional entropy
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Distortion
open Real Set TwoReader Masks Rati.Learning

namespace Interior

variable (u : Interior)

/-- The ratio between the two diagonal masses sets the supporting
slope. It is strictly between the odds and the squared odds. -/
theorem diagonal_ratio : u.hi/u.lo ∈ Ioo (odds u.t) ((odds u.t)^2) := by
  have h := u.t.pos
  have k : 0 < 1-2*u.t.p := by linarith only [u.t.small]
  have e : 0 < u.t.p*(1-u.t.p)-u.n.p/2 := by linarith only [u.corr]
  rw [odds,div_pow,mem_Ioo,div_lt_div_iff₀ h u.lo_pos,div_lt_div_iff₀ u.lo_pos (sq_pos_of_pos h)]
  unfold hi lo
  constructor
  · linarith only [mul_pos k u.n.pos]
  linarith only [mul_pos k e]

def weight := log (u.hi/u.lo) / (2*log (odds u.t))
def norm := (u.t.p ^ u.weight)^2 / u.lo
def edge := (u.norm * u.cross) / (u.t.p ^ u.weight * (1-u.t.p) ^ u.weight)

theorem weight_mem : u.weight ∈ Ioo (1 / 2 : ℝ) 1 := by
  obtain ⟨a,b⟩ := u.diagonal_ratio
  have h := odds_gt u.t
  have pos := log_pos h
  have l := log_lt_log (zero_lt_one.trans h) a
  have r := log_lt_log (div_pos u.hi_pos u.lo_pos) b
  rw [log_pow] at r
  norm_num at r
  rw [weight,mem_Ioo,lt_div_iff₀ (by positivity),div_lt_iff₀ (by positivity)]
  exact ⟨by linarith,by linarith⟩

theorem norm_pos : 0 < u.norm :=
  div_pos (sq_pos_of_pos (rpow_pos_of_pos u.t.pos _)) u.lo_pos

theorem comp_pos : 0 < 1-u.t.p := by linarith only [u.t.small]

theorem minor : (u.t.p^u.weight)^2 = u.norm*u.lo := by
  rw [norm,div_mul_cancel₀ _ u.lo_pos.ne']

theorem mixed :
    u.edge * u.t.p ^ u.weight * (1-u.t.p) ^ u.weight = u.norm*u.cross := by
  rw [edge,mul_assoc,div_mul_cancel₀ _
    (mul_pos (rpow_pos_of_pos u.t.pos _) (rpow_pos_of_pos u.comp_pos _)).ne']

theorem major : ((1-u.t.p)^u.weight)^2 = u.norm*u.hi := by
  have h := odds_gt u.t
  have key : (odds u.t ^ u.weight)^2 = u.hi/u.lo := by
    rw [rpow_def_of_pos (zero_lt_one.trans h),sq,← exp_add,
      show log (odds u.t)*u.weight + log (odds u.t)*u.weight = log (u.hi/u.lo) by
        unfold weight
        have := log_pos h
        field_simp
        ring,exp_log (div_pos u.hi_pos u.lo_pos)]
  rw [odds,Real.div_rpow u.comp_pos.le u.t.pos.le,div_pow,div_eq_iff
    (sq_pos_of_pos (rpow_pos_of_pos u.t.pos u.weight)).ne'] at key
  rw [key,norm]
  ring

theorem edge_mem : u.edge ∈ Ioo (0 : ℝ) 1 := by
  have p := rpow_pos_of_pos u.t.pos u.weight
  have q := rpow_pos_of_pos u.comp_pos u.weight
  have a := mul_pos u.norm_pos u.cross_pos
  refine ⟨div_pos a (mul_pos p q),(div_lt_one (mul_pos p q)).mpr ?_⟩
  apply lt_of_pow_lt_pow_left₀ 2 (mul_pos p q).le
  rw [mul_pow,mul_pow,u.minor,u.major]
  linarith only [mul_lt_mul_of_pos_left u.positive (sq_pos_of_pos u.norm_pos)]

theorem critical : slope u.weight u.edge u.t.p = 0 := by
  rw [slope,u.minor,u.major,u.mixed]
  have p := u.t.pos
  have q := u.comp_pos
  unfold hi lo cross
  field_simp
  ring

def certificate : Certificate where
  t := u.t
  price := u.weight
  off := u.edge
  scale := u.norm
  price_mem := u.weight_mem
  off_mem := u.edge_mem
  scale_pos := u.norm_pos
  critical := u.critical
  tight := by
    rw [diagonal,u.minor,u.major,
      show 2*u.edge*u.t.p^u.weight*(1-u.t.p)^u.weight =
        2*(u.edge*u.t.p^u.weight*(1-u.t.p)^u.weight) by ring,u.mixed]
    linarith only [congrArg (u.norm * ·) u.total]

theorem fit (b : Bool) (w : Bool × Bool) :
    u.certificate.kernel (side u.t b) (side u.t b) w =
      u.certificate.scale * (u.table b).p w := by
  have rev := u.mixed
  rw [mul_right_comm] at rev
  rcases w with ⟨i,j⟩
  cases b <;> cases i <;> cases j <;>
    simp [Certificate.kernel,certificate,side,table,entry,← sq,u.major,u.minor,u.mixed,rev]

end Interior

end Rati.Condensation.NoisyParity.Words.Distortion

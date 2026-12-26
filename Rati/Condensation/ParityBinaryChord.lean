/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityBinaryAlign
import Rati.Condensation.ParityDiagonalBias
import Rati.Condensation.ParityRiseRange

/-!
# A chord comparison through the ordered-test tie
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Binary
open Real Set Weak Weak.FlagBound Rati.Learning

open Priority Priority.Diagonal

/-- A linear lower bound on the diagonal from one endpoint and the
*sum* of the two off-diagonal costs. The coefficient of the mixed
term is exactly what is needed to interpolate the distance. -/
theorem diagonal_chord {f : ℝ → ℝ → ℝ}
    (left : ∀ y ∈ Ioo (0 : ℝ) 1, ConcaveOn ℝ (Ioo (0 : ℝ) 1) (fun x => f x y))
    (right : ∀ x ∈ Ioo (0 : ℝ) 1, ConcaveOn ℝ (Ioo (0 : ℝ) 1) (f x))
    {x y t c d : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1)
    (ht : t ∈ segment ℝ x y) (a : c + d * |x - y| ≤ f x x) (b : c ≤ f y y)
    (k : 2 * c + d * |x - y| ≤ f x y + f y x) : c + d * |t - y| ≤ f t t := by
  have h : t ∈ Ioo (0:ℝ) 1 := (convex_Ioo _ _).segment_subset hx hy ht
  obtain ⟨l,r,hl,hr,total,e⟩ := ht
  simp only [smul_eq_mul] at e
  have dist : |t - y| = l * |x - y| := by
    have v : t-y = l*(x-y) := by linear_combination -e + y * total
    rw [v,abs_mul,abs_of_nonneg hl]
  have l1 := (left _ h).2 hx hy hl hr total
  have l2 := (right _ hx).2 hx hy hl hr total
  have l3 := (right _ hy).2 hx hy hl hr total
  simp only [smul_eq_mul,e] at l1 l2 l3
  have id (p : ℝ) : c + l*p = l*l*(c+p) + r*r*c + l*r*(2*c+p) := by
    rw [show r = 1-l by linarith only [total]]
    ring
  rw [dist]
  linarith only [id (d * |x - y|),l1,mul_le_mul_of_nonneg_left l2 hl,
    mul_le_mul_of_nonneg_left l3 hr,mul_le_mul_of_nonneg_left a (mul_self_nonneg l),
    mul_le_mul_of_nonneg_left b (mul_self_nonneg r),mul_le_mul_of_nonneg_left k (mul_nonneg hl hr)]

namespace Anchor

/-- The marked-line probability where the ordered tests tie the gate. -/
def rate := gateMark crossing

/-- This band uses the gate upper bound to eliminate the other shapes,
then the smaller ordered-test value in the final comparison. -/
def Band (n : Noise) := n.p ∈ Icc crossing.p 0.16011

theorem narrow : crossing.p ∈ Ioo (0.16010956 : ℝ) 0.16011 := by
  have h := Diagonal.bracket
  norm_num [Diagonal.lo,Diagonal.hi] at h
  constructor <;> linarith only [h.1,h.2]

theorem start : Band crossing := ⟨le_rfl,narrow.2.le⟩

variable {n : Noise}

theorem Band.range (h : Band n) : n.p ∈ Icc (0.16010956 : ℝ) 0.16011 :=
  ⟨narrow.1.le.trans h.1,h.2⟩

theorem Band.span (h : Band n) : Span n := by
  have b := h.range
  norm_num [Span,Bound.low,Bound.high] at b ⊢
  exact b

theorem Band.window (h : Band n) : Rise.Window n :=
  ⟨by linarith only [h.range.1],h.2⟩

theorem gate : crossing.target = binEntropy crossing.p / 2 := start.window.budget

theorem critical : value crossing = crossing.target := by
  rw [← side_bias,bias_before _ le_rfl,gate,(gateMark_spec crossing).2]

/-- As the noise increases past the crossing, the common mark shrinks. -/
theorem falls {m : Noise} (high : crossing.p ≤ n.p) (up : n.p < m.p) :
    bias m < bias n := by
  have hn : bias n ∈ Icc (0:ℝ) (1/2) :=
    ⟨(bias_mem n).1.le,(first_cap n (mem n)).trans (by norm_num)⟩
  have u : bias n ∈ Icc (0:ℝ) 1 := Ioo_subset_Icc_self (bias_mem n)
  have d := joint_noise_drop up.le hn hn
  have pos : 0 < 1 - bias n - bias n := by
    have z : bias n ≤ 1/4 := first_cap n (mem n)
    linarith
  have e := binEntropy_strictMonoOn ⟨n.pos.le,by linarith [n.small]⟩
    ⟨m.pos.le,by linarith [m.small]⟩ up
  have b := left_noise up.le (q := 0) ⟨le_rfl,zero_le_one⟩ u
  rw [left_zero,left_zero] at b
  apply (sign_bias m u).2.2.mp
  rw [slack_eq,sub_neg]
  exact lt_of_le_of_lt (min_le_right _ _) (d.trans_lt (by
    rw [joint_bias n high,← side_bias]
    exact (sub_lt_self _ (mul_pos pos (sub_pos.mpr e))).trans_le b))

theorem ceiling (h : crossing.p ≤ n.p) : bias n ≤ rate := by
  rcases h.eq_or_lt with e|lt
  · have eq : crossing = n := by
      generalize crossing = k at *
      cases n
      cases k
      cases e
      rfl
    rw [← eq,bias_before _ le_rfl]
    exact le_rfl
  exact (falls le_rfl lt).le.trans_eq (bias_before _ le_rfl)

abbrev cost (n : Noise) (δ : ℝ) := Priority.weighted n 0 δ

def Good (n : Noise) (a δ : ℝ) : Prop :=
  (1 + δ) * value n + ((1 + δ) / 64) * |a - bias n| ≤ cost n δ a a ∧
    2 * ((1 + δ) * value n) + ((1 + δ) / 64) * |a - bias n| ≤
      cost n δ a (bias n) + cost n δ (bias n) a

theorem tie (h : Band n) (δ : ℝ) : cost n δ (bias n) (bias n) = (1 + δ) * value n := by
  rw [cost,weighted,joint_bias n h.1,side_bias]
  ring

variable {t a δ : ℝ}

theorem Good.bound (g : Good n a δ) (h : Band n) (ha : a ∈ Ioo (0 : ℝ) 1) (hd : 0 ≤ δ)
    (mem : t ∈ Icc a (bias n) ∨ t ∈ Icc (bias n) a) :
    (1 + δ) * (value n + |t - bias n| / 64) ≤ cost n δ t t := by
  have left (y : ℝ) (hy : y ∈ Ioo (0:ℝ) 1) := weighted_concave_left n hy.2 le_rfl hd
  have right (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) :=
    weighted_concave_right (α := 0) (β := δ) n hx.2 le_rfl
  have ht : t ∈ segment ℝ a (bias n) := by
    rcases mem with e|e
    · rwa [segment_eq_Icc (e.1.trans e.2)]
    rwa [segment_symm,segment_eq_Icc (e.1.trans e.2)]
  have u := diagonal_chord (f := cost n δ) left right ha (bias_mem n) ht g.1 (tie h δ).ge g.2
  linarith only [u]

end Anchor

end Rati.Condensation.NoisyParity.Masks.Binary

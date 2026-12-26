/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityEstimates
import Rati.Condensation.ParityVector

/-!
# Concentrating a binary event in a four-by-four table

The two sides can be sorted independently. Only a bound on the overlap of
the largest row and column is needed for the middle and small event tests.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Converse
open Real

variable {t : ℝ} {n : Noise}

theorem F_concave : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) F := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy u v hu hv s
  have c := concaveOn_negMulLog.2 (show 1 - x ∈ Set.Ici (0 : ℝ) from sub_nonneg.mpr hx.2)
    (show 1 - y ∈ Set.Ici (0 : ℝ) from sub_nonneg.mpr hy.2) hu hv s
  simp only [F, smul_eq_mul] at c ⊢
  rwa [show 1 - (u * x + v * y) = u * (1 - x) + v * (1 - y) by linarith only [s]]

@[simp] theorem F_zero : F 0 = 0 := by simp [F]

/-- Middle masses violate the budget on the side with the smaller maximum.
Symmetry of h gives the same lower bound at d and 2-d. -/
theorem no_middle (B : Bounds n) (r s : Side t) (hd : B.d ≤ t)
    (overlap : r.a + s.a ≤ t + B.K) (hr : r.sum binEntropy ≤ 4 * n.target)
    (hs : s.sum binEntropy ≤ 4 * n.target) : 1.4 < t := by
  by_contra! ht
  have kd := B.kd
  have sm := B.small
  have pos := B.pos
  have lower : middle B.K B.d ≤ middle B.K t := by
    have c := concentrate strictConcave_binEntropy.concaveOn
      (a := (B.d - B.K) / 2) (b := 1 - (B.d + B.K) / 2)
      (x := (t - B.K) / 2) (y := 1 - (t + B.K) / 2)
      (by linarith) (by linarith) (by linarith) (by linarith) (by ring)
    rw [binEntropy_one_sub, binEntropy_one_sub] at c
    unfold middle
    linarith only [c]
  have large (u : Side t) (hu : u.sum binEntropy ≤ 4 * n.target) : (t + B.K) / 2 < u.a := by
    by_contra! h
    have p := u.pack strictConcave_binEntropy.concaveOn binEntropy_zero h
      (by linarith) (by linarith) (by linarith)
    rw [show t - (t + B.K) / 2 = (t - B.K) / 2 by ring, add_comm] at p
    exact (B.middle_lt.trans_le (lower.trans p)).not_ge hu
  linarith only [large r hr, large s hs, overlap]

/-- Split a total cap t+w between the two maxima. Concentrate each side,
then concentrate the two maxima and their two remainders separately. -/
theorem common_bound (B : Bounds n) (r s : Side t) (ht : t ≤ B.d)
    (overlap : r.a + s.a ≤ t + B.K) :
    F t + F (min t B.K) + F (t - min t B.K) ≤ r.sum F + s.sum F := by
  let w := min t B.K
  let U := max w r.a
  let V := t + w - U
  have pos : 0 ≤ t := by linarith [r.a_le, r.ab, r.bc, r.cd, r.lo]
  have small : t ≤ 1 := by linarith [B.small]
  have hw : 0 ≤ w := le_min pos B.pos.le
  have wt : w ≤ t := min_le_left _ _
  have two : t ≤ 2 * w := by
    have : t / 2 ≤ w := le_min (by linarith) (by linarith [B.twice])
    linarith
  have sum : r.a + s.a ≤ t + w := by
    rw [← sub_le_iff_le_add']
    exact le_min (by linarith [r.a_le, s.a_le]) (by linarith)
  have wu : w ≤ U := le_max_left _ _
  have ut : U ≤ t := max_le wt r.a_le
  have sv : s.a ≤ V := by
    rw [show V = t + w - U by rfl, le_sub_comm]
    exact max_le (by linarith [s.a_le]) (by linarith)
  have eq : U + V = w + t := by unfold V; ring
  have left := r.pack F_concave F_zero (le_max_right w r.a) ut (by linarith) (by linarith)
  have right := s.pack F_concave F_zero sv (by linarith) (by linarith) (by linarith)
  have top := concentrate F_concave hw small wu ut eq
  have other := concentrate F_concave (a := 0) (b := t - w) (x := t - U) (y := t - V)
    le_rfl (by linarith) (by linarith) (by linarith) (by linarith)
  rw [F_zero] at other
  change F t + F w + F (t - w) ≤ _
  linarith only [top, other, left, right]

/-- The only difference of concave terms in the gain bound is convex.
Its derivative is the log of an increasing ratio. -/
private theorem complement_convex :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 0.6) (fun t => 4 * F (t / 4) - F t) := by
  have dF (x : ℝ) (hx : x < 1) : HasDerivAt F (log (1 - x) + 1) x := by
    have d := (hasDerivAt_negMulLog (sub_pos.mpr hx).ne').comp x
      ((hasDerivAt_id' x).const_sub 1)
    rwa [show (-log (1 - x) - 1) * -1 = log (1 - x) + 1 by ring] at d
  have deriv (x : ℝ) (hx : x < 1) :
      HasDerivAt (fun t => 4 * F (t / 4) - F t) (log ((1 - x / 4) / (1 - x))) x := by
    have d := (((dF (x / 4) (by linarith)).comp x (h := fun t : ℝ => t / 4)
      ((hasDerivAt_id' x).div_const 4)).const_mul 4).sub (dF x hx)
    rw [log_div (by linarith) (by linarith)]
    convert d using 1
    · rfl
    ring
  refine MonotoneOn.convexOn_of_deriv (convex_Icc _ _) ?_ ?_ ?_
  · exact fun x hx => (deriv x (by linarith [hx.2])).continuousAt.continuousWithinAt
  · rw [interior_Icc]
    exact fun x hx => (deriv x (by linarith [hx.2])).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro x hx y hy le
    have u : x < 1 := by linarith [hx.2]
    have v : y < 1 := by linarith [hy.2]
    rw [(deriv x u).deriv, (deriv y v).deriv]
    apply log_le_log (div_pos (by linarith) (by linarith))
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    linarith

private theorem gain_chord {K u v p q : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 0.6) (hv : v ∈ Set.Icc (0 : ℝ) 0.6)
    (hp : p ∈ Set.Icc (0 : ℝ) u) (hq : q ∈ Set.Icc (0 : ℝ) v)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (eq : a + b = 1) :
    gain K (a * u + b * v) (a * p + b * q) ≤ a * gain K u p + b * gain K v q := by
  have h := complement_convex.2 hu hv ha hb eq
  have i := F_concave.2 ⟨hp.1, by linarith [hp.2, hu.2]⟩ ⟨hq.1, by linarith [hq.2, hv.2]⟩ ha hb eq
  have j := F_concave.2 (show u - p ∈ Set.Icc (0 : ℝ) 1 from
    ⟨sub_nonneg.mpr hp.2, by linarith [hu.2, hp.1]⟩)
    (show v - q ∈ Set.Icc (0 : ℝ) 1 from ⟨sub_nonneg.mpr hq.2, by linarith [hv.2, hq.1]⟩) ha hb eq
  simp only [smul_eq_mul] at h i j
  rw [show a * (u - p) + b * (v - q) = a * u + b * v - (a * p + b * q) by ring] at j
  unfold gain
  linarith only [h, i, j]

/-- Strict for every nonempty rare event, including when the slack is zero. -/
theorem gain_lt (B : Bounds n) (ht : 0 < t) (hd : t ≤ B.d) :
    gain B.K t (min t B.K) < 4 * slack n := by
  have k : B.K ∈ Set.Icc (0 : ℝ) 0.6 := ⟨B.pos.le, B.kd.trans B.small⟩
  rcases le_total t B.K with le | le
  · rw [min_eq_left le]
    have seg : t ∈ segment ℝ 0 B.K := by rw [segment_eq_Icc B.pos.le]; exact ⟨ht.le, le⟩
    obtain ⟨a, b, ha, hb, eq, h⟩ := seg
    simp only [smul_eq_mul] at h
    have bp : 0 < b := hb.lt_of_ne fun he => by rw [← he] at h; linarith
    have c := gain_chord (K := B.K) (u := 0) (by norm_num) k (p := 0) (by simp)
      ⟨B.pos.le, le_rfl⟩ ha hb eq
    rw [h, show gain B.K 0 0 = 0 by simp [gain]] at c
    linarith only [c, mul_lt_mul_of_pos_left B.gain_K bp,
      mul_nonneg ha (slack_nonneg n), congrArg (· * slack n) eq]
  · rw [min_eq_right le]
    have seg : t ∈ segment ℝ B.K B.d := by rw [segment_eq_Icc B.kd]; exact ⟨le, hd⟩
    obtain ⟨a, b, ha, hb, eq, h⟩ := seg
    simp only [smul_eq_mul] at h
    have c := gain_chord (K := B.K) k ⟨ht.le.trans hd, B.small⟩ ⟨B.pos.le, le_rfl⟩
      ⟨B.pos.le, B.kd⟩ ha hb eq
    rw [h, ← add_mul, eq, one_mul] at c
    rcases ha.eq_or_lt with rfl | ap
    · rw [zero_add] at eq
      subst b
      simpa using c.trans_lt (by simpa using B.gain_d)
    linarith only [c, mul_lt_mul_of_pos_left B.gain_K ap, mul_le_mul_of_nonneg_left B.gain_d.le hb,
      congrArg (· * slack n) eq]

end Rati.Condensation.NoisyParity.Converse

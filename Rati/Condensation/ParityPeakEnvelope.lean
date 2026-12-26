/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityEnvelope
import Rati.Condensation.ParityPeakFloor

/-!
# Pinning the threshold with four costs

Now vary the noise as well as the two marks. On the half-square of
marks, the greatest possible minimum and the least possible maximum
of the four costs coincide at the peak. Each extremum singles out the
crossing noise and its two ordered mark probabilities.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Priority
open Real Set

variable (n : Noise) {x y : ℝ}

/-- The greatest of the gate cost and the three priority costs. -/
def peakUpper (x y : ℝ) := max (binEntropy n.p / 2) (cost n.p x y)

private theorem unit (h : x ∈ Icc (0 : ℝ) (1 / 2)) : x ∈ Icc (0 : ℝ) 1 :=
  ⟨h.1,by linarith only [h.2]⟩

private theorem below_entropy (h : n.p < star.p) : binEntropy n.p < binEntropy star.p :=
  binEntropy_strictMonoOn ⟨n.pos.le,by linarith [n.small]⟩
    ⟨by linarith [star.hp.1],by linarith [star.hp.2]⟩ h

private theorem above_entropy (h : star.p < n.p) : binEntropy star.p < binEntropy n.p :=
  binEntropy_strictMonoOn ⟨by linarith [star.hp.1],by linarith [star.hp.2]⟩
    ⟨n.pos.le,by linarith [n.small]⟩ h

/-- Any three half-probabilities enclose the peak of the unrestricted
optimum between the least and the greatest of four numbers. -/
theorem peak_bracket (hx : x ∈ Icc (0 : ℝ) (1 / 2)) (hy : y ∈ Icc (0 : ℝ) (1 / 2)) :
    binEntropy star.p / 2 ∈ Icc (lowerEnd n x y) (peakUpper n x y) := by
  refine ⟨(trial_bracket n (unit hx) (unit hy)).1.trans (peak n).1,?_⟩
  rw [peakUpper,le_max_iff]
  rcases lt_or_ge n.p star.p with h|h
  · exact Or.inr (by linarith only [cost_before_peak h.le hx hy,below_entropy n h])
  exact Or.inl (div_le_div_of_nonneg_right (binEntropy_strictMonoOn.monotoneOn
    ⟨by linarith [star.hp.1],by linarith [star.hp.2]⟩
    ⟨n.pos.le,by linarith [n.small]⟩ h) (by norm_num))

/-- Even on the full square, the minimum of the four costs has only
one maximizing triple. -/
theorem peak_lower_eq_iff (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    lowerEnd n x y = binEntropy star.p / 2 ↔
      n.p = star.p ∧ x = star.q ∧ y = star.r := by
  constructor
  · intro e
    have v := (peak n).1.antisymm (e.symm.trans_le (trial_bracket n hx hy).1)
    have p := (peak n).2.mp v
    have m := (lowerEnd_eq_iff p.ge hx hy).mp (e.trans v.symm)
    rw [optimum_eq_pinScore,pinScore_before n p.le,
      (marks_at_star n p).1,(marks_at_star n p).2] at m
    exact ⟨p,m⟩
  rintro ⟨p,rfl,rfl⟩
  rw [lowerEnd,minCost,p,star.costs.1,star.costs.2.1,star.costs.2.2,min_self,min_self,min_self]

/-- The maximum has the same unique extremizer on the half-square. -/
theorem peak_upper_eq_iff (hx : x ∈ Icc (0 : ℝ) (1 / 2)) (hy : y ∈ Icc (0 : ℝ) (1 / 2)) :
    peakUpper n x y = binEntropy star.p / 2 ↔
      n.p = star.p ∧ x = star.q ∧ y = star.r := by
  constructor
  · intro e
    unfold peakUpper at e
    have h := max_le_iff.mp e.le
    have p : n.p = star.p := by
      rcases lt_trichotomy n.p star.p with l|s|r
      · linarith only [cost_before_peak l.le hx hy,below_entropy n l,h.2]
      · exact s
      linarith only [above_entropy n r,h.1]
    have a := (pinScore_pinned n p.ge).optimal (unit hx) (unit hy)
    rw [pinScore_before n p.le,(marks_at_star n p).1,(marks_at_star n p).2,p] at a
    rw [p] at h
    exact ⟨p,a.mp h.2⟩
  rintro ⟨p,rfl,rfl⟩
  rw [peakUpper,cost,p,star.costs.1,star.costs.2.1,star.costs.2.2,max_self,max_self,max_self]

/-- Maximize the least of the four costs or minimize the greatest.
Both extrema are attained, each at the same unique triple. -/
theorem peak_duality :
    IsGreatest {t | ∃ m : Noise, ∃ u ∈ Icc (0 : ℝ) (1 / 2),
      ∃ v ∈ Icc (0 : ℝ) (1 / 2), lowerEnd m u v = t} (binEntropy star.p / 2) ∧
    IsLeast {t | ∃ m : Noise, ∃ u ∈ Icc (0 : ℝ) (1 / 2),
      ∃ v ∈ Icc (0 : ℝ) (1 / 2), peakUpper m u v = t} (binEntropy star.p / 2) := by
  have q : star.q ∈ Icc (0 : ℝ) (1 / 2) :=
    ⟨by linarith only [star.hq.1],by linarith only [star.hq.2]⟩
  have r : star.r ∈ Icc (0 : ℝ) (1 / 2) :=
    ⟨by linarith only [star.hr.1],by linarith only [star.hr.2]⟩
  have l := (peak_lower_eq_iff crossingNoise (unit q) (unit r)).mpr ⟨rfl,rfl,rfl⟩
  have u := (peak_upper_eq_iff crossingNoise q r).mpr ⟨rfl,rfl,rfl⟩
  refine ⟨⟨⟨_,_,q,_,r,l⟩,?_⟩,⟨⟨_,_,q,_,r,u⟩,?_⟩⟩
  · rintro _ ⟨m,_,a,_,b,rfl⟩
    exact (peak_bracket m a b).1
  rintro _ ⟨m,_,a,_,b,rfl⟩
  exact (peak_bracket m a b).2

/-- An inverse-free error estimate for an approximate crossing.
Both the trial gate and the true peak lie in the four-cost interval. -/
theorem peak_error (hx : x ∈ Icc (0 : ℝ) (1 / 2)) (hy : y ∈ Icc (0 : ℝ) (1 / 2)) :
    |binEntropy n.p - binEntropy star.p| ≤ 2 * (peakUpper n x y - lowerEnd n x y) := by
  have h := peak_bracket n hx hy
  have l : lowerEnd n x y ≤ binEntropy n.p / 2 := min_le_left _ _
  have u : binEntropy n.p / 2 ≤ peakUpper n x y := le_max_left _ _
  exact abs_le.mpr ⟨by linarith only [h.2,l],by linarith only [h.1,u]⟩

/-- Why the upper estimate needs a mark restriction. When both marks
always fire, the greatest cost is just the flip entropy. -/
theorem peakUpper_one : peakUpper n 1 1 = binEntropy n.p := by
  have h := binEntropy_nonneg n.pos.le (by linarith only [n.small])
  simp only [peakUpper,cost,joint_one,side,left,mul_one,binEntropy_one_sub,
    sub_self,zero_mul,add_zero]
  rw [show (binEntropy n.p + binEntropy n.p) / 2 = binEntropy n.p by ring]
  have le : binEntropy n.p / 2 ≤ binEntropy n.p := by linarith
  rw [max_eq_right le,max_eq_left h,max_eq_right le]

end Rati.Condensation.NoisyParity.Masks.Priority

/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityCrossingLaw

/-!
# Enclosing the unrestricted minimum with three rational inputs

Supply a noise and two trial mark probabilities. The result is a pair
of rational bounds. The trial need not be optimal or accompanied by any
choice of branch. The calculation uses the same logarithm estimates as
the original crossing bracket.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Priority.Trial
open Real Set Rati.Condensation.Bracket

def jointB (p q r : ℚ) :=
  add (add (add (add (ln 2) (neg (Bracket.binary p))) (firstB p q r)) (otherB p q))
    (neg (totalB p q r))

/-- The gate caps the upper endpoint for the fixed-noise problem
and joins the maximum for the peak. The lower endpoint is common. -/
def estimateWith (combine : ℚ → ℚ → ℚ) (p q r : ℚ) : Bounds :=
  let a := firstB p q r
  let b := otherB p q
  let j := jointB p q r
  let g := scale (1/2) (Bracket.binary p)
  ⟨min g.lo (min (min a.lo b.lo) j.lo),combine g.hi (max (max a.hi b.hi) j.hi)⟩

/-- Outward bounds from one evaluation of the three costs and the gate. -/
def estimate (p q r : ℚ) : Bounds := estimateWith min p q r

variable {p q r l u : ℚ} {n : Noise}

theorem unit {x : ℚ} (h : x ∈ Ioo (0 : ℚ) 1) : (x:ℝ) ∈ Icc (0:ℝ) 1 :=
  ⟨(Rat.cast_pos.mpr h.1).le,by exact_mod_cast h.2.le⟩

theorem noise_mem (sample : n.p = p) : p ∈ Ioo (0 : ℚ) 1 :=
  ⟨Rat.cast_pos.mp (n.pos.trans_eq sample),
    Rat.cast_lt.mp (by rw [← sample,Rat.cast_one]; linarith [n.small])⟩

theorem cost_estimates (sample : n.p = p)
    (hq : q ∈ Ioo (0 : ℚ) 1) (hr : r ∈ Ioo (0 : ℚ) 1) :
    Holds (firstB p q r) (left p q r) ∧ Holds (otherB p q) (side p q) ∧
    Holds (jointB p q r) (joint p q r) ∧
    Holds (scale (1/2) (Bracket.binary p)) (binEntropy p / 2) := by
  have hp := noise_mem sample
  obtain ⟨a,b,e,g⟩ := estimates p q r hp hq hr
  refine ⟨a,b,?_,g⟩
  simpa only [jointB,joint,sub_eq_add_neg] using
    ((((two.add (binary_spec hp).neg).add a).add b).add e.neg)

theorem estimate_spec (sample : n.p = p)
    (hq : q ∈ Ioo (0 : ℚ) 1) (hr : r ∈ Ioo (0 : ℚ) 1) :
    Holds (estimate p q r) (optimum n) := by
  obtain ⟨a,b,j,g⟩ := cost_estimates sample hq hr
  have h := trial_bracket n (unit hq) (unit hr)
  unfold lowerEnd minCost upperEnd cost at h
  rw [sample] at h
  change ((estimate p q r).lo:ℝ) ≤ _ ∧ _ ≤ ((estimate p q r).hi:ℝ)
  dsimp only [estimate,estimateWith]
  push_cast
  exact ⟨(min_le_min g.1 (min_le_min (min_le_min a.1 b.1) j.1)).trans h.1,
    h.2.trans (min_le_min g.2 (max_le_max (max_le_max a.2 b.2) j.2))⟩

/-- A short certificate for any requested interval. Only the proposals are
rational. The enclosed optimum ranges over arbitrary real mask laws. -/
def check (p q r l u : ℚ) : Bool :=
  decide (q ∈ Ioo (0 : ℚ) 1 ∧ r ∈ Ioo (0 : ℚ) 1 ∧
    l ≤ (estimate p q r).lo ∧ (estimate p q r).hi ≤ u)

theorem bound (sample : n.p = p) (ok : check p q r l u) : optimum n ∈ Icc (l:ℝ) u := by
  rw [check,decide_eq_true_eq] at ok
  obtain ⟨hq,hr,a,b⟩ := ok
  have h := estimate_spec sample hq hr
  exact ⟨(Rat.cast_le.mpr a).trans h.1,h.2.trans (Rat.cast_le.mpr b)⟩

/-- Two extra singleton comparisons at each of two diagonal corners
turn the score enclosure into a simultaneous enclosure of the marks. -/
def checkMarks (p q r a b c d : ℚ) : Bool :=
  let z := estimate p q r
  decide (pHi ≤ p ∧ q ∈ Ioo (0 : ℚ) 1 ∧ r ∈ Ioo (0 : ℚ) 1 ∧
    a ∈ Ioo (0 : ℚ) 1 ∧ b ∈ Ioo (0 : ℚ) 1 ∧ c ∈ Ioo (0 : ℚ) 1 ∧ d ∈ Ioo (0 : ℚ) 1 ∧
    (otherB p a).hi ≤ z.lo ∧ (firstB p a c).hi ≤ z.lo ∧
    z.hi ≤ (otherB p b).lo ∧ z.hi ≤ (firstB p b d).lo)

theorem marks {a b c d : ℚ} (sample : n.p = p) (ok : checkMarks p q r a b c d) :
    firstMark n (optimum n) ∈ Icc (a:ℝ) b ∧ secondMark n (optimum n) ∈ Icc (c:ℝ) d := by
  simp only [checkMarks,decide_eq_true_eq] at ok
  obtain ⟨h,hq,hr,ha,hb,hc,hd,ll,lr,ul,ur⟩ := ok
  have hp := noise_mem sample
  have lo := estimates p a c hp ha hc
  have hi := estimates p b d hp hb hd
  have z := estimate_spec sample hq hr
  have root : Pinned n (optimum n) := by
    rw [optimum_eq_pinScore]
    exact pinScore_pinned n ((star.noise.2.le.trans (Rat.cast_le.mpr h)).trans_eq sample.symm)
  apply root.enclose (unit ha) (unit hb) (unit hc) (unit hd) <;> rw [sample]
  · exact lo.2.1.2.trans ((Rat.cast_le.mpr ll).trans z.1)
  · exact lo.1.2.trans ((Rat.cast_le.mpr lr).trans z.1)
  · exact z.2.trans ((Rat.cast_le.mpr ul).trans hi.2.1.1)
  · exact z.2.trans ((Rat.cast_le.mpr ur).trans hi.1.1)

end Rati.Condensation.NoisyParity.Masks.Priority.Trial

/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityRiskFlags

/-!
# Bayes errors on the two sides of the pin

The second mark is larger. The same decoder works for either bit,
but its error is strictly smaller on the second bit.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Risk
open Real Set Priority Weak Rati.Learning

abbrev first (n : Noise) := firstMark n (pinScore n)
abbrev second (n : Noise) := secondMark n (pinScore n)

/-- False indexes the bit with priority, true the other bit. -/
def pinned (n : Noise) := rate n.p (first n) (second n)

variable {n : Noise}

theorem small (hi : star.p ≤ n.p) : second n ≤ 0.15 :=
  (marks_le_star hi).2.trans (by linarith only [Trial.peak_marks_precise.2.2])

private theorem low_price {q r : ℝ} (hq : q ∈ Icc (0 : ℝ) 0.15)
    (hr : r ∈ Icc (0 : ℝ) 0.15) : 0.58 * r ≤ Priority.left n.p q r := by
  have hp := mul_nonneg n.pos.le hr.1
  have a := binary_chord hp (by nlinarith only [hr.1,hr.2,n.small])
  have b := binary_chord (show 0 ≤ (1-n.p)*r by nlinarith only [hr.1,n.small])
    (by linarith only [hr.2,hp])
  have g : 0.58 * r ≤ (1 - q)*r*log 2 := by
    have c : 0.85*r ≤ (1 - q)*r := by linarith only [mul_le_mul_of_nonneg_right hq.2 hr.1]
    have nn : 0 ≤ (1 - q)*r := ((mul_nonneg (by norm_num : (0:ℝ) ≤ 0.85) hr.1).trans c)
    linarith only [mul_le_mul_of_nonneg_left ln_two.1 nn,c,hr.1]
  unfold Priority.left
  linarith only [a,g,mul_le_mul_of_nonneg_left b (show 0 ≤ 1-q by linarith only [hq.2]),
    mul_nonneg hq.1 (mul_nonneg hp (by linarith only [ln_two.1] : 0 ≤ log 2))]

/-- The larger mark stays below two fifths of the correlation. -/
theorem below_corr (hi : star.p ≤ n.p) : second n < 0.4 * corr n := by
  by_cases h : High n
  · have g := pinScore_pinned n hi
    obtain ⟨l,e,_⟩ := g.biases
    have a := low_price (n := n) ⟨l.le,e.le.trans (small hi)⟩ ⟨(l.trans e).le,small hi⟩
    rw [g.costs.1] at a
    linarith only [a,h.pin_lt,h.info,mul_le_mul_of_nonneg_left h.bound (corr_pos n).le,
      corr_pos n]
  unfold High at h
  linarith only [small hi,not_le.mp h]

theorem readable (hi : star.p ≤ n.p) : (1 - n.p) * first n ≤ 1 - 2 * n.p := by
  have r := (pinScore_pinned n hi).biases
  have u : first n < second n := r.2.1
  have c : (1 - n.p) * first n ≤ corr n := by
    linarith only [u,below_corr hi,corr_pos n,mul_pos n.pos (show 0 < first n from r.1)]
  exact c

theorem formula (p q r : ℝ) :
    rate p q r false = (1 - q - (1 - 2*p)*r + (1 - p)*q*r) / 2 ∧
    rate p q r true = (1 - r - (1 - 2*p)*q + (1 - p)*q*r) / 2 := by
  simp [rate,firstGain,secondGain]
  constructor <;> ring

theorem difference (n : Noise) :
    pinned n false - pinned n true = n.p * (second n - first n) := by
  rw [pinned,(formula _ _ _).1,(formula _ _ _).2]
  ring

theorem better_second (hi : star.p ≤ n.p) : pinned n true < pinned n false := by
  rw [← sub_pos,difference]
  exact mul_pos n.pos (sub_pos.mpr (pinScore_pinned n hi).biases.2.1)

theorem worse_than_copy (hi : star.p ≤ n.p) : n.p + 0.225 * corr n < pinned n true := by
  obtain ⟨p,e,_⟩ := (pinScore_pinned n hi).biases
  have b : first n ≤ 0.15 := e.le.trans (small hi)
  have c := mul_le_mul_of_nonneg_left b (corr_pos n).le
  have d := mul_pos (mul_pos (show 0 < 1 - n.p by linarith [n.small])
    (show 0 < first n from p)) (show 0 < second n from p.trans e)
  have g := below_corr hi
  rw [pinned,(formula _ _ _).2]
  unfold corr at *
  linarith only [g,c,d]

/-- Either bit's error, using its own mark probability first. -/
def errorAt (p x y : ℝ) := (1 - x - (1 - 2*p)*y + (1-p)*x*y) / 2

private theorem increase {m : Noise} (up : n.p < m.p) {x y u v : ℝ}
    (hx : x ∈ Ioc (0 : ℝ) (corr n)) (hy : y ∈ Ioc (0 : ℝ) (corr n))
    (small : u ∈ Ioo (0 : ℝ) x) (lt : v ∈ Ioo (0 : ℝ) y) :
    errorAt n.p x y < errorAt m.p u v := by
  have a : 0 < 1 - (1-n.p)*y := by
    linarith only [hy.2,corr_lt n,mul_pos n.pos hy.1]
  have b : 0 < 1 - 2*n.p - (1-n.p)*u := by
    have h := small.2.trans_le hx.2
    unfold corr at h
    linarith only [h,mul_pos n.pos small.1]
  have c : 0 < 2-u := by linarith only [small.2,hx.2,corr_lt n]
  rw [errorAt,errorAt]
  linarith only [mul_pos (sub_pos.mpr small.2) a,mul_pos (sub_pos.mpr lt.2) b,
    mul_pos (mul_pos (sub_pos.mpr up) lt.1) c]

/-- Prediction gets strictly harder as the optimal compression score falls. -/
theorem rises {m : Noise} (hi : star.p ≤ n.p) (up : n.p < m.p) (i : Bool) :
    pinned n i < pinned m i := by
  obtain ⟨l,g,_⟩ := (pinScore_pinned n hi).biases
  obtain ⟨s,t,_⟩ := (pinScore_pinned m (hi.trans up.le)).biases
  have y : second n ≤ corr n := by linarith only [below_corr hi,corr_pos n]
  obtain ⟨a,b⟩ := marks_fall hi up
  unfold pinned first second
  cases i
  · rw [(formula _ _ _).1,(formula _ _ _).1]
    exact increase up ⟨l,g.le.trans y⟩ ⟨l.trans g,y⟩ ⟨s,a⟩ ⟨s.trans t,b⟩
  rw [(formula _ _ _).2,(formula _ _ _).2,mul_right_comm (1 - n.p),mul_right_comm (1 - m.p)]
  exact increase up ⟨l.trans g,y⟩ ⟨l,g.le.trans y⟩ ⟨s.trans t,b⟩ ⟨s,a⟩

end Rati.Condensation.NoisyParity.Masks.Risk

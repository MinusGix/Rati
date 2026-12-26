/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ConditionalCharge
import Rati.Condensation.ParityConcentration

/-!
# Changing the noise while keeping the encoder

Reweight every extended world by the likelihood ratio on its original
parity pair. The effect on a fixed expected cost depends only on its
mean and the amount spent on agreements.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Rise
open Real Set Rati.Learning TwoReader

variable {E U V S : Type} [Fintype E] [Fintype U] [Fintype V]
  {n m : Noise} {ρ : Law E} {μ : Law U} {ν : Law V} {proj : E → World U V}

def same (w : World U V) : ℝ := if w.1.1 = w.2.1 then 1 else 0

/-- The likelihood ratio is constant on each of the two parity relations. -/
def ratio (n m : Noise) (w : World U V) :=
  if w.1.1 = w.2.1 then (1 - m.p) / (1 - n.p) else m.p / n.p

omit [Fintype U] [Fintype V] in
theorem ratio_pos (n m : Noise) (w : World U V) : 0 < ratio n m w := by
  unfold ratio
  split
  · exact div_pos (by linarith only [m.small]) (by linarith only [n.small])
  exact div_pos m.pos n.pos

theorem scaled (n m : Noise) (μ : Law U) (ν : Law V) (w : World U V) :
    (law n μ ν).p w * ratio n m w = (law m μ ν).p w := by
  have pos : 0 < 1 - n.p := by linarith only [n.small]
  have hp := n.pos
  simp only [law_apply,ratio,cell]
  split <;> field_simp

/-- Preserve the entire extension conditional on the two reports.
All maps, including the shared record, can be reused verbatim. -/
def move (push : ρ.Push (law n μ ν) proj) (m : Noise) : Law E where
  p := {
    prob := fun w => ρ.p w * ratio n m (proj w)
    nonneg := fun w => mul_nonneg (ρ.pos _).le (ratio_pos n m _).le
    sum_eq_one := by
      rw [push.expect (ratio n m)]
      simp_rw [scaled]
      exact (law m μ ν).p.sum_eq_one }
  pos := fun w => mul_pos (ρ.pos _) (ratio_pos n m _)

theorem move_push (push : ρ.Push (law n μ ν) proj) (m : Noise) :
    (move push m).Push (law m μ ν) proj := by
  intro a
  rw [← scaled n m μ ν a,← push a,Law.mass,Law.mass,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro w _
  split
  · rename_i eq
    change ρ.p w * ratio n m (proj w) = _
    rw [eq]
  rw [zero_mul]

/-- The part of the expected charge attributable to agreements, with
its original probability weight. -/
def onAgreements (ρ : Law E) (proj : E → World U V) (f : E → ℝ) :=
  ρ.p.expect (fun w => same (proj w) * f w)

theorem change (push : ρ.Push (law n μ ν) proj) (m : Noise) (f : E → ℝ) :
    n.p * (1 - n.p) * ((move push m).p.expect f - ρ.p.expect f) =
      (m.p - n.p) * ((1 - n.p) * ρ.p.expect f - onAgreements ρ proj f) := by
  simp only [onAgreements,ProbDist.expect,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro w _
  change n.p * (1 - n.p) * (ρ.p w * ratio n m (proj w) * f w - _) = _
  have hp := n.pos
  have pos : 0 < 1 - n.p := by linarith only [n.small]
  simp only [ratio,same]
  split <;> field_simp <;> ring

theorem given_change (push : ρ.Push (law n μ ν) proj) (m : Noise)
    (s : E → S) {X : Type} (x : E → X) :
    n.p * (1 - n.p) * ((move push m).given s x - ρ.given s x) ≤
      (m.p - n.p) * ((1 - n.p) * ρ.given s x -
        onAgreements ρ proj (ρ.charge s x)) := by
  have le : (move push m).given s x ≤ (move push m).p.expect (ρ.charge s x) :=
    ρ.given_le_charge (move push m) id s x
  have h := change push m (ρ.charge s x)
  rw [ρ.expect_charge] at h
  exact (mul_le_mul_of_nonneg_left (sub_le_sub le le_rfl)
    (mul_nonneg n.pos.le (by linarith only [n.small]))).trans_eq h

/-- Even if all of the old entropy came from agreements, the
fraction (1-q)/(1-p) of it would still be paid at the new noise. -/
theorem entropy_change (push : ρ.Push (law n μ ν) proj) (up : n.p ≤ m.p)
    (s : E → S) :
    (1 - m.p) * ρ.H s ≤ (1 - n.p) * (move push m).H s := by
  let σ := move push m
  have a := cross_entropy ρ σ s s (Subset.refl _)
  apply le_trans (mul_le_mul_of_nonneg_left a (by linarith only [m.small]))
  rw [ProbDist.expect,Law.H,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro w _
  have bound : σ.mass s (s w) ≤ 1 := by
    rw [← σ.p.sum_eq_one,Law.mass]
    exact Finset.sum_le_sum fun i _ => by split <;> simp [σ.p.nonneg]
  have z := neg_nonneg.mpr (log_nonpos (σ.mass_pos s w).le bound)
  rw [← mul_assoc,← mul_assoc (1 - n.p)]
  apply mul_le_mul_of_nonneg_right _ z
  change (1-m.p) * ρ.p w ≤ (1-n.p) * (ρ.p w * ratio n m (proj w))
  rw [mul_comm,← mul_assoc,mul_comm (1-n.p),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (ρ.pos w).le
  unfold ratio
  split
  · rw [mul_comm (1 - n.p),div_mul_cancel₀ _ (by linarith only [n.small] : 1-n.p ≠ 0)]
  have u := n.pos
  field_simp
  linarith only [up]

/-- A uniform cap on the change of a singleton. The same encoder
is used at both noise levels. -/
theorem given_bound (push : ρ.Push (law n μ ν) proj) (up : n.p ≤ m.p)
    (low : 0.15895 ≤ n.p) {s : E → S} {X : Type} {x : E → X}
    (small : ρ.given s x ≤ 0.22)
    (agree : 0.08 ≤ onAgreements ρ proj (ρ.charge s x)) :
    (move push m).given s x ≤ ρ.given s x + 0.786 * (m.p - n.p) := by
  have den : 0 < 1 - n.p := by linarith only [n.small]
  have step : (1 - n.p) * ρ.given s x - onAgreements ρ proj (ρ.charge s x) ≤
      n.p * (1 - n.p) * 0.786 := by
    have a := mul_le_mul_of_nonneg_left small den.le
    have b := mul_le_mul_of_nonneg_right low den.le
    linarith only [low,agree,a,b]
  apply le_of_mul_le_mul_left _ (mul_pos n.pos den)
  linarith only [given_change push m s x,mul_le_mul_of_nonneg_left step (sub_nonneg.mpr up)]

theorem entropy_bound (push : ρ.Push (law n μ ν) proj) (up : n.p ≤ m.p)
    (high : n.p ≤ 0.16011) {s : E → S} (small : ρ.H s ≤ 0.62) :
    ρ.H s - 0.74 * (m.p - n.p) ≤ (move push m).H s := by
  have step : ρ.H s ≤ (1 - n.p) * 0.74 := by linarith only [small,high]
  apply le_of_mul_le_mul_left _ (show 0 < 1 - n.p by linarith only [n.small])
  linarith only [entropy_change push up s,mul_le_mul_of_nonneg_left step (sub_nonneg.mpr up)]

end Rati.Condensation.NoisyParity.Masks.Rise

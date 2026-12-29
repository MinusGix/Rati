/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.IntegratedComparison

/-! # A local interval in Fisher units

The center m and half-width M are both in units of
inverse square root information. Every alternative and
every sampling point in the interval has the same error budget.
-/

noncomputable section
namespace Rati.SLT.Switch
open Real Set MeasureTheory Rati.Learning LawFamily Filter Asymptotics
open scoped Topology

variable {A : Type*} [Fintype A] {P : unitInterval → ProbDist A ℝ}
    {Z X : A → ℝ} {G m M w b u t a d e K L T U : ℝ} {f : A → Bool}
    {p q : ProbDist A ℝ} {g : A → ℝ} {s v : unitInterval}

structure ScoreWindow (P : unitInterval → ProbDist A ℝ) (Z : A → ℝ) (K G m M : ℝ) : Prop where
  score : QuadraticScore P Z (G ^ 2) (K * G ^ 2)
  continuous : ∀ y, Continuous fun u => P u y
  budget : 0 ≤ K
  info : 1 ≤ G
  width : 1 ≤ M
  center : M ≤ m
  inside : m + M ≤ G / 2

def localEvidence (P : unitInterval → ProbDist A ℝ) (G a : ℝ) :=
  logEvidence P (localFraction G a)

def scoreApprox (u a x : ℝ) := a * (x + u - a / 2)

def windowError (K G m M : ℝ) :=
  √(2 * K * ((m + M) ^ 3 / G)) + 2 * K * ((m + M) ^ 3 / G)

namespace ScoreWindow

variable (h : ScoreWindow P Z K G m M)
include h

theorem scale : 0 < G := zero_lt_one.trans_le h.info

theorem radius : 0 < M := zero_lt_one.trans_le h.width

theorem end_le : m + M ≤ G := h.inside.trans (half_le_self h.scale.le)

theorem mem (ht : |t| ≤ M) : m + t ∈ Icc 0 G :=
  ⟨by linarith only [(abs_le.mp ht).1, h.center],
    by linarith only [(abs_le.mp ht).2, h.end_le]⟩

theorem half (ht : |t| ≤ M) : (localFraction G (m + t)).val ≤ 1 / 2 := by
  rw [localFraction_val h.scale (h.mem ht), div_le_iff₀ h.scale]
  linarith only [h.inside, (abs_le.mp ht).2]

theorem error_nonneg : 0 ≤ windowError K G m M := by
  have := h.budget
  have := h.scale
  have := h.radius
  have := h.radius.trans_le h.center
  unfold windowError
  positivity

theorem local_error (ht : |t| ≤ M) (hu : |u| ≤ M) :
    likelihoodError (K * G ^ 2) (localFraction G (m + t)).val
      (localFraction G (m + u)).val ≤ windowError K G m M := by
  let v := (localFraction G (m + t)).val
  let s := (localFraction G (m + u)).val
  let r := (m + M) / G
  have hv : v ≤ r := by
    unfold v r
    rw [localFraction_val h.scale (h.mem ht)]
    exact div_le_div_of_nonneg_right (by linarith [(abs_le.mp ht).2]) h.scale.le
  have hs : s ≤ r := by
    unfold s r
    rw [localFraction_val h.scale (h.mem hu)]
    exact div_le_div_of_nonneg_right (by linarith [(abs_le.mp hu).2]) h.scale.le
  have hz : 0 ≤ s := (localFraction G (m + u)).property.1
  have hk := h.budget
  have hr := hz.trans hs
  have hh : K * G ^ 2 * r ^ 2 * (r + r) = 2 * K * ((m + M) ^ 3 / G) := by
    have := h.scale
    unfold r
    field_simp
    ring
  have hsq : s ^ 2 ≤ r := by
    rw [sq]
    exact (mul_le_of_le_one_right hz (localFraction G (m + u)).property.2).trans hs
  have hz' : 0 ≤ v := (localFraction G (m + t)).property.1
  unfold likelihoodError windowError
  rw [← hh]
  change √(K * G ^ 2 * s ^ 2 * (v + s ^ 2)) + K * G ^ 2 * s ^ 2 * (v + s) ≤ _
  gcongr

end ScoreWindow

theorem ScoreWindow.approx (h : ScoreWindow P Z K G m M) (ht : |t| ≤ M) :
    ∃ c : ProbDist.Coupling (P 0) (P (localFraction G (m + t))),
      ∀ u : ℝ, |u| ≤ M →
        c.law.expect (fun y => |localEvidence P G (m + u) y.2 -
          scoreApprox (m + t) (m + u) (normScore Z G y.1)|) ≤ windowError K G m M := by
  obtain ⟨c, hc⟩ := h.score.approx (localFraction G (m + t))
  refine ⟨c, fun u hu => ?_⟩
  refine le_trans ?_ ((hc _ (h.half hu)).trans (h.local_error ht hu))
  refine c.law.expect_mono (fun y => le_of_eq ?_)
  unfold localEvidence
  congr 2
  rw [quadraticLog, localFraction_val h.scale (h.mem ht),
    localFraction_val h.scale (h.mem hu), normScore, scoreApprox]
  have := h.scale
  field_simp
  ring

end Rati.SLT.Switch

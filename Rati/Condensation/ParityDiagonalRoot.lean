/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityDiagonalPin
import Rati.Condensation.ParityDiagonalTest
import Rati.Condensation.ParityTrialCosts

/-!
# The sharp threshold for binary masks with ordered local tests

Two interval comparisons at a single mark locate the unique scalar
intersection. Below it the gate remains optimal among all such tests.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Priority.Diagonal
open Real Set

/-- Rational comparisons at just one proposed bias for both endpoints.
If both costs exceed the gate, a smaller mark cannot save the joint
budget and a larger one cannot save the singleton budget. -/
theorem negative {n : Noise} {q : ℝ} (hq : q ∈ Icc (0 : ℝ) (1 / 2))
    (h : binEntropy n.p / 2 ≤ side n.p q) (j : binEntropy n.p / 2 < joint n.p q q) :
    pinning n < 0 := by
  have small : q < 1 := by linarith only [hq.2]
  have low := (first_le_iff n (end_mem n) ⟨hq.1,small.le⟩).mpr h
  have le := (gateMark_lt n).le
  exact sub_neg.mpr (j.trans_le (((joint_strict_right n small).antitoneOn le small.le low).trans
    ((joint_strict_left n (gateMark_lt n)).antitoneOn le small.le low)))

theorem positive {n : Noise} {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1)
    (h : side n.p q < binEntropy n.p / 2) (j : joint n.p q q < binEntropy n.p / 2) :
    0 < pinning n := by
  have k := lower n hq
  rw [cost_eq n hq] at k
  exact sub_pos.mpr ((value_lt n (end_mem n)).mp (k.trans_lt (max_lt h j)))

def lo : ℚ := 0.160109564507229876
def hi : ℚ := 0.160109564507229878
def trial : ℚ := 0.1274276987524783398

theorem low_sign {n : Noise} (p : n.p = lo) : pinning n < 0 := by
  have ok : trial ∈ Ioo (0 : ℚ) 1 := by decide +kernel
  obtain ⟨_,s,j,t⟩ := Trial.cost_estimates p ok ok
  apply negative (q := trial) (by norm_num [trial])
  · rw [p]
    exact (t.lt s (by decide +kernel)).le
  rw [p]
  exact t.lt j (by decide +kernel)

theorem high_sign {n : Noise} (p : n.p = hi) : 0 < pinning n := by
  have ok : trial ∈ Ioo (0 : ℚ) 1 := by decide +kernel
  obtain ⟨_,s,j,t⟩ := Trial.cost_estimates p ok ok
  apply positive (Trial.unit ok)
  · rw [p]
    exact s.lt t (by decide +kernel)
  rw [p]
  exact j.lt t (by decide +kernel)

theorem exists_crossing :
    ∃ n : Noise, n.p ∈ Ioo (lo : ℝ) hi ∧ pinning n = 0 := by
  let W := Icc (lo : ℝ) hi
  let f : W → Noise := fun p =>
    ⟨p,(by norm_num [lo] : (0 : ℝ) < lo).trans_le p.property.1,
      p.property.2.trans_lt (by norm_num [hi])⟩
  have le : (lo : ℝ) ≤ hi := by norm_num [lo,hi]
  let a : W := ⟨lo,left_mem_Icc.mpr le⟩
  let b : W := ⟨hi,right_mem_Icc.mpr le⟩
  have l := low_sign (n := f a) rfl
  have u := high_sign (n := f b) rfl
  have cont := continuous_pinning f continuous_subtype_val
  have : PreconnectedSpace W := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  obtain ⟨p,_,e⟩ := isPreconnected_univ.intermediate_value (mem_univ a) (mem_univ b)
    cont.continuousOn (show 0 ∈ Icc (pinning (f a)) (pinning (f b)) from ⟨l.le,u.le⟩)
  refine ⟨f p,⟨p.property.1.lt_of_ne ?_,p.property.2.lt_of_ne ?_⟩,e⟩
  · intro eq
    exact (low_sign (n := f p) eq.symm).ne e
  intro eq
  exact (high_sign (n := f p) eq).ne' e

/-- The first noise where the best equal marks tie the gate. -/
def crossing : Noise := exists_crossing.choose

theorem bracket : crossing.p ∈ Ioo (lo : ℝ) hi := exists_crossing.choose_spec.1

theorem zero : pinning crossing = 0 := exists_crossing.choose_spec.2

theorem after_star : star.p < crossing.p :=
  star.noise.2.trans ((by norm_num [pHi,lo] : (pHi : ℝ) < lo).trans bracket.1)

theorem before_17 : crossing.p < 0.17 := bracket.2.trans (by norm_num [hi])

theorem sign (n : Noise) : 0 < pinning n ↔ crossing.p < n.p := by
  refine ⟨fun h => lt_of_not_ge fun e => ?_,fun h => zero.symm.trans_lt (strict crossing h)⟩
  rcases e.eq_or_lt with eq|lt
  · have e' : n = crossing := by
      generalize crossing = m at *
      cases n
      cases m
      cases eq
      rfl
    rw [e',zero] at h
    exact lt_irrefl _ h
  exact (strict n lt).not_ge (zero.trans_le h.le)

/-- A sharp threshold for *all* local tests with identical binary masks. -/
theorem test_iff (n : Noise) :
    (∃ t ∈ testScores n, t < n.target) ↔ crossing.p < n.p :=
  (improves_iff n).trans ((value_lt_iff n).trans (sign n))

theorem unique (n : Noise) : pinning n = 0 ↔ n = crossing := by
  constructor
  · intro h
    have eq : n.p = crossing.p := by
      rcases lt_trichotomy n.p crossing.p with l|e|l
      · exact ((strict n l).ne (h.trans zero.symm)).elim
      · exact e
      exact ((strict crossing l).ne (zero.trans h.symm)).elim
    generalize crossing = m at *
    cases n
    cases m
    cases eq
    rfl
  rintro rfl
  exact zero

theorem costs_match :
    let q := gateMark crossing
    side crossing.p q = binEntropy crossing.p / 2 ∧
      joint crossing.p q q = binEntropy crossing.p / 2 :=
  ⟨(gateMark_spec crossing).2,(sub_eq_zero.mp zero).symm⟩

end Rati.Condensation.NoisyParity.Masks.Priority.Diagonal

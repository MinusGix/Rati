/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.EstimableFeatures

/-! # Minimax squared error with partially identifying tests

Continuous tests on a compact model may leave an interval of
possible decisions even when learned exactly. A noisy estimate
of a suitable finite vector of tests still allows worst-case
squared error arbitrarily close to the squared half-width.
-/

noncomputable section
namespace Rati.Learning.Experiments
open Filter Set
open scoped Topology

variable {Θ Y : Type*} [Fintype Y] {p : Θ → ProbDist Y ℝ} {F : Θ → ℝ}

/-- Infimum of worst-case squared risk over deterministic rules.
For a bounded target the set of admissible bounds is nonempty. -/
def minimaxMSE (p : Θ → ProbDist Y ℝ) (F : Θ → ℝ) :=
  sInf {b : ℝ | ∃ f : Y → ℝ, ∀ x, (p x).expect (fun y => (f y - F x) ^ 2) ≤ b}

theorem minimaxMSE_le [Nonempty Θ] {b : ℝ} (f : Y → ℝ)
    (hf : ∀ x, (p x).expect (fun y => (f y - F x) ^ 2) ≤ b) : minimaxMSE p F ≤ b := by
  refine csInf_le ⟨0, ?_⟩ ⟨f, hf⟩
  rintro c ⟨g, hg⟩
  exact le_trans (Finset.sum_nonneg fun y _ => mul_nonneg ((p _).nonneg y) (sq_nonneg _))
    (hg (Classical.arbitrary Θ))

theorem le_minimaxMSE {M c : ℝ} (hm : ∀ x, |F x| ≤ M)
    (h : ∀ f : Y → ℝ, ∀ b : ℝ, (∀ x, (p x).expect (fun y => (f y - F x) ^ 2) ≤ b) → c ≤ b) :
    c ≤ minimaxMSE p F := by
  refine le_csInf ⟨M ^ 2, fun _ => 0, ?_⟩ ?_
  · intro x
    refine le_trans ((p x).expect_mono (g := fun _ => M ^ 2) fun _ => ?_) ((p x).expect_const _).le
    simpa only [zero_sub, neg_sq, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hm x) 2
  rintro b ⟨f, hf⟩
  exact h f b hf

variable [TopologicalSpace Θ] [CompactSpace Θ]

/-- Report the midpoint of the possible scalar answers in a closed
ball around the observed feature. The error radius is half the
diameter, and the report is bounded even at impossible observations. -/
theorem midpoint_decoder {V : Type*} [PseudoMetricSpace V] {v : Θ → V}
    (hv : Continuous v) (hf : Continuous F) {r d M : ℝ} (hr : 0 < r)
    (hM : 0 ≤ M) (hm : ∀ x, |F x| ≤ M)
    (hd : ∀ x y, dist (v x) (v y) < 2 * r → dist (F x) (F y) < 2 * d) :
    ∃ f : V → ℝ, (∀ q, |f q| ≤ M) ∧
      ∀ q x, dist q (v x) < r / 2 → dist (f q) (F x) < d := by
  have he (q : V) : ∃ a : ℝ, |a| ≤ M ∧ ∀ x, dist q (v x) < r / 2 → dist a (F x) < d := by
    let B := {x | dist q (v x) ≤ r / 2}
    have hc : IsCompact B := (isClosed_le (continuous_const.dist hv) continuous_const).isCompact
    by_cases hb : B.Nonempty
    · obtain ⟨y, hy, hl⟩ := hc.exists_isMinOn hb hf.continuousOn
      obtain ⟨z, hz, hu⟩ := hc.exists_isMaxOn hb hf.continuousOn
      have hs : dist (v y) (v z) < 2 * r := by
        refine (dist_triangle _ q _).trans_lt ?_
        rw [dist_comm (v y)]
        exact (add_le_add (show dist q (v y) ≤ _ from hy)
          (show dist q (v z) ≤ _ from hz)).trans_lt (by linarith)
      have h := hd y z hs
      rw [Real.dist_eq, abs_lt] at h
      refine ⟨(F y + F z) / 2, abs_le.mpr ?_, fun x hx => ?_⟩
      · constructor <;> linarith [abs_le.mp (hm y), abs_le.mp (hm z)]
      rw [Real.dist_eq, abs_lt]
      have hx' : x ∈ B := hx.le
      have h₁ : F y ≤ F x := hl hx'
      have h₂ : F x ≤ F z := hu hx'
      constructor <;> linarith
    exact ⟨0, by simpa, fun x hx => (hb ⟨x, hx.le⟩).elim⟩
  choose f hb he using he
  exact ⟨f, hb, he⟩

private theorem mse_tail {f : Y → ℝ} {M d : ℝ} (hd : 0 < d) (hf : ∀ y, |f y| ≤ M)
    {a : ℝ} (ha : |a| ≤ M) (q : ProbDist Y ℝ) {B : Y → Prop}
    (hb : ∀ y, ¬ B y → dist (f y) a < d) :
    q.expect (fun y => (f y - a) ^ 2) ≤ d ^ 2 + q.chance B * (2 * M) ^ 2 := by
  rw [ProbDist.chance, ← ProbDist.expect_mul_const, ← q.expect_const (d ^ 2),
    ← ProbDist.expect_add]
  apply q.expect_mono
  intro y
  split
  · rw [one_mul]
    refine le_add_of_nonneg_of_le (sq_nonneg _) (sq_le_sq.mpr ?_)
    exact (abs_sub _ _).trans ((add_le_add (hf y) ha).trans
      (by rw [two_mul]; exact le_abs_self _))
  rename_i hn
  rw [zero_mul, add_zero]
  exact sq_le_sq.mpr (by rw [abs_of_pos hd, ← Real.dist_eq]; exact (hb y hn).le)

variable {A : ℕ → Type*} [∀ i, Fintype (A i)] {P : Sequence Θ A}
    {I : Type*} {g : I → Θ → ℝ} {R : ℝ}

/-- Tests with residual ambiguity at most 2R suffice to approach
worst-case squared risk R². Arbitrarily many tests are allowed.
Only finitely many need to be estimated at any fixed accuracy. -/
theorem mse_of_tests (hg : ∀ j, Continuous (g j)) (he : ∀ j, Estimable P (g j))
    (hf : Continuous F) (h : ∀ x y, (∀ j, g j x = g j y) → dist (F x) (F y) ≤ 2 * R)
    (hR : 0 ≤ R) {b : ℝ} (hb : R ^ 2 < b) :
    ∀ᶠ i in atTop, ∃ f : A i → ℝ, ∀ x, (P i x).expect (fun y => (f y - F x) ^ 2) ≤ b := by
  have hb' : 0 < b := (sq_nonneg R).trans_lt hb
  obtain ⟨d, hd, hd'⟩ := exists_between (Real.lt_sqrt_of_sq_lt hb)
  have hpd := hR.trans_lt hd
  have hdb : d ^ 2 < b := by
    simpa only [Real.sq_sqrt hb'.le] using pow_lt_pow_left₀ hd' hpd.le (by decide : 2 ≠ 0)
  obtain ⟨s, r, hr, hu⟩ := finite_tests_at hg hf
    (fun x y hx => (h x y hx).trans_lt (by linarith : 2 * R < 2 * d))
  let v := fun x (j : s) => g j.val x
  have hv : Continuous v := continuous_pi fun j => hg j.val
  obtain ⟨f, hf'⟩ : Estimable P v := Estimable.vector (fun j : s => he j.val)
  obtain ⟨L, hL⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  let M := |L| + 1
  have hp : 0 < M := by unfold M; positivity
  have hm (x) : |F x| ≤ M := by
    rw [← Real.norm_eq_abs]
    exact (hL x (mem_univ _)).trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
  obtain ⟨a, ha, ha'⟩ := midpoint_decoder hv hf hr hp.le hm hu
  let δ := (b - d ^ 2) / (2 * M) ^ 2
  have hδ : 0 < δ := div_pos (sub_pos.mpr hdb) (by positivity)
  filter_upwards [hf' _ (half_pos hr) δ hδ] with i hi
  refine ⟨fun y => a (f i y), fun x => ?_⟩
  refine le_trans (mse_tail hpd (fun _ => ha _) (hm x) _
    (B := fun y => r / 2 ≤ dist (f i y) (v x)) (fun y hy => ha' _ _ (lt_of_not_ge hy))) ?_
  refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (hi x) (sq_nonneg _))) ?_
  rw [show δ * (2 * M) ^ 2 = b - d ^ 2 from div_mul_cancel₀ _ (by positivity)]
  exact (add_sub_cancel _ _).le

theorem minimaxMSE_of_tests [Nonempty Θ]
    (hg : ∀ j, Continuous (g j)) (he : ∀ j, Estimable P (g j))
    (hf : Continuous F) (h : ∀ x y, (∀ j, g j x = g j y) → dist (F x) (F y) ≤ 2 * R)
    (hR : 0 ≤ R) {b : ℝ} (hb : R ^ 2 < b) :
    ∀ᶠ i in atTop, minimaxMSE (P i) F ≤ b := by
  filter_upwards [mse_of_tests hg he hf h hR hb] with i hi
  obtain ⟨f, h⟩ := hi
  exact minimaxMSE_le f h

end Rati.Learning.Experiments

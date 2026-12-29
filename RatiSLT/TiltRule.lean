/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.UniversalRule
import RatiSLT.EndpointScale

/-! # A rule using only a tilt and a cutoff

Use the costly action if the tilt is at least the cutoff.
Taking cutoffs slowly to zero protects the endpoint and
gives an exponential bound on uptake at every other state.
-/

noncomputable section
namespace Rati.SLT.LawFamily
open Rati.Learning Rati.Math MeasureTheory Set Filter SingularLearningTheory
open scoped ENNReal Topology

variable {W : Type*} [MeasurableSpace W]
    {Y : ℕ → Type*} [∀ n, Fintype (Y n)] {P : ∀ n, LawFamily W (Y n)}
    {x : W} {K : W → ℝ} {T : ℕ → ℝ}
    {A : Type*} [Fintype A] {Q : LawFamily W A} {a u B r : ℝ} {f : A → ℝ}
open Real

def tiltRule (f : A → ℝ) (a : ℝ) (y : A) : ProbDist Bool ℝ :=
  ProbDist.dirac (decide (a ≤ f y))

omit [Fintype A] in
theorem tiltRule_apply (f : A → ℝ) (a : ℝ) (y : A) :
    tiltRule f a y true = if a ≤ f y then 1 else 0 := by
  simp [tiltRule, ProbDist.dirac_apply]

theorem Tilt.reliable (h : Tilt Q x K u B f) (ha : 0 ≤ a) :
    1 - a * B ≤ Q.uptake (tiltRule f a) x := by
  refine (sub_le_sub_left (mul_le_mul_of_nonneg_left h.inverse ha) _).trans ?_
  rw [← ProbDist.expect_const_mul, ← (Q.law x).expect_const 1, ← ProbDist.expect_sub]
  apply ProbDist.expect_mono
  intro y
  have hh := h.pos y
  rw [tiltRule_apply]
  split
  · exact sub_le_self _ (by positivity)
  rename_i ht
  rw [sub_nonpos, ← div_eq_mul_inv, one_le_div hh]
  exact (lt_of_not_ge ht).le

theorem Tilt.rare (h : Tilt Q x K u B f) (ha : 0 < a) (w : W) :
    Q.uptake (tiltRule f a) w ≤ exp (-(u * K w)) / a := by
  rw [le_div_iff₀ ha, uptake, ← ProbDist.expect_mul_const]
  refine ((Q.law w).expect_mono ?_).trans (h.suppress w)
  intro y
  rw [tiltRule_apply]
  split
  · rwa [one_mul]
  rw [zero_mul]
  exact (h.pos y).le

theorem EndpointScale.rules (he : EndpointScale P x K T) (hr : 0 < r)
    {a : ℕ → ℝ} (ha : ∀ᶠ n in atTop, 0 < a n) (ht : Tendsto a atTop (𝓝 0)) :
    ∃ d : ∀ n, Y n → ProbDist Bool ℝ,
      Tendsto (fun n => (P n).uptake (d n) x) atTop (𝓝 1) ∧
      ∀ᶠ n in atTop, ∀ w, (P n).uptake (d n) w ≤ exp (-(r * T n * K w)) / a n := by
  obtain ⟨B, hB, hh⟩ := he.tilts r hr
  classical
  let g (n) : Y n → ℝ :=
    if h : ∃ f, Tilt (P n) x K (r * T n) B f then h.choose else fun _ => 0
  have hg : ∀ᶠ n in atTop, Tilt (P n) x K (r * T n) B (g n) := by
    filter_upwards [hh] with n hn
    simpa only [g, dite_eq_left hn] using hn.choose_spec
  refine ⟨fun n => tiltRule (g n) (a n), ?_,
    (hg.and ha).mono fun n hn => hn.1.rare hn.2⟩
  have hu := (ht.mul_const B).const_sub 1
  rw [zero_mul, sub_zero] at hu
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hu tendsto_const_nhds
    ((hg.and ha).mono fun n hn => hn.1.reliable hn.2.le)
    (.of_forall fun n => ((P n).uptake_mem _ _).2)

theorem power_damping {L t k b : ℝ} (hr : 0 < r) (hL : 0 ≤ L)
    (ht : 0 < t) (hk : 0 ≤ k) (hb : b ≤ L * k ^ r) :
    b * exp (-(2 * r * t * k)) ≤ L * exp (-(r * t * k)) / t ^ r := by
  have hh := rpow_le_rpow (mul_nonneg ht.le hk)
    ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp (t * k))) hr.le
  rw [← exp_mul] at hh
  rw [le_div_iff₀ (rpow_pos_of_pos ht _)]
  calc
    _ ≤ L * k ^ r * exp (-(2 * r * t * k)) * t ^ r :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb (exp_pos _).le) (by positivity)
    _ = L * (t * k) ^ r * exp (-(2 * r * t * k)) := by rw [mul_rpow ht.le hk]; ring
    _ ≤ L * exp (t * k * r) * exp (-(2 * r * t * k)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh hL) (exp_pos _).le
    _ = _ := by rw [mul_assoc, ← exp_add, show t * k * r + -(2 * r * t * k) =
      -(r * t * k) by ring]

end Rati.SLT.LawFamily

/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityQuietEnvelope

/-!
# The four extreme patterns in a marked row

At flip probability p, the row can speak on at most p mass of
disagreements and 1-p of agreements. With its total bounded below
by the marking threshold, the feasible polygon has four vertices.
A concave payment and a linear credit attain their minimum there.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak.FlagBound
open Real Set Rati.Learning

variable {p θ r x a b R d u v : ℝ}

/-- The two prices a and b apply to announcements on disagreeing
and agreeing bit pairs. x is a nonnegative scale. -/
def Corners (p θ r x a b R : ℝ) : Prop :=
  R ≤ p * a + (1 - p) * b ∧
  R ≤ x * payment r (1 - p) + (1 - p) * b ∧
  R ≤ x * payment r θ + θ * b ∧
  R ≤ x * payment r θ + p * a + (θ - p) * b

private theorem segment_cost {l c : ℝ} (hr : 0 ≤ r) (hx : 0 ≤ x)
    (lo : 0 ≤ u) (hi : v ≤ 1) (hd : d ∈ Icc u v)
    (left : R ≤ x * payment r u + l * u + c) (right : R ≤ x * payment r v + l * v + c) :
    R ≤ x * payment r d + l * d + c := by
  have hf : ConcaveOn ℝ (Icc (0 : ℝ) 1) (fun z => l * z + c) := by
    refine ⟨convex_Icc _ _,?_⟩
    intro a _ b _ α β _ _ e
    simp only [smul_eq_mul]
    apply le_of_eq
    linear_combination c * e
  have h := ((payment_concave hr).smul hx).add hf
  simp only [Pi.add_def,smul_eq_mul] at h
  rw [add_assoc] at left right ⊢
  exact between (f := fun i => x * payment r i + (l * i + c)) h lo hi hd left right

theorem Corners.bound (h : Corners p θ r x a b R)
    (hr : 0 ≤ r) (hx : 0 ≤ x) (hp : 0 ≤ p) (ht : θ ∈ Icc p (1 - p))
    (hu : u ∈ Icc (0 : ℝ) p) (hv : v ∈ Icc (0 : ℝ) (1 - p)) (large : θ ≤ u + v) :
    R ≤ x * payment r (u + v) + u * a + v * b := by
  obtain ⟨all,agree,lo,hi⟩ := h
  have top : payment r 1 = 0 := by simp [payment]
  have nn := hp.trans ht.1
  have cap : u + v ≤ 1 := by linarith only [hu.2,hv.2]
  rcases le_total a b with cheap|costly
  · have low : R ≤ x * payment r θ + b * θ + p * (a - b) := by linarith only [hi]
    have up : R ≤ x * payment r 1 + b * 1 + p * (a - b) := by rw [top]; linarith only [all]
    have g := segment_cost hr hx nn le_rfl ⟨large,cap⟩ low up
    linarith only [g,mul_nonneg (sub_nonneg.mpr hu.2) (sub_nonneg.mpr cheap)]
  rcases le_total (u + v) (1 - p) with small|big
  · have low : R ≤ x * payment r θ + b * θ + 0 := by linarith only [lo]
    have up : R ≤ x * payment r (1 - p) + b * (1 - p) + 0 := by linarith only [agree]
    have g := segment_cost hr hx nn (by linarith) ⟨large,small⟩ low up
    linarith only [g,mul_nonneg hu.1 (sub_nonneg.mpr costly)]
  have low : R ≤ x * payment r (1 - p) + a * (1 - p) + (1 - p) * (b - a) := by
    linarith only [agree]
  have up : R ≤ x * payment r 1 + a * 1 + (1 - p) * (b - a) := by rw [top]; linarith only [all]
  have g := segment_cost hr hx (nn.trans ht.2) le_rfl ⟨big,cap⟩ low up
  linarith only [g,mul_nonneg (sub_nonneg.mpr hv.2) (sub_nonneg.mpr costly)]

end Rati.Condensation.NoisyParity.Masks.Weak.FlagBound

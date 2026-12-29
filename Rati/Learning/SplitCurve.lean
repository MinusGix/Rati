/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.SquareCurve

/-! # Separating the sign of a score from the squared acceptance threshold

One and the same subsequence can realize any allowed deployment
curve and any fixed split by sign at all its thresholds. The split
holds for the full sample too, including mass escaping to infinity.
-/

noncomputable section
namespace Rati.Learning.Tube
open Filter Set Real
open scoped Topology

variable {Y S T D U V W Z : ℕ → ℝ} {p q : ℕ → Prop} {a b c x y ε : ℝ}
variable {R : ℕ → ℝ} {C K L t u d s : ℝ} {f : ℝ → ℝ}
open Occupation
variable {δ : ℝ} {n i j m : ℕ}
variable {F : ℝ → ℝ} {s : Finset ℝ}
variable {φ : ℕ → ℕ} {D : ℕ → ℝ → ℝ}
variable {A B : ℕ → ℝ → ℝ} {G : ℝ → ℝ}

def leftShare (F : ℝ → ℝ) (r : ℝ) := F 0 - F (-√r)

def rightShare (F : ℝ → ℝ) (r : ℝ) := F (√r) - F 0

def leftCount (Y : ℕ → ℝ) (n : ℕ) (r : ℝ) :=
  fraction Occupation.count (fun i => Y i < 0 ∧ Y i ^ 2 < r) n

def rightCount (Y : ℕ → ℝ) (n : ℕ) (r : ℝ) :=
  fraction Occupation.count (fun i => 0 ≤ Y i ∧ Y i ^ 2 < r) n

private theorem below_diff (Y : ℕ → ℝ) (n : ℕ) (ha : a ≤ b) :
    fraction Occupation.count (fun i => a ≤ Y i ∧ Y i < b) n =
      belowCount Y n b - belowCount Y n a :=
  le_antisymm (fraction_diff count_weights.nonneg (fun _ hi => hi.2)
    (fun _ hi => hi.1.not_gt) (fun _ hi => hi.trans_le ha) _)
    (fraction_sub_le count_weights.nonneg (fun _ hi hn => ⟨not_lt.mp hn, hi⟩) _)

theorem rightCount_eq (Y : ℕ → ℝ) (n : ℕ) (r : ℝ) :
    rightCount Y n r = belowCount Y n (√r) - belowCount Y n 0 := by
  rw [← below_diff Y n (sqrt_nonneg r), rightCount]
  congr 2
  ext i
  exact and_congr_right fun h => (lt_sqrt h).symm

theorem leftCount_eq (Y : ℕ → ℝ) (n : ℕ) (r : ℝ) :
    leftCount Y n r = belowCount (fun i => Y i ^ 2) n r - rightCount Y n r :=
  le_antisymm (fraction_diff count_weights.nonneg (fun _ hi => hi.2)
    (fun _ hi hh => hi.1.not_ge hh.1) (fun _ hi => hi.2) _)
    (fraction_sub_le count_weights.nonneg
      (fun _ hi hn => ⟨not_le.mp fun he => hn ⟨he, hi⟩, hi⟩) _)

theorem CurveLimit.rightCount (h : CurveLimit (belowCount Y) φ F) :
    CurveLimit (rightCount Y) φ (rightShare F) := by
  intro r
  simp only [rightCount_eq]
  exact (h _).sub (h _)

theorem CurveLimit.leftCount (h : CurveLimit (belowCount Y) φ F) (hp : StrictMono φ)
    (ht : RareLevels Y) : CurveLimit (leftCount Y) φ (leftShare F) := by
  intro r
  have he : leftShare F r = squareShare F r - rightShare F r := by
    unfold leftShare squareShare rightShare
    ring
  simp only [leftCount_eq, he]
  exact (h.square hp ht r).sub (h.rightCount r)

/-- Choose the fraction of negative scores independently of the
squared threshold curve, even inside every acceptance region. -/
theorem SquareCurve.split (h : SquareCurve G) (ha : a ∈ Icc (0 : ℝ) 1) :
    ∃ F, ShareCurve F ∧ F 0 = a ∧ squareShare F = G ∧
      leftShare F = (fun r => a * G r) ∧ rightShare F = (fun r => (1 - a) * G r) := by
  let g := fun x : ℝ => G ((max 0 x) ^ 2)
  have hg : Monotone g := fun _ _ he =>
    h.1.1 (pow_le_pow_left₀ (le_max_left 0 _) (max_le_max_left 0 he) _)
  have hm (x) : g x ∈ Icc (0 : ℝ) 1 := h.1.2 _
  have hl := ha.1
  have hu := sub_nonneg.mpr ha.2
  let F := fun x : ℝ => a + (1 - a) * g x - a * g (-x)
  have he : ShareCurve F := by
    refine ⟨fun x y hxy => sub_le_sub
      (add_le_add_right (mul_le_mul_of_nonneg_left (hg hxy) hu) _)
      (mul_le_mul_of_nonneg_left (hg (neg_le_neg hxy)) hl), fun x => ?_⟩
    unfold F
    exact ⟨by linarith only [mul_nonneg hu (hm x).1, mul_le_of_le_one_right hl (hm (-x)).2],
      by linarith only [mul_nonneg hl (hm (-x)).1, mul_le_of_le_one_right hu (hm x).2]⟩
  have hz : F 0 = a := by simp [F, g, h.2]
  have hp (r : ℝ) : F (√r) = a + (1 - a) * G r := by
    have hr : g (√r) = G r := h.root r
    have hn : g (-√r) = 0 := by simp [g, h.2]
    simp only [F, hr, hn, mul_zero, sub_zero]
  have hn (r : ℝ) : F (-√r) = a - a * G r := by
    have hr : g (√r) = G r := h.root r
    have hn : g (-√r) = 0 := by simp [g, h.2]
    simp only [F, neg_neg, hr, hn, mul_zero, add_zero]
  refine ⟨F, he, hz, funext fun r => ?_, funext fun r => ?_, funext fun r => ?_⟩
  · rw [squareShare, hp, hn]
    ring
  · rw [leftShare, hz, hn, sub_sub_cancel]
  rw [rightShare, hp, hz, add_sub_cancel_left]

/-- Changing a vanishing fraction of decisions, including within any
other class of interest, does not change their limiting share. -/
theorem share_transfer {E : ℕ → Prop} (hp : StrictMono φ)
    (he : Tendsto (fraction Occupation.count E) atTop (𝓝 0)) (hc : ∀ i, ¬E i → (p i ↔ q i))
    (hf : Tendsto (fun k => fraction Occupation.count p (φ k)) atTop (𝓝 x)) :
    Tendsto (fun k => fraction Occupation.count q (φ k)) atTop (𝓝 x) := by
  have hh : Tendsto (fun k => fraction Occupation.count q (φ k) -
      fraction Occupation.count p (φ k)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine squeeze_zero (fun _ => abs_nonneg _) (fun k => ?_) (he.comp hp.tendsto_atTop)
    rw [Function.comp_apply, abs_sub_le_iff]
    exact ⟨fraction_sub_le count_weights.nonneg
        (fun i hq hn => by_contra fun he => hn ((hc i he).mpr hq)) _,
      fraction_sub_le count_weights.nonneg
        (fun i hp hn => by_contra fun he => hn ((hc i he).mp hp)) _⟩
  simpa only [sub_add_cancel, zero_add] using hh.add hf

theorem share_union {E E' : ℕ → Prop}
    (he : Tendsto (fraction Occupation.count E) atTop (𝓝 0))
    (he' : Tendsto (fraction Occupation.count E') atTop (𝓝 0)) :
    Tendsto (fraction Occupation.count (fun i => E i ∨ E' i)) atTop (𝓝 0) := by
  have hh := he.add he'
  rw [zero_add] at hh
  refine squeeze_zero (fun _ => (fraction_mem count_weights.nonneg _ _).1) (fun n => ?_) hh
  exact sub_le_iff_le_add'.mp (fraction_sub_le count_weights.nonneg
    (fun _ h hn => h.resolve_left hn) _)

end Rati.Learning.Tube

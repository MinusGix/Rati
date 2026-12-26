/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityFlagPacking
import Rati.Condensation.ParityFlagDual

/-!
# Prices for the nonsilent part of a marked row

The silent probability w can cancel at most p of the expensive
disagreements. Its two breakpoints are p and 1-c, where the cap on
any nonsilent label stops binding. Check the endpoints of each
concave piece.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak.FlagBound
open Real Set Rati.Learning

variable {p θ c u w v r a b R y δ τ : ℝ}

/-- Minimum credit still earned when a mass w is silent, for a ≥ b. -/
def remaining (p a b w : ℝ) := (1 - w) * b + max (p - w) 0 * (a - b)

/-- Three lower bounds on the cost, according to the largest atom. -/
def dominant (r w : ℝ) := (1 + r) * negMulLog w
def packed (r c w : ℝ) := negMulLog w + r * (negMulLog w + negMulLog c + negMulLog (1 - c - w))
def binary (r w : ℝ) := negMulLog w + r * binEntropy w

/-- A lower bound at the endpoints of a piece and at the credit kink. -/
structure Tests (p a b R u v : ℝ) (f : ℝ → ℝ) : Prop where
  left : R ≤ f u + remaining p a b u
  right : R ≤ f v + remaining p a b v
  kink : p ∈ Icc u v → R ≤ f p + remaining p a b p

theorem Tests.bound {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Icc u v) f)
    (h : Tests p a b R u v f) (hw : w ∈ Icc u v) : R ≤ f w + remaining p a b w := by
  have seg (l d : ℝ) {x z : ℝ} (hx : u ≤ x) (hz : z ≤ v) (xw : x ≤ w) (wz : w ≤ z)
      (cost : ∀ q ∈ Icc x z, remaining p a b q = l*q + d)
      (lo : R ≤ f x + remaining p a b x) (hi : R ≤ f z + remaining p a b z) :
      R ≤ f w + remaining p a b w := by
    have lin : ConcaveOn ℝ (Icc u v) (fun q => l*q + d) := by
      refine ⟨convex_Icc _ _,?_⟩
      intro j _ k _ s t _ _ e
      simp only [smul_eq_mul]
      apply le_of_eq
      linear_combination d * e
    have xz := xw.trans wz
    rw [cost _ ⟨le_rfl,xz⟩] at lo
    rw [cost _ ⟨xz,le_rfl⟩] at hi
    rw [cost _ ⟨xw,wz⟩]
    have e := ((hf.add lin).convex_ge R).segment_subset (x := x) (y := z)
      ⟨⟨hx,xz.trans hz⟩,lo⟩ ⟨⟨hx.trans xz,hz⟩,hi⟩
    rw [segment_eq_Icc xz] at e
    exact (e ⟨xw,wz⟩).2
  have early {z : ℝ} (wz : w ≤ z) (zp : z ≤ p) (zv : z ≤ v)
      (hi : R ≤ f z + remaining p a b z) : R ≤ f w + remaining p a b w := by
    refine seg (-a) (b+p*(a-b)) le_rfl zv hw.1 wz ?_ h.left hi
    intro q hq
    rw [remaining,max_eq_left (sub_nonneg.mpr (hq.2.trans zp))]
    ring
  have late {x : ℝ} (xw : x ≤ w) (px : p ≤ x) (ux : u ≤ x)
      (lo : R ≤ f x + remaining p a b x) : R ≤ f w + remaining p a b w := by
    refine seg (-b) b ux le_rfl xw hw.2 ?_ lo h.right
    intro q hq
    rw [remaining,max_eq_right (sub_nonpos.mpr (px.trans hq.1))]
    ring
  rcases le_total w p with a|a
  · rcases le_total v p with b|b
    · exact early hw.2 b le_rfl h.right
    exact early a le_rfl b (h.kink ⟨hw.1.trans a,b⟩)
  rcases le_total p u with b|b
  · exact late hw.1 b le_rfl h.left
  exact late a le_rfl b (h.kink ⟨b,a.trans hw.2⟩)

theorem dominant_concave (hr : 0 ≤ r) :
    ConcaveOn ℝ (Icc (0 : ℝ) (1 - c)) (dominant r) :=
  (concaveOn_negMulLog.subset Icc_subset_Ici_self (convex_Icc _ _)).smul (by linarith : 0 ≤ 1+r)

theorem packed_concave (hr : 0 ≤ r) :
    ConcaveOn ℝ (Icc (0 : ℝ) (1 - c)) (packed r c) := by
  have a := concaveOn_negMulLog.subset Icc_subset_Ici_self (convex_Icc 0 (1-c))
  have b : ConcaveOn ℝ (Icc (0 : ℝ) (1 - c)) (fun w => negMulLog (1-c-w)) := by
    refine ⟨convex_Icc _ _,?_⟩
    intro x hx y hy l d hl hd e
    have q := concaveOn_negMulLog.2 (mem_Ici.mpr (sub_nonneg.mpr hx.2))
      (mem_Ici.mpr (sub_nonneg.mpr hy.2)) hl hd e
    simp only [smul_eq_mul] at q ⊢
    rw [show 1-c-(l*x+d*y) = l*(1-c-x)+d*(1-c-y) by linear_combination (c-1)*e]
    exact q
  exact a.add (((a.add (concaveOn_const (negMulLog c) (convex_Icc _ _))).add b).smul hr)

theorem binary_concave (hr : 0 ≤ r) (hc : c ≤ 1) (ht : 0 ≤ θ) :
    ConcaveOn ℝ (Icc (1 - c) (1 - θ)) (binary r) := by
  have h : Icc (1 - c) (1 - θ) ⊆ Icc (0 : ℝ) 1 :=
    Icc_subset_Icc (sub_nonneg.mpr hc) (sub_le_self _ ht)
  exact (concaveOn_negMulLog.subset (h.trans Icc_subset_Ici_self) (convex_Icc _ _)).add
    ((strictConcave_binEntropy.concaveOn.subset h (convex_Icc _ _)).smul hr)

/-- The rebate τ is paid per charged cell, and 2δ pays the variance
of the charge fraction. The density on an agreement is 2(1-p). -/
structure Rebate (p θ c y τ δ : ℝ) (A : Side) : Prop where
  order : A.on ≤ A.off
  cap : 2 * (1 - p) * y ≤ 1
  chord : y * τ ≤ A.rate * binEntropy (2 * (1 - p) * y)
  curvature : 2 * δ ≤ A.rate * (2 * (1 - p))
  top : 2 * δ ≤ τ
  owner : Tests p A.off A.on A.lower 0 (1 - c) (dominant A.rate)
  small : Tests p A.off A.on (A.lower + y * τ) 0 (1 - c) (packed A.rate c)
  large : Tests p A.off A.on (A.lower + y * τ) (1 - c) (1 - θ) (binary A.rate)

variable {A : Side}

theorem Rebate.charged (h : Rebate p θ c y τ δ A) (hr : 0 ≤ A.rate)
    (hp : p < 1) (hy : 0 < y) (hu : u ∈ Icc (0 : ℝ) 1) :
    y * (τ * u + 2 * δ * (u * (1 - u))) ≤ A.rate * binEntropy (2 * (1 - p) * y * u) := by
  let z := 2 * (1-p) * y
  have hz : 0 < z := mul_pos (mul_pos two_pos (sub_pos.mpr hp)) hy
  have le := entropy_remainder hz h.cap (mul_nonneg hz.le hu.1)
    (mul_le_of_le_one_right hz.le hu.2)
  have step : u * binEntropy z + z * (u * (1-u)) ≤ binEntropy (z*u) := by
    apply le_of_mul_le_mul_left _ hz
    linarith only [le]
  unfold z at step
  linarith only [mul_le_mul_of_nonneg_left step hr,mul_le_mul_of_nonneg_right h.chord hu.1,
    mul_le_mul_of_nonneg_right h.curvature (mul_nonneg hy.le
      (mul_nonneg hu.1 (sub_nonneg.mpr hu.2)))]

/-- A row with charge fraction u. The only requirement on the charge
is that it cannot touch a nonsilent atom larger than c. -/
theorem Rebate.row {J S : Type} [Fintype J] [Finite S] (μ : Law J) (f : J → S) (z : S)
    (h : Rebate p θ c y τ δ A) (hr : 0 ≤ A.rate) (hp : p < 1) (hy : 0 < y)
    (hd : 0 ≤ δ) (ht : 0 ≤ θ) (hc : c ∈ Icc (1 / 2 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1)
    (hw : μ.mass f z ≤ 1 - θ) (bin : binEntropy (μ.mass f z) ≤ μ.H f)
    (avoid : ∀ j, j ≠ z → c < μ.mass f j →
      μ.mass f z + μ.mass f j + 2 * (1 - p) * y * u ≤ 1) :
    A.lower + y * (τ * u + 2 * δ * (u * (1 - u))) ≤
      negMulLog (μ.mass f z) + A.rate * μ.H f + remaining p A.off A.on (μ.mass f z) := by
  have zw := μ.mass_nonneg f z
  have high : y * (τ * u + 2 * δ * (u * (1 - u))) ≤ y * τ := by
    apply mul_le_mul_of_nonneg_left _ hy.le
    linarith only [mul_le_mul_of_nonneg_right h.top (sub_nonneg.mpr hu.2),
      mul_nonneg hd (sq_nonneg (1-u))]
  rcases le_total (μ.mass f z) (1-c) with lo|hi
  · by_cases cap : ∀ j, j ≠ z → μ.mass f j ≤ c
    · have a := h.small.bound (packed_concave hr) ⟨zw,lo⟩
      unfold packed at a
      linarith only [a,high,mul_le_mul_of_nonneg_left (split_cap μ f z hc.1 lo cap) hr]
    push Not at cap
    obtain ⟨j,ne,heavy⟩ := cap
    have pos := mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (sub_nonneg.mpr hp.le)) hy.le) hu.1
    have e := split_owner μ f z j (hc.1.trans heavy.le) pos (avoid _ ne heavy)
    have a := h.owner.bound (dominant_concave hr) ⟨zw,lo⟩
    unfold dominant at a
    linarith only [a,h.charged hr hp hy hu,mul_le_mul_of_nonneg_left e hr]
  have a := h.large.bound (binary_concave hr hc.2 ht) ⟨hi,hw⟩
  unfold binary at a
  linarith only [a,high,mul_le_mul_of_nonneg_left bin hr]

end Rati.Condensation.NoisyParity.Masks.Weak.FlagBound

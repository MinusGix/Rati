/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.PanelModulus
import Rati.Learning.ProductError

/-! # An additive estimator within a factor four of minimax risk

One score per observed outcome suffices, with the same table for
all the replicas of a given experiment. The guarantee is uniform
over a compact family with affine likelihoods and affine target.
The factor is independent of the number and size of the alphabets.
-/

noncomputable section
namespace Rati.Learning.Experiments.Panels
open Rati.Math Triangular Set Real

variable {I W : Type*} [Fintype I] {Y : I → Type*} [∀ i, Fintype (Y i)]
    {p : ∀ i, W → ProbDist (Y i) ℝ} {N : I → ℕ} {x y : W} {g : W → ℝ}

def total (N : I → ℕ) (s : (Σ i, Y i) → ℝ) (w : Data N Y) :=
  ∑ i, ∑ j : Fin (N i), s ⟨i, w i j⟩

def estimate (N : I → ℕ) (s : (Σ i, Y i) → ℝ) (c e : ℝ) (w : Data N Y) :=
  c + e / 2 * total N s w

variable [DecidableEq I]

theorem total_mean (N : I → ℕ) (p : ∀ i, W → ProbDist (Y i) ℝ) (x : W)
    (s : (Σ i, Y i) → ℝ) :
    (joint N p x).expect (total N s) = linear s (counts N p x) := by
  unfold joint total linear
  rw [ProbDist.expect_pi_sum (fun i => (p i x).iid (N i))
    (fun i w => ∑ j, s ⟨i, w j⟩), Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ProbDist.iid, ProbDist.expect_pi_sum _ (fun _ a => s ⟨i, a⟩), Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp only [counts, ProbDist.expect, Finset.mul_sum, mul_assoc]

theorem total_variance (N : I → ℕ) (p : ∀ i, W → ProbDist (Y i) ℝ) (x : W)
    (s : (Σ i, Y i) → ℝ) :
    let q := joint N p x
    q.expect (fun w => (total N s w - q.expect (total N s)) ^ 2) ≤
      quadratic s (counts N p x) := by
  dsimp only
  unfold joint total quadratic
  rw [ProbDist.variance_pi_sum (fun i => (p i x).iid (N i))
    (fun i w => ∑ j, s ⟨i, w j⟩), Fintype.sum_sigma]
  refine Finset.sum_le_sum fun i _ => ?_
  simpa only [counts, ProbDist.expect, Finset.mul_sum, mul_assoc] using
    (p i x).variance_iid_sum (fun a => s ⟨i, a⟩) (N i)

theorem estimate_error {s : (Σ i, Y i) → ℝ} {c e a : ℝ} (he : 0 ≤ e)
    (h : |a - (c + e / 2 * linear s (counts N p x))| +
      e / 4 * quadratic s (counts N p x) ≤ e / 2) :
    (joint N p x).expect (fun w => (estimate N s c e w - a) ^ 2) ≤ e ^ 2 / 2 := by
  let q := joint N p x
  let f := estimate N s c e
  have hμ : q.expect f = c + e / 2 * linear s (counts N p x) := by
    unfold q f estimate
    rw [ProbDist.expect_add, ProbDist.expect_const, ProbDist.expect_const_mul, total_mean]
  rw [← hμ, abs_sub_comm] at h
  have hv : q.expect (fun w => (f w - q.expect f) ^ 2) ≤
      (e / 2) ^ 2 * quadratic s (counts N p x) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (total_variance N p x s) (sq_nonneg _))
    rw [← ProbDist.expect_const_mul]
    refine le_of_eq (congrArg (fun u => q.expect u) (funext fun w => ?_))
    change (f w - q.expect f) ^ 2 = (e / 2) ^ 2 * (total N s w - q.expect (total N s)) ^ 2
    rw [hμ, ← total_mean]
    unfold f estimate q
    ring
  have hb : |q.expect f - a| ≤ e := by
    have hz : 0 ≤ quadratic s (counts N p x) :=
      Finset.sum_nonneg fun j _ => mul_nonneg (counts_nonneg _ _ _ j) (sq_nonneg _)
    linarith only [h, mul_nonneg he hz, he]
  have hh := mul_le_mul_of_nonneg_right hb (abs_nonneg (q.expect f - a))
  rw [← sq, sq_abs] at hh
  rw [ProbDist.centered_second, sub_self, zero_pow (by decide)] at hv
  change q.expect (fun w => (f w - a) ^ 2) ≤ _
  rw [ProbDist.centered_second]
  linarith only [hh, hv, mul_le_mul_of_nonneg_left h he]

variable [TopologicalSpace W] {M : Mixtures W}

omit [DecidableEq I] [Fintype I] in
theorem AffineLaws.convex_counts (ha : AffineLaws M p) (N : I → ℕ) (hg : M.Affine g) :
    Convex ℝ (range fun x => (counts N p x, g x)) := by
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ a b h₁ h₂ h₃
  have hb : b ∈ Icc (0 : ℝ) 1 := ⟨h₂, by linarith⟩
  have e : 1 - b = a := by linarith
  refine ⟨M.mix x y b, Prod.ext (funext fun j => ?_) ?_⟩
  · simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul, counts]
    have he := ha j.1 j.2 x y b hb
    dsimp only at he
    rw [he, e]
    ring
  simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, hg x y b hb, e]

variable [CompactSpace W] [Nonempty W]

omit [DecidableEq I] in
theorem score_bound (N : I → ℕ) (hp : ContinuousLaws p) (ha : AffineLaws M p)
    (hg : Continuous g) (hm : M.Affine g) :
    ∃ s : (Σ i, Y i) → ℝ, ∃ c : ℝ, (∀ i, s i ∈ Icc (-1 : ℝ) 1) ∧
      ∀ x, |g x - (c + modulus N p g / 2 * linear s (counts N p x))| +
        modulus N p g / 4 * quadratic s (counts N p x) ≤ modulus N p g / 2 := by
  let T := range fun x => (counts N p x, g x)
  have hk : IsCompact T := isCompact_range ((hp.counts_continuous N).prodMk hg)
  have hn : ∀ z ∈ T, ∀ j, 0 ≤ z.1 j := by
    rintro _ ⟨x, rfl⟩
    exact counts_nonneg N p x
  have hh : ∀ z ∈ T, ∀ w ∈ T, distance z.1 w.1 ≤ 1 → z.2 - w.2 ≤ modulus N p g := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ h
    exact (modulus_greatest N hp hg).2 ⟨x, y, h, rfl⟩
  obtain ⟨s, c, hs, h⟩ := score_of_local hk (ha.convex_counts N hm) (range_nonempty _) hn hh
  exact ⟨s, c, hs, fun x => h (counts N p x, g x) ⟨x, rfl⟩⟩

theorem estimator (N : I → ℕ) (hp : ContinuousLaws p) (ha : AffineLaws M p)
    (hg : Continuous g) (hm : M.Affine g) :
    ∃ s : (Σ i, Y i) → ℝ, ∃ c : ℝ, (∀ i, s i ∈ Icc (-1 : ℝ) 1) ∧
      ∀ x, (joint N p x).expect (fun w =>
        (estimate N s c (modulus N p g) w - g x) ^ 2) ≤ modulus N p g ^ 2 / 2 := by
  obtain ⟨s, c, hs, h⟩ := score_bound N hp ha hg hm
  exact ⟨s, c, hs, fun x => estimate_error (p := p) (N := N) (x := x) (s := s)
    (c := c) (modulus_nonneg N hp hg) (h x)⟩

theorem mse_upper (N : I → ℕ) (hp : ContinuousLaws p) (ha : AffineLaws M p)
    (hg : Continuous g) (hm : M.Affine g) :
    minimaxMSE (joint N p) g ≤ modulus N p g ^ 2 / 2 := by
  obtain ⟨s, c, _, h⟩ := estimator N hp ha hg hm
  exact minimaxMSE_le _ h

theorem additive_near_optimal (N : I → ℕ) (hp : ContinuousLaws p) (ha : AffineLaws M p)
    (hg : Continuous g) (hm : M.Affine g) :
    ∃ s : (Σ i, Y i) → ℝ, ∃ c : ℝ, (∀ i, s i ∈ Icc (-1 : ℝ) 1) ∧
      ∀ x, (joint N p x).expect (fun w =>
        (estimate N s c (modulus N p g) w - g x) ^ 2) ≤ 4 * minimaxMSE (joint N p) g := by
  obtain ⟨s, c, hs, h⟩ := estimator N hp ha hg hm
  exact ⟨s, c, hs, fun x => (h x).trans (by linarith only [mse_lower N hp hg])⟩

theorem absolute_error (N : I → ℕ) (hp : ContinuousLaws p) (ha : AffineLaws M p)
    (hg : Continuous g) (hm : M.Affine g) :
    ∃ z : Data N Y → ℝ,
      ∀ x, (joint N p x).expect (fun w => |z w - g x|) ≤ modulus N p g := by
  obtain ⟨s, c, _, h⟩ := estimator N hp ha hg hm
  refine ⟨estimate N s c (modulus N p g), fun x => ?_⟩
  exact ((joint N p x).expect_abs_le_sqrt _).trans
    (sqrt_le_iff.mpr ⟨modulus_nonneg _ hp hg, (h x).trans (half_le_self (sq_nonneg _))⟩)

end Rati.Learning.Experiments.Panels

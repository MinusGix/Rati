/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.TriangularComparison

/-!
# Simulation budgets under symmetric mixtures

Move the two populations towards their midpoint. Their additive
triangular discriminations shrink by the same factor. This lets us
choose the scale on which to compare entire samples.
-/

noncomputable section
namespace Rati.Learning.Channel.MixtureBudget
open Set Real Rati.Math.Triangular

variable {Θ A B : Type*} [Fintype A] [Fintype B] {S D ε δ : ℝ}
    {K : Channel Θ A ℝ} {L : Channel Θ B ℝ} {m n : ℕ}

/-- Compare the budgets S and D using only one intermediate scale.
A sufficiently large target budget D incurs the relative penalty
(1 - δ)² at error δ²/4. -/
theorem budget (hd : δ ∈ Ioo (0 : ℝ) 1) (he : 4 * ε ≤ δ ^ 2)
    (hb : 2 * δ ≤ (1 - δ) * D)
    (h : ∀ s ∈ Ioc (0 : ℝ) 1, s * D / (1 + s * D / 2) ≤ s * S + 8 * ε) :
    (1 - δ) ^ 2 * D ≤ S := by
  have hpos : 0 < 2 * δ := mul_pos (by norm_num) hd.1
  have hp := hpos.trans_le hb
  let s := 2 * δ / ((1 - δ) * D)
  have hs : 0 < s := div_pos hpos hp
  have hh := h s ⟨hs, (div_le_one hp).mpr hb⟩
  have hz : s * ((1 - δ) * D) = 2 * δ := div_mul_cancel₀ _ hp.ne'
  have hx : 2 * δ = s * D / (1 + s * D / 2) := by
    have hD : 0 < D := pos_of_mul_pos_right hp (sub_nonneg.mpr hd.2.le)
    rw [eq_div_iff (by positivity)]
    linarith only [hz]
  apply le_of_mul_le_mul_left _ hs
  rw [← hx] at hh
  linarith only [hh, he, congrArg (fun u : ℝ => (1 - δ) * u) hz]

/-- The two instruments see the same mixture. This requires no
topology or additional structure on the parameter space. -/
def JointlyAffine (K : Channel Θ A ℝ) (L : Channel Θ B ℝ) :=
  ∀ x y, ∀ t ∈ Icc (0 : ℝ) 1, ∃ z,
    (∀ i, K z i = (1 - t) * K x i + t * K y i) ∧
    (∀ j, L z j = (1 - t) * L x j + t * L y j)

theorem symmetric {x y u v : ProbDist A ℝ} {t : ℝ}
    (hu : ∀ i, u i = (1 - t) * x i + t * y i)
    (hv : ∀ i, v i = (1 - t) * y i + t * x i) :
    u.triangular v = (1 - 2*t) ^ 2 * x.triangular y := by
  simp only [ProbDist.triangular, hu, hv, term_midpoint, Finset.mul_sum]

theorem scale {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    ∃ t ∈ Icc (0 : ℝ) 1, (1 - 2*t) ^ 2 = s := by
  have hh := sqrt_nonneg s
  have hl := sqrt_le_one.mpr hs.2
  refine ⟨(1 - √s) / 2, ⟨by linarith, by linarith⟩, ?_⟩
  rw [show 1 - 2 * ((1 - √s) / 2) = √s by ring, sq_sqrt hs.1.le]

theorem JointlyAffine.comparison (ha : JointlyAffine K L)
    (h : (K.iid m).Simulates (L.iid n) ε)
    (hd : δ ∈ Ioo (0 : ℝ) 1) (he : 4 * ε ≤ δ ^ 2) (x y : Θ)
    (hb : 2 * δ ≤ (1 - δ) * (n * (L x).triangular (L y))) :
    (1 - δ) ^ 2 * (n * (L x).triangular (L y)) ≤ m * (K x).triangular (K y) := by
  refine budget hd he hb fun s hs => ?_
  obtain ⟨t, ht, hts⟩ := scale hs
  obtain ⟨u, hu, gu⟩ := ha x y t ht
  obtain ⟨v, hv, gv⟩ := ha y x t ht
  have hx := h.counts u v
  rwa [symmetric hu hv, symmetric gu gv, hts, mul_left_comm (m:ℝ) s,
    mul_left_comm (n:ℝ) s] at hx

open Filter Topology

theorem below {a : ℝ} (hd : 0 < D) (ha : a < D) :
    ∃ t ∈ Ioo (0 : ℝ) 1, a < (1 - t) ^ 2 * D := by
  let t := min (1/2) ((D-a)/(4*D))
  have hl : 0 < t := lt_min (by norm_num) (div_pos (sub_pos.mpr ha) (by positivity))
  have hu : t ≤ 1/2 := min_le_left _ _
  have ht : t * (4 * D) ≤ D-a := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨t, ⟨hl, by linarith⟩, ?_⟩
  linarith only [ht, ha, mul_nonneg (sq_nonneg t) hd.le]

/-- Every fixed pair of populations gives a lower bound on the
sample ratio, for any sequence with uniform simulation error
tending to zero. No limiting distribution is assumed. -/
theorem JointlyAffine.necessary (ha : JointlyAffine K L) {M N : ℕ → ℕ} {e : ℕ → ℝ}
    (h : ∀ᶠ i in atTop, (K.iid (M i)).Simulates (L.iid (N i)) (e i))
    (hn : Tendsto N atTop atTop) (he : Tendsto e atTop (𝓝 0))
    {x y : Θ} {c : ℝ} (hc : 0 ≤ c)
    (hp : c * (K x).triangular (K y) < (L x).triangular (L y)) :
    ∀ᶠ i in atTop, c * N i < M i := by
  have hu : 0 ≤ (K x).triangular (K y) := ProbDist.triangular_nonneg _ _
  have hv := (mul_nonneg hc hu).trans_lt hp
  obtain ⟨t, ht, hr⟩ := below hv hp
  have hb : 0 < (1 - t) * (L x).triangular (L y) := mul_pos (sub_pos.mpr ht.2) hv
  have hN : Tendsto (fun i => (N i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  filter_upwards [h, hn.eventually (eventually_gt_atTop 0),
    he.eventually_le_const (show 0 < t^2 / 4 from by have := ht.1; positivity),
    (hN.atTop_mul_const hb).eventually (eventually_ge_atTop (2*t))] with i hi hni hei hbi
  have hx : 2*t ≤ (1 - t) * (N i * (L x).triangular (L y)) := by
    change 2*t ≤ (N i:ℝ) * _ at hbi
    linarith only [hbi]
  have hy := ha.comparison hi ht (by linarith only [hei]) x y hx
  by_contra! bad
  linarith only [mul_le_mul_of_nonneg_right bad hu, hy,
    mul_lt_mul_of_pos_left hr (Nat.cast_pos.mpr hni : 0 < (N i : ℝ))]

theorem JointlyAffine.symm (h : JointlyAffine K L) : JointlyAffine L K := by
  intro x y t ht
  obtain ⟨z, a, b⟩ := h x y t ht
  exact ⟨z, b, a⟩

end Rati.Learning.Channel.MixtureBudget

/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.TubePath
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! # Countably many tests for recurrence at all continuous paths

Approximate each continuous map by a Lipschitz lower envelope on
the real line, then subtract its value at zero. Countably many maps
and tolerances suffice.
-/

noncomputable section
namespace Rati.Learning.Tube
open Real Filter Set
open scoped Topology

variable {x y z u v K B a b h d r : ℝ}

variable {f : ℝ → ℝ} {s t : ℝ}
open LogEpoch
variable {S T : ℕ → ℝ} {ε δ C : ℝ}

private abbrev J := ↥(Icc (0 : ℝ) 1)
private def origin : J := ⟨0, le_rfl, zero_le_one⟩

private theorem envelope (F : C(J, ℝ)) (hK : 0 ≤ K) :
    ∃ g : ℝ → ℝ, (∀ x, ∃ y : J, g x = F y + K * |x - y|) ∧
      (∀ x, ∀ y : J, g x ≤ F y + K * |x - y|) ∧
      ∀ x y, |g x - g y| ≤ K * |x - y| := by
  let G (x : ℝ) (y : J) := F y + K * |x - y|
  have hm (x : ℝ) : ∃ y : J, ∀ z : J, G x y ≤ G x z := by
    have hc : Continuous (G x) := by unfold G; fun_prop
    obtain ⟨y, _, hy⟩ := isCompact_univ.exists_isMinOn ⟨origin, mem_univ _⟩ hc.continuousOn
    exact ⟨y, fun z => hy (mem_univ z)⟩
  choose y hy using hm
  let g (x : ℝ) := G x (y x)
  have hs (x z : ℝ) : g x - g z ≤ K * |x - z| := by
    have he := hy x (y z)
    have hu := mul_le_mul_of_nonneg_left (abs_sub_le x z (y z : ℝ)) hK
    unfold g
    unfold G at he ⊢
    linarith only [hu, he]
  refine ⟨g, fun x => ⟨y x, rfl⟩, hy, fun x z => abs_sub_le_iff.mpr ⟨hs x z, ?_⟩⟩
  rw [abs_sub_comm]
  exact hs z x

private theorem approx (F : C(J, ℝ)) (he : 0 < ε) :
    ∃ K f, Curve K f ∧ ∀ x : J, |f x - (F x - F origin)| < ε := by
  obtain ⟨δ, hd, hu⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous F.continuous) ε he
  let K := 2 * ‖F‖ / δ
  have hK : 0 ≤ K := by unfold K; positivity
  obtain ⟨g, hg, hl, hg'⟩ := envelope F hK
  have hs (x : J) : g x ≤ F x ∧ F x - g x < ε := by
    refine ⟨by simpa using hl x x, ?_⟩
    obtain ⟨y, hy⟩ := hg x
    rw [hy]
    rcases lt_or_ge (dist x y) δ with h | h
    · have hv := hu h
      rw [Real.dist_eq] at hv
      linarith only [(abs_lt.mp hv).2, mul_nonneg hK (abs_nonneg ((x : ℝ) - y))]
    change δ ≤ dist (x : ℝ) y at h
    rw [Real.dist_eq] at h
    have ht := mul_le_mul_of_nonneg_left h hK
    rw [show K * δ = 2 * ‖F‖ from div_mul_cancel₀ _ hd.ne'] at ht
    have hn (z : J) : |F z| ≤ ‖F‖ := by simpa only [Real.norm_eq_abs] using F.norm_coe_le_norm z
    linarith only [ht, (abs_le.mp (hn x)).2, (abs_le.mp (hn y)).1, he]
  refine ⟨K, fun x => g x - g 0, ⟨hK, sub_self _, fun x y => ?_⟩, fun x => ?_⟩
  · rw [sub_sub_sub_cancel_right]
    exact hg' x y
  change |g x - g origin - (F x - F origin)| < ε
  rw [abs_lt]
  constructor <;> linarith only [(hs x).1, (hs x).2, (hs origin).1, (hs origin).2]

open TopologicalSpace

theorem tests : ∃ (A : ℕ → ℕ → ℝ → ℝ) (B : ℕ → ℕ → ℝ),
    (∀ i j, Curve (B i j) (A i j)) ∧
    ∀ f : ℝ → ℝ, ContinuousOn f (Icc 0 1) → f 0 = 0 →
      ∀ ε > (0 : ℝ), ∃ i j, ∀ x ∈ Icc (0 : ℝ) 1, |f x - A i j x| < ε := by
  let D := denseSeq C(J, ℝ)
  choose B A hA he using fun i (j : ℕ) =>
    approx (D i) (by positivity : (0 : ℝ) < 1 / (j + 1 : ℝ))
  refine ⟨A, B, hA, fun f hf h₀ ε hε => ?_⟩
  let F : C(J, ℝ) := ⟨fun x => f x, continuousOn_iff_continuous_domRestrict.mp hf⟩
  have hd : 0 < ε / 3 := by positivity
  obtain ⟨i, hi⟩ := Metric.denseRange_iff.mp (denseRange_denseSeq C(J, ℝ)) F _ hd
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hd
  have hu (x : J) : |f x - D i x| < ε / 3 := by
    rw [← Real.dist_eq]
    exact (ContinuousMap.dist_apply_le_dist (f := F) (g := D i) x).trans_lt hi
  refine ⟨i, j, fun x hx => ?_⟩
  have hl : |f 0 - D i origin| < ε / 3 := hu origin
  have hh : |A i j x - (D i ⟨x, hx⟩ - D i origin)| < ε / 3 := (he i j ⟨x, hx⟩).trans hj
  have hv : |f x - D i ⟨x, hx⟩| < ε / 3 := hu ⟨x, hx⟩
  rw [abs_lt] at hl hh hv ⊢
  constructor <;> linarith only [hl.1, hl.2, hh.1, hh.2, hv.1, hv.2, h₀]

theorem visit_of_approx (ht : ∀ n, 0 ≤ T n)
    (h : ∀ ε > (0 : ℝ), ∃ g, Visits S T g ∧ ∀ x ∈ Icc (0 : ℝ) 1, |f x - g x| < ε) :
    Visits S T f := by
  intro ε he
  obtain ⟨g, hg, hfg⟩ := h _ (half_pos he)
  refine (hg _ (half_pos he)).mono fun j hj n hn => ?_
  have hp := zero_lt_two.trans_le (start_ge j)
  have hm : T n / start j ^ 2 ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (ht n) (sq_nonneg _), (div_le_one (by positivity)).mpr hn.le⟩
  have hu := hfg _ hm
  have hv := hj n hn
  rw [abs_lt] at hu hv ⊢
  constructor <;> linarith only [hu.1, hu.2, hv.1, hv.2]

end Rati.Learning.Tube

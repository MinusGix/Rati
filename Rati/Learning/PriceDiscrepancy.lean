/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.RankThresholds

/-! # Largest error from a uniform price curve

For a sequence of nonincreasing functions into the unit interval,
a dense set of limiting values suffices to control the supremum of
the error from the reference curve, even across jumps and at the
endpoints. This applies to ordinary fractions of strict decisions.
-/

noncomputable section
namespace Rati.Learning.NormalRank
open ProbabilityTheory MeasureTheory Filter Set
open scoped ENNReal Topology

variable {x y p : ℝ}
open Occupation

variable {w X Y : ℕ → ℝ}
variable {q : ℕ → ℝ} {f : ℝ → ℝ}
open Tube
variable {T Z : ℕ → ℝ} {l r : ℝ}
variable {D : ℕ → ℝ → ℝ} {d a b c t : ℝ} {φ : ℕ → ℕ}

/-- Largest absolute deviation from the reference rule, including endpoints. -/
def worst (A : ℝ → ℝ) : ℝ :=
  sSup ((fun p => |A p - (1 - p)|) '' Icc (0 : ℝ) 1)

def deployment (X : ℕ → ℝ) (f : ℝ → ℝ) (n : ℕ) (p : ℝ) :=
  fraction count (fun i => X i < f p) n

def discrepancy (X : ℕ → ℝ) (f : ℝ → ℝ) (n : ℕ) :=
  worst (deployment X f n)

variable {A : ℝ → ℝ}

private theorem nonempty (A : ℝ → ℝ) :
    ((fun p => |A p - (1 - p)|) '' Icc (0 : ℝ) 1).Nonempty :=
  (nonempty_Icc.mpr zero_le_one).image _

private theorem bound (ha : MapsTo A (Icc 0 1) (Icc 0 1)) :
    1 ∈ upperBounds ((fun p => |A p - (1 - p)|) '' Icc (0 : ℝ) 1) := by
  rintro _ ⟨p, hp, rfl⟩
  exact abs_le.mpr ⟨by linarith only [(ha hp).1, hp.1], by linarith only [(ha hp).2, hp.2]⟩

theorem le_worst (ha : MapsTo A (Icc 0 1) (Icc 0 1)) (hp : p ∈ Icc (0 : ℝ) 1) :
    |A p - (1 - p)| ≤ worst A :=
  le_csSup ⟨_, bound ha⟩ ⟨p, hp, rfl⟩

theorem worst_mem (ha : MapsTo A (Icc 0 1) (Icc 0 1)) : worst A ∈ Icc (0 : ℝ) 1 :=
  ⟨(abs_nonneg _).trans (le_worst ha (left_mem_Icc.mpr zero_le_one)),
    csSup_le (nonempty A) (bound ha)⟩

def DenseBound (D : ℕ → ℝ → ℝ) (d : ℝ) :=
  ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ p ∈ Ioo a b, ∃ c,
    Tendsto (fun n => D n p) atTop (𝓝 c) ∧ |c - (1 - p)| ≤ d

theorem DenseBound.along (hb : DenseBound D d) (hm : ∀ n, AntitoneOn (D n) (Icc 0 1))
    (hd : 0 ≤ d) (ht : t ∈ Icc (0 : ℝ) 1) (hc : c ∈ Icc (0 : ℝ) 1)
    (hφ : Tendsto φ atTop atTop) (hq : ∀ n, q n ∈ Icc (0 : ℝ) 1)
    (hqt : Tendsto q atTop (𝓝 t)) (hD : Tendsto (fun n => D (φ n) (q n)) atTop (𝓝 c)) :
    |c - (1 - t)| ≤ d := by
  rw [abs_le]
  constructor
  · by_contra! hh
    have hl : t < min 1 (1 - c - d) :=
      lt_min (by linarith only [hh, hc.1, hd]) (by linarith only [hh])
    obtain ⟨p, hp, v, hv, hv'⟩ := hb _ _ ht.1 hl (min_le_left _ _)
    have hy : p ∈ Icc (0 : ℝ) 1 :=
      ⟨ht.1.trans hp.1.le, hp.2.le.trans (min_le_left _ _)⟩
    have he : v ≤ c := by
      apply le_of_tendsto_of_tendsto (hv.comp hφ) hD
      filter_upwards [hqt.eventually (gt_mem_nhds hp.1)] with n hn
      exact hm _ (hq n) hy hn.le
    linarith only [he, (abs_le.mp hv').1, (lt_min_iff.mp hp.2).2]
  by_contra! hh
  have hl : max 0 (1 + d - c) < t :=
    max_lt (by linarith only [hh, hc.2, hd]) (by linarith only [hh])
  obtain ⟨p, hp, v, hv, hv'⟩ := hb _ _ (le_max_left _ _) hl ht.2
  have hy : p ∈ Icc (0 : ℝ) 1 :=
    ⟨(le_max_left _ _).trans hp.1.le, hp.2.le.trans ht.2⟩
  have he : c ≤ v := by
    apply le_of_tendsto_of_tendsto hD (hv.comp hφ)
    filter_upwards [hqt.eventually (lt_mem_nhds hp.2)] with n hn
    exact hm _ hy (hq n) hn.le
  linarith only [he, (abs_le.mp hv').2, (max_lt_iff.mp hp.1).2]

theorem DenseBound.tendsto (hb : DenseBound D d) (hm : ∀ n, AntitoneOn (D n) (Icc 0 1))
    (hu : ∀ n, MapsTo (D n) (Icc 0 1) (Icc 0 1)) (hd : 0 ≤ d)
    (hl : ∀ b < d, ∃ p ∈ Icc (0 : ℝ) 1, ∃ c,
      Tendsto (fun n => D n p) atTop (𝓝 c) ∧ b < |c - (1 - p)|) :
    Tendsto (fun n => worst (D n)) atTop (𝓝 d) := by
  refine tendsto_order.mpr ⟨fun b h => ?_, fun b h => ?_⟩
  · obtain ⟨p, hp, c, hc, hy⟩ := hl b h
    filter_upwards [(hc.sub_const (1 - p)).abs.eventually (lt_mem_nhds hy)] with n hn
    exact hn.trans_le (le_worst (hu n) hp)
  by_contra! hh
  obtain ⟨φ, hφ, hφ'⟩ := extraction_of_frequently_atTop hh
  obtain ⟨e, he, he'⟩ := exists_between h
  have hw (n : ℕ) : ∃ p ∈ Icc (0 : ℝ) 1, e < |D (φ n) p - (1 - p)| := by
    obtain ⟨_, ⟨p, hp, rfl⟩, hv⟩ :=
      exists_lt_of_lt_csSup (nonempty (D (φ n))) (he'.trans_le (hφ' n))
    exact ⟨p, hp, hv⟩
  choose q hq hq' using hw
  obtain ⟨t, ht, ψ, hψ, ht'⟩ := isCompact_Icc.tendsto_subseq hq
  obtain ⟨c, hc, σ, hσ, hc'⟩ := isCompact_Icc.tendsto_subseq
    (x := fun n => D (φ (ψ n)) (q (ψ n))) (fun n => hu _ (hq _))
  have hq'' := ht'.comp hσ.tendsto_atTop
  have hy := hb.along hm hd ht hc (hφ.tendsto_atTop.comp
    (hψ.tendsto_atTop.comp hσ.tendsto_atTop)) (fun _ => hq _) hq'' hc'
  have hv : e ≤ |c - (1 - t)| :=
    ge_of_tendsto' (hc'.sub (hq''.const_sub 1)).abs (fun n => (hq' (ψ (σ n))).le)
  exact he.not_ge (hv.trans hy)

theorem deployment_maps (X : ℕ → ℝ) (f : ℝ → ℝ) (n : ℕ) :
    MapsTo (deployment X f n) (Icc 0 1) (Icc 0 1) :=
  fun _ _ => fraction_mem count_weights.nonneg _ n

theorem deployment_anti (X : ℕ → ℝ) (hf : StrictAntiOn f (Icc 0 1)) (n : ℕ) :
    AntitoneOn (deployment X f n) (Icc 0 1) := by
  intro a ha b hb h
  exact fraction_mono count_weights.nonneg (fun _ hi => hi.trans_le (hf.antitoneOn ha hb h)) n

theorem discrepancy_mem (X : ℕ → ℝ) (f : ℝ → ℝ) (n : ℕ) :
    discrepancy X f n ∈ Icc (0 : ℝ) 1 := worst_mem (deployment_maps X f n)

end Rati.Learning.NormalRank

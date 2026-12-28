/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ProbeMargins

/-! # Robust agreement at the reciprocal price

Both prices may have errors that vary with the record. A single
small exceptional set for each score cutoff absorbs all such errors.
Clip the reciprocal price at one to handle arbitrarily high cutoffs.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning Rati.Learning.Occupation MeasureTheory Set Filter Local Real Tube NormalBand
open scoped Topology

variable {Ω : Type*} {X : ℕ → Ω → Bool} {H : ProbePlan} {ω : Ω}
variable {a b q s u v δ : ℝ} {i : ℕ}
open ProductModel
variable {y : ℝ} {U V : ℕ → ℝ}

/-- The loss lies in [0,1]. For a large enough target inverse level
the latent posterior is always strictly below the price one. -/
def cappedPrice (t b : ℝ) := 1 / max 1 (log t - b)

theorem capped_eq (ht : 1 ≤ log s - b) : cappedPrice s b = reciprocalPrice s b := by
  rw [cappedPrice, max_eq_right ht, reciprocalPrice]

theorem capped_lt (hy : y ∈ Ioo (0 : ℝ) 1) (t b : ℝ) :
    cappedPrice t b < y ↔ b < inverseLevel t y := by
  have hm := zero_lt_one.trans_le (le_max_left 1 (log t - b))
  rw [cappedPrice, inverseLevel, div_lt_iff₀ hm, mul_comm y,
    ← div_lt_iff₀ hy.1, lt_max_iff, lt_sub_comm]
  have he : ¬1 / y < 1 := ((one_le_div hy.1).mpr hy.2.le).not_gt
  simp only [he, false_or]

theorem lt_capped (hy : y ∈ Ioo (0 : ℝ) 1) (t b : ℝ) :
    y < cappedPrice t b ↔ inverseLevel t y < b := by
  have hm := zero_lt_one.trans_le (le_max_left 1 (log t - b))
  rw [cappedPrice, inverseLevel, lt_div_iff₀ hm, mul_comm y,
    ← lt_div_iff₀ hy.1, max_lt_iff, sub_lt_comm]
  exact and_iff_right ((lt_div_iff₀ hy.1).mpr (by simpa using hy.2))

theorem latentPath_mem (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω) (i : ℕ) :
    H.latentPath X i ω ∈ Ioo (0 : ℝ) 1 :=
  ⟨H.latentPath_pos X ω i, latentCost_lt_one (continuous_likelihood _ _) (likelihood_pos _ _)⟩

/-- Include every tie as a possible disagreement. -/
def conflict (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω) (i : ℕ) (u v : ℝ) :=
  (H.directPath X i ω ≤ u ∧ v ≤ H.latentPath X i ω) ∨
    (H.latentPath X i ω ≤ v ∧ u ≤ H.directPath X i ω)

theorem conflict_capped (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω) (i : ℕ) (u v : ℝ) :
    H.conflict X ω i (u / H.timePath X i ω) (cappedPrice (H.timePath X i ω) v) ↔
      (H.directLevel X ω i ≤ u ∧ v ≤ H.latentInverse X ω i) ∨
      (H.latentInverse X ω i ≤ v ∧ u ≤ H.directLevel X ω i) := by
  have ht := zero_lt_two.trans_le (H.time_ge X i ω)
  have he := H.latentPath_mem X ω i
  simp only [conflict, ← not_lt, lt_capped he, capped_lt he, lt_div_iff₀' ht, div_lt_iff₀' ht,
    directLevel, latentInverse]

def vulnerable (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω) (q a : ℝ) (i : ℕ) :=
  let t := H.timePath X i ω
  ∃ u v : ℝ, |t ^ q * (u - (1 + a ^ 2))| ≤ 1 ∧ |t ^ q * (v - logShift a)| ≤ 1 ∧
    H.conflict X ω i (u / t) (cappedPrice t v)

theorem vulnerable_unclear (he : H.vulnerable X ω q a i) : H.unclear X ω q a i := by
  obtain ⟨u, v, hu, hv, hh⟩ := he
  rw [conflict_capped] at hh
  intro h
  have ht := rpow_pos_of_pos (zero_lt_two.trans_le (H.time_ge X i ω)) q
  rcases h.agree ht hu hv with ⟨_, hd, hr⟩ | ⟨_, hd, hr⟩
  · exact hh.elim (fun h => hr.not_ge h.2) (fun h => hd.not_ge h.2)
  exact hh.elim (fun h => hd.not_ge h.1) (fun h => hr.not_ge h.1)

namespace HarmonicPath
variable (h : H.HarmonicPath X ω)
include h

theorem robust (hq : q ∈ Ioo (1 / 2 : ℝ) 1) (hd : 0 < δ) :
    UniformRare Occupation.count (fun a i => δ ≤ a ∧ H.vulnerable X ω q a i) :=
  (h.margins hq hd).eventually_mono count_weights
    (Eventually.of_forall fun _ _ he => ⟨he.1, vulnerable_unclear he.2⟩)

theorem perturbed (ha : 0 < a) (hq : q ∈ Ioo (1 / 2 : ℝ) 1)
    (he : ∀ᶠ i in atTop, |H.timePath X i ω ^ q * (U i - (1 + a ^ 2))| ≤ 1 ∧
      |H.timePath X i ω ^ q * (V i - logShift a)| ≤ 1) :
    Tendsto (fraction Occupation.count (fun i =>
      H.conflict X ω i (U i / H.timePath X i ω) (cappedPrice (H.timePath X i ω) (V i))))
      atTop (𝓝 0) := by
  let E := fun (_ : ℝ) i => H.conflict X ω i (U i / H.timePath X i ω)
    (cappedPrice (H.timePath X i ω) (V i))
  suffices UniformRare Occupation.count E from this.limit count_weights a
  apply ((h.robust hq ha).map (fun _ : ℝ => a)).eventually_mono count_weights
  filter_upwards [he] with i hi _ hh
  exact ⟨le_rfl, U i, V i, hi.1, hi.2, hh⟩

theorem reciprocal (ha : 0 < a) :
    Tendsto (fraction Occupation.count (fun i =>
      H.conflict X ω i ((1 + a ^ 2) / H.timePath X i ω)
        (reciprocalPrice (H.timePath X i ω) (logShift a)))) atTop (𝓝 0) := by
  let E := fun (_ : ℝ) i => H.conflict X ω i ((1 + a ^ 2) / H.timePath X i ω)
    (reciprocalPrice (H.timePath X i ω) (logShift a))
  suffices UniformRare Occupation.count E from this.limit count_weights a
  have hr := h.robust (q := 3 / 4) (by constructor <;> norm_num) ha
  apply (hr.map (fun _ : ℝ => a)).eventually_mono count_weights
  filter_upwards [h.approx.log_top.eventually (eventually_ge_atTop (1 + logShift a))] with i hi _ hh
  change 1 + logShift a ≤ log (H.timePath X i ω) at hi
  refine ⟨le_rfl, 1 + a ^ 2, logShift a, by simp, by simp, ?_⟩
  rw [capped_eq (le_sub_iff_add_le.mpr hi)]
  exact hh

end HarmonicPath
end Rati.SLT.DiscountProbe.ProbePlan

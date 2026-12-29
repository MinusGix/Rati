/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.ShrinkingPrecision
import RatiSLT.VanishingReports

/-! # Exact equivalence between posterior concentration and precision

A measurable real target, possibly unbounded, is learnable exactly
when a finite-record rule can meet a shrinking precision requirement
with probability tending to one. The radius can be chosen in advance.
-/

noncomputable section
namespace Rati.SLT.BinaryEvidence.HistoryModel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ProbabilityTheory

variable {W : Type*} [MeasurableSpace W] (M : HistoryModel W)
    {ν : Measure W} [IsProbabilityMeasure ν] {g : W → ℝ} {n : ℕ}

open Rati.Learning.SmallReports

def Precision (ν : Measure W) (g : W → ℝ) : Prop :=
  ∃ (f : (n : ℕ) → Row n → ℝ) (r : ℕ → ℝ), (∀ n, 0 < r n) ∧ Antitone r ∧
    Tendsto r atTop (𝓝 0) ∧
    Tendsto (fun n => M.joint ν {p | |g p.1 - f n (history coord n p.2)| ≤ r n})
      atTop (𝓝 1)

variable {M}

/-- A bounded reparameterization allows unbounded targets even when
the original reward has no first moment under the prior. -/
theorem Reveals.estimator (h : M.Reveals ν g) (hg : Measurable g) :
    ∃ f : (n : ℕ) → Row n → ℝ, ∀ᵐ w ∂ν, ∀ᵐ s ∂M.stream w,
      Tendsto (fun n => f n (history coord n s)) atTop (𝓝 (g w)) := by
  have hm := Real.continuous_arctan.measurable
  have hi : Integrable (Real.arctan ∘ g) ν := by
    refine (integrable_const (Real.pi / 2)).mono' (hm.comp hg).aestronglyMeasurable
      (.of_forall fun w => ?_)
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩
  have ht := (h.comp hm).learns (hm.comp hg) hi
  refine ⟨fun n a => Real.tan ((M.rows n).posterior ν (Real.arctan ∘ g) a), ?_⟩
  filter_upwards [ht] with w hw
  filter_upwards [hw] with s hs
  have he := (Real.continuousAt_tan.mpr (Real.cos_arctan_pos (g w)).ne').tendsto.comp hs
  rw [Real.tan_arctan] at he
  exact he

theorem Reveals.precision (h : M.Reveals ν g) (hg : Measurable g) : M.Precision ν g := by
  obtain ⟨f, hf⟩ := h.estimator hg
  have hm (n : ℕ) : Measurable (fun p : W × Stream => f n (history coord n p.2)) :=
    (measurable_of_finite (f n)).comp (measurable_observations n)
  refine ⟨f, exists_radius hm (hg.comp measurable_fst) ?_⟩
  apply tendstoInMeasure_of_tendsto_ae (fun n => (hm n).aestronglyMeasurable)
  exact Measure.ae_compProd_of_ae_ae
    (measurableSet_tendsto_fun hm (hg.comp measurable_fst)) hf

/-- Even convergence in probability along a subsequence gives an exact
stream readout, by extracting a further almost surely convergent subsequence. -/
theorem reveals_of_inMeasure {f : ℕ → Stream → ℝ} (hf : ∀ n, Measurable (f n))
    (h : TendstoInMeasure (M.joint ν) (fun n => f n ∘ Prod.snd) atTop (g ∘ Prod.fst)) :
    M.Reveals ν g := by
  obtain ⟨k, _, hk⟩ := h.exists_seq_tendsto_ae
  refine ⟨fun s => limsup (fun i => f (k i) s) atTop,
    Measurable.limsup (fun i => hf (k i)), ?_⟩
  exact Measure.ae_ae_of_ae_compProd (μ := ν) (κ := M.kernel)
    (p := fun p => limsup (fun i => f (k i) p.2) atTop = g p.1)
    (hk.mono fun _ hp => hp.limsup_eq)

theorem Precision.reveals (h : M.Precision ν g) (hg : Measurable g) : M.Reveals ν g := by
  obtain ⟨f, r, _, _, hr, hc⟩ := h
  have hf (n : ℕ) := (measurable_of_finite (f n)).comp (continuous_history n).measurable
  exact reveals_of_inMeasure hf
    (converges_of_coverage (fun n => (hf n).comp measurable_snd) (hg.comp measurable_fst) hr hc)

theorem precision_iff_concentrates (M : HistoryModel W) (hg : Measurable g) :
    M.Precision ν g ↔ M.Concentrates ν g := by
  rw [M.concentrates_iff_reveals hg]
  exact ⟨fun h => h.reveals hg, fun h => h.precision hg⟩

end Rati.SLT.BinaryEvidence.HistoryModel

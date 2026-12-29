/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.BinaryCrossing

/-! # Coherent evidence under an arbitrary full-support record law

The filtration remembers exactly the observed binary prefix.
Ratios of coherent weights to the actual record probabilities are
nonnegative martingales. The observations can have feedback and
need not be independent or identically distributed.
-/

noncomputable section
namespace Rati.SLT.BinaryEvidence
open Rati.Learning MeasureTheory Filter Set
open scoped ENNReal Topology

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {X : ℕ → Ω → Bool} {D : (n : ℕ) → ProbDist (Row n) ℝ}
  {q : Weight} {n : ℕ}

def historyFiltration (hX : ∀ n, Measurable (history X n)) : Filtration ℕ m where
  seq i := MeasurableSpace.comap (history X i) inferInstance
  mono' := by
    intro i j hij s hs
    obtain ⟨A, _, rfl⟩ := hs
    exact ⟨initial hij ⁻¹' A, (initial hij ⁻¹' A).toFinite.measurableSet, rfl⟩
  le' i := measurable_iff_comap_le.mp (hX i)

def ratioProcess (D : (n : ℕ) → ProbDist (Row n) ℝ) (q : Weight)
    (X : ℕ → Ω → Bool) (i : ℕ) (ω : Ω) :=
  q i (history X i ω) / D i (history X i ω)

theorem ratio_adapted (hX : ∀ n, Measurable (history X n)) :
    StronglyAdapted (historyFiltration hX) (ratioProcess D q X) := by
  intro i
  have hm : Measurable[historyFiltration hX i] (history X i) :=
    measurable_iff_comap_le.mpr le_rfl
  exact ((measurable_of_finite (fun a => q i a / D i a)).comp hm).stronglyMeasurable

theorem ratio_integral (hX : MeasurePreserving (history X n) P (D n).toPMF.toMeasure)
    (hp : ∀ a, 0 < D n a) (q : Weight) (A : Set (Row n)) :
    (∫ ω in history X n ⁻¹' A, ratioProcess D q X n ω ∂P) = ∑ a, A.indicator (q n) a := by
  let f := fun a => q n a / D n a
  have hm := A.toFinite.measurableSet
  have he : (history X n ⁻¹' A).indicator (ratioProcess D q X n) =
      A.indicator f ∘ history X n := by
    funext ω
    by_cases ha : history X n ω ∈ A <;> simp [Set.indicator, ha, ratioProcess, f]
  rw [← integral_indicator (hX.measurable hm), he, Function.comp_def,
    ← integral_map hX.measurable.aemeasurable
      (measurable_of_finite (A.indicator f)).aestronglyMeasurable,
    hX.map_eq, ProbDist.integral_toPMF, ProbDist.expect]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : a ∈ A
  · simp only [Set.indicator_of_mem ha, f, mul_div_cancel₀ _ (hp _).ne']
  simp [ha]

theorem initial_follow (a : Row n) (b : Bool) : initial (Nat.le_succ n) (follow a b) = a := by
  funext i
  exact Fin.snoc_castSucc (α := fun _ => Bool) b a i

variable [IsProbabilityMeasure P]
variable (hX : ∀ n, MeasurePreserving (history X n) P (D n).toPMF.toMeasure)
  (hp : ∀ n a, 0 < D n a)
include hX hp

theorem Coherent.ratio_martingale (hq : Coherent q) :
    Martingale (ratioProcess D q X) (historyFiltration (fun n => (hX n).measurable)) P := by
  refine martingale_of_setIntegral_eq_succ (ratio_adapted _) (fun i => ?_) ?_
  · exact (hX i).integrable_comp_of_integrable (g := fun a => q i a / D i a) Integrable.of_finite
  intro i s hs
  obtain ⟨A, _, rfl⟩ := hs
  rw [ratio_integral (hX i) (hp i)]
  change _ = ∫ ω in history X (i + 1) ⁻¹' (initial (Nat.le_succ i) ⁻¹' A), _ ∂P
  rw [ratio_integral (hX (i + 1)) (hp (i + 1)), sum_follow]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : a ∈ A <;> simp [Set.indicator, initial_follow, ha, hq.split i a]

theorem Coherent.ae_ratio_limit (hq : Coherent q) :
    ∀ᵐ ω ∂P, ∃ c ≥ (0 : ℝ), Tendsto (fun n => ratioProcess D q X n ω) atTop (𝓝 c) := by
  have h := hq.ratio_martingale hX hp
  have hn (n : ℕ) (ω : Ω) : 0 ≤ ratioProcess D q X n ω :=
    div_nonneg (hq.nonneg _ _) (hp _ _).le
  have hb (n : ℕ) : eLpNorm (ratioProcess D q X n) 1 P ≤
      ENNReal.ofReal (∫ ω, ratioProcess D q X 0 ω ∂P) := by
    have he : (∫ ω, ratioProcess D q X 0 ω ∂P) = ∫ ω, ratioProcess D q X n ω ∂P := by
      simpa only [setIntegral_univ] using
        h.setIntegral_eq (Nat.zero_le n) (MeasurableSet.univ)
    rw [eLpNorm_one_eq_lintegral_eNorm (h.integrable n).aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm (h.integrable n), he]
    simp only [Real.norm_eq_abs, abs_of_nonneg (hn n _), le_refl]
  filter_upwards [h.submartingale.exists_ae_tendsto_of_bdd
    ((iSup_le hb).trans_lt ENNReal.ofReal_lt_top)] with ω hω
  obtain ⟨c, hc⟩ := hω
  exact ⟨c, ge_of_tendsto hc (Eventually.of_forall fun n => hn n ω), hc⟩

end Rati.SLT.BinaryEvidence

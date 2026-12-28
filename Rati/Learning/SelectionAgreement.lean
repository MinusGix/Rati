/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.WeakMargin
import Rati.Learning.SelectionRegret
import Rati.Learning.SelectionBudget
import Mathlib.Tactic.FieldSimp

/-! # Asymptotic agreement between nearly optimal rules

Weak convergence of (evidence, loss) and an atomless threshold
suffice to force agreement of the odds themselves under a bounded
cap. No moment bound on the evidence is required.
-/

noncomputable section
namespace Rati.Learning.Selection
open MeasureTheory Filter Set
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {H V R S : Ω → ℝ} {b C x r s t : ℝ}

def retention (H R : Ω → ℝ) (ω : Ω) := share (R ω) (H ω)

def Admissible (R : Ω → ℝ) (b : ℝ) := Measurable R ∧ ∀ ω, R ω ∈ Icc 0 b

omit [IsProbabilityMeasure P] in
theorem Admissible.meas (h : Admissible R b) (m : Model P H V) :
    Measurable (retention H R) :=
  m.evidence_meas.div (h.1.add m.evidence_meas)

omit [IsProbabilityMeasure P] in
theorem Admissible.mem (h : Admissible R b) (m : Model P H V) (ω : Ω) :
    retention H R ω ∈ Icc (floorShare H b ω) 1 := by
  obtain ⟨hl, hu⟩ := h.2 ω
  exact ⟨(share_strict (m.evidence_pos ω)).antitoneOn hl (hl.trans hu) hu,
    (share_mem hl (m.evidence_pos ω)).2⟩

theorem share_distance (ht : 0 < t) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    |share r t - share s t| = t / ((r + t) * (s + t)) * |r - s| := by
  have he : share r t - share s t = t / ((r + t) * (s + t)) * (s - r) := by
    unfold share
    field_simp
    ring
  rw [he, abs_mul, abs_of_pos (by positivity : 0 < t / ((r + t) * (s + t))), abs_sub_comm]

def sensitivity (C x : ℝ) (p : ℝ × ℝ) :=
  |p.2 - x| * (max 0 p.1 / (C + max 0 p.1) ^ 2)

theorem continuous_sensitivity (hC : 0 < C) (x : ℝ) : Continuous (sensitivity C x) := by
  have h : Continuous (fun p : ℝ × ℝ => max 0 p.1) := continuous_const.max continuous_fst
  exact (continuous_snd.sub continuous_const).abs.mul
    (h.div ((continuous_const.add h).pow 2) fun _ =>
      (sq_pos_of_pos (add_pos_of_pos_of_nonneg hC (le_max_left _ _))).ne')

theorem sensitivity_pos (hC : 0 < C) (ht : 0 < t) (hv : s ≠ x) :
    0 < sensitivity C x (t, s) := by
  simp only [sensitivity, max_eq_right ht.le]
  exact mul_pos (abs_pos.mpr (sub_ne_zero.mpr hv)) (by positivity)

theorem sensitivity_le (ht : 0 < t) (hr : r ∈ Icc 0 C) (hs : s ∈ Icc 0 C)
    (v x : ℝ) :
    |sensitivity C x (t, v)| * |r - s| ≤ |v - x| * |share r t - share s t| := by
  have hh := hr.1.trans hr.2
  simp only [sensitivity, max_eq_right ht.le, abs_of_nonneg (show
    0 ≤ |v - x| * (t / (C + t) ^ 2) by positivity)]
  rw [mul_assoc, share_distance ht hr.1 hs.1]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have hr' := add_pos_of_nonneg_of_pos hr.1 ht
  have hs' := add_pos_of_nonneg_of_pos hs.1 ht
  rw [sq]
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left ht.le (mul_pos hr' hs')
      (mul_le_mul (add_le_add_left hr.2 _) (add_le_add_left hs.2 _) hs'.le (by positivity)))
    (abs_nonneg _)


def excess (P : Measure Ω) (H V R : Ω → ℝ) (b : ℝ) :=
  regret P (floorShare H b) V (retention H R)

theorem excess_cap (m : Model P H V) (hb : 0 ≤ b) (hr : Admissible R b) :
    Integrable (excess P H V R b) P ∧
    (∫ ω, excess P H V R b ω ∂P) ∈
      Icc 0 (weightedMean P V (retention H R) - lowerMean P H V b) := by
  have h := m.problem hb
  exact ⟨(h.regret_mean (hr.meas m) (hr.mem m)).1, integral_nonneg fun ω =>
    mul_nonneg (abs_nonneg _) (abs_nonneg _), h.regret_bound (hr.meas m) (hr.mem m)⟩

theorem pair_bound (m : Model P H V) (hb : b ∈ Icc 0 C)
    (hr : Admissible R b) (hs : Admissible S b) (x : ℝ) :
    let B := fun ω => excess P H V R b ω + excess P H V S b ω + |lowerMean P H V b - x|
    Integrable (fun ω => |R ω - S ω|) P ∧ Integrable B P ∧
      ∀ ω, |R ω - S ω| ∈ Icc 0 C ∧
        |sensitivity C x (H ω, V ω)| * |R ω - S ω| ≤ B ω := by
  intro B
  have hr' (ω) : R ω ∈ Icc (0 : ℝ) C := Icc_subset_Icc_right hb.2 (hr.2 ω)
  have hs' (ω) : S ω ∈ Icc (0 : ℝ) C := Icc_subset_Icc_right hb.2 (hs.2 ω)
  have hu (ω) : |R ω - S ω| ≤ C := by
    rw [abs_le]
    constructor <;> linarith only [(hr' ω).1, (hs' ω).1, (hr' ω).2, (hs' ω).2]
  refine ⟨(integrable_const C).mono'
    (continuous_abs.measurable.comp (hr.1.sub hs.1)).aestronglyMeasurable
    (ae_of_all _ fun ω => ?_), ((excess_cap m hb.1 hr).1.add
      (excess_cap m hb.1 hs).1).add (integrable_const _), fun ω => ⟨⟨abs_nonneg _, hu ω⟩, ?_⟩⟩
  · rw [Real.norm_of_nonneg (abs_nonneg _)]
    exact hu ω
  exact (sensitivity_le (m.evidence_pos ω) (hr' ω) (hs' ω) _ _).trans
    ((m.problem hb.1).two_rules (hr.mem m) (hs.mem m) x ω)


variable {ι : Type*} {L : Filter ι}
  {A : ι → Type*} [∀ i, MeasurableSpace (A i)] {Q : (i : ι) → Measure (A i)}
  [∀ i, IsProbabilityMeasure (Q i)] {E U F G : (i : ι) → A i → ℝ} {D : ι → ℝ}

theorem excess_limit (hm : ∀ᶠ i in L, Model (Q i) (E i) (U i))
    (hb : ∀ᶠ i in L, 0 ≤ D i) (hr : ∀ᶠ i in L, Admissible (F i) (D i))
    (hl : Tendsto (fun i => lowerMean (Q i) (E i) (U i) (D i)) L (𝓝 x))
    (hv : Tendsto (fun i => weightedMean (Q i) (U i) (retention (E i) (F i))) L (𝓝 x)) :
    Tendsto (fun i => ∫ ω, excess (Q i) (E i) (U i) (F i) (D i) ω ∂Q i) L (𝓝 0) := by
  have h := hv.sub hl
  rw [sub_self] at h
  have he := (hm.and (hb.and hr)).mono fun i hi =>
    (excess_cap hi.1 hi.2.1 hi.2.2).2
  exact squeeze_zero' (he.mono fun _ hi => hi.1) (he.mono fun _ hi => hi.2) h

/-- Two sequences of rules attaining the limiting minimum agree in
mean absolute odds whenever the limiting law has no ties. -/
theorem odds_agree (h : TendstoInDistribution (fun i ω => (E i ω, U i ω)) L
      (fun ω => (H ω, V ω)) Q P)
    (hp : ∀ᵐ ω ∂P, 0 < H ω ∧ V ω ≠ x)
    (hm : ∀ᶠ i in L, Model (Q i) (E i) (U i))
    (hc : 0 < C) (hb : ∀ᶠ i in L, D i ∈ Icc 0 C)
    (hr : ∀ᶠ i in L, Admissible (F i) (D i)) (hs : ∀ᶠ i in L, Admissible (G i) (D i))
    (hl : Tendsto (fun i => lowerMean (Q i) (E i) (U i) (D i)) L (𝓝 x))
    (hf : Tendsto (fun i => weightedMean (Q i) (U i) (retention (E i) (F i))) L (𝓝 x))
    (hg : Tendsto (fun i => weightedMean (Q i) (U i) (retention (E i) (G i))) L (𝓝 x)) :
    Tendsto (fun i => ∫ ω, |F i ω - G i ω| ∂Q i) L (𝓝 0) := by
  have hb' := hb.mono fun _ hi => hi.1
  have he := ((excess_limit hm hb' hr hl hf).add (excess_limit hm hb' hs hl hg)).add
    (hl.sub_const x).abs
  rw [sub_self, abs_zero, zero_add, zero_add] at he
  apply weak_margin (C := C) (B := fun i ω =>
    excess (Q i) (E i) (U i) (F i) (D i) ω + excess (Q i) (E i) (U i) (G i) (D i) ω +
      |lowerMean (Q i) (E i) (U i) (D i) - x|) h (continuous_sensitivity hc x)
    (hp.mono fun _ hω => sensitivity_pos hc hω.1 hω.2)
  · filter_upwards [hm, hb, hr, hs] with i hi hd hr' hs'
    exact pair_bound hi hd hr' hs' x
  refine he.congr' ?_
  filter_upwards [hm, hb, hr, hs] with i hi hd hr' hs'
  have h₁ := (excess_cap hi hd.1 hr').1
  have h₂ := (excess_cap hi hd.1 hs').1
  have h₃ : Integrable (fun ω => excess (Q i) (E i) (U i) (F i) (D i) ω +
      excess (Q i) (E i) (U i) (G i) (D i) ω) (Q i) := h₁.add h₂
  rw [integral_add h₃ (integrable_const _), integral_add h₁ h₂,
    integral_const, probReal_univ, one_smul]

end Rati.Learning.Selection

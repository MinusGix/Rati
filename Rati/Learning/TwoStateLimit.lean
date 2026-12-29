/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Math.TentLimit
import Rati.Learning.DisclosureGap
import Rati.Learning.TwoStateCrossover
import Rati.Learning.TwoStateRisk

/-! # Asymptotic comparison from prior-by-prior testing

If each binary experiment has a limiting error at every fixed
prior, the one-sided deficiency converges to the largest excess
of the first limiting error over the second. The observation
alphabets can change with the experiment index.
-/

noncomputable section
namespace Rati.Learning.Channel.TwoState
open Set Filter Rati.Math
open scoped Topology

variable {Y Z : Type*} [Fintype Y] [Fintype Z]

theorem gap_eq_risk (K : Channel Bool Y ℝ) (L : Channel Bool Z ℝ) (t : ℝ) :
    gap K L t = risk K 1 t - risk L 1 t :=
  (risk_gap K L 1 t).symm

theorem deficiency_eq_maxGap [Nonempty Z] (K : Channel Bool Y ℝ) (L : Channel Bool Z ℝ) :
    K.deficiency L = Tent.maxGap 1 (risk K 1) (risk L 1) := by
  have hf := risk_profile K 1
  have hg := risk_profile L 1
  apply le_antisymm
  · refine deficiency_le K L (hf.maxGap_nonneg hg zero_le_one) fun t ht => ?_
    rw [gap_eq_risk]
    exact hf.le_maxGap hg ht
  obtain ⟨t, ht, he⟩ := hf.maxGap_attained hg zero_le_one
  rw [← he, ← gap_eq_risk]
  exact gap_le_deficiency K L ht

variable {ι : Type*} {I J : ι → Type*} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  {K : ∀ i, Channel Bool (I i) ℝ} {L : ∀ i, Channel Bool (J i) ℝ}
  {p : Filter ι} {f g : ℝ → ℝ}

def RiskLimit (K : ∀ i, Channel Bool (I i) ℝ) (p : Filter ι) (f : ℝ → ℝ) :=
  ∀ t ∈ Icc (0 : ℝ) 1, Tendsto (fun i => risk (K i) 1 t) p (𝓝 (f t))

theorem constant_risk_limit (K : Channel Bool Y ℝ) (p : Filter ι) :
    RiskLimit (I := fun _ => Y) (fun _ => K) p (risk K 1) :=
  fun _ _ => tendsto_const_nhds

variable [p.NeBot]

theorem RiskLimit.profile (h : RiskLimit K p f) : Tent.Profile 1 f :=
  Tent.Profile.of_tendsto (fun i => risk_profile (K i) 1) h

theorem RiskLimit.uniform (h : RiskLimit K p f) :
    TendstoUniformlyOn (fun i => risk (K i) 1) f p (Icc 0 1) :=
  Tent.Profile.uniform_limit (fun i => risk_profile (K i) 1) h

variable [∀ i, Nonempty (J i)]

theorem RiskLimit.deficiency (hf : RiskLimit K p f) (hg : RiskLimit L p g) :
    Tendsto (fun i => (K i).deficiency (L i)) p (𝓝 (Tent.maxGap 1 f g)) := by
  simp only [deficiency_eq_maxGap]
  exact Tent.Profile.tendsto_maxGap zero_le_one
    (fun i => risk_profile (K i) 1) (fun i => risk_profile (L i) 1) hf hg

theorem RiskLimit.deficiency_zero_iff (hf : RiskLimit K p f) (hg : RiskLimit L p g) :
    Tendsto (fun i => (K i).deficiency (L i)) p (𝓝 0) ↔
      ∀ t ∈ Icc (0 : ℝ) 1, f t ≤ g t := by
  rw [← hf.profile.maxGap_zero_iff hg.profile zero_le_one]
  have h := hf.deficiency hg
  exact ⟨fun ht => tendsto_nhds_unique h ht, fun he => he ▸ h⟩

theorem RiskLimit.equivalent_iff [∀ i, Nonempty (I i)]
    (hf : RiskLimit K p f) (hg : RiskLimit L p g) :
    (Tendsto (fun i => (K i).deficiency (L i)) p (𝓝 0) ∧
      Tendsto (fun i => (L i).deficiency (K i)) p (𝓝 0)) ↔ EqOn f g (Icc 0 1) := by
  rw [hf.deficiency_zero_iff hg, hg.deficiency_zero_iff hf]
  exact ⟨fun ⟨h, h'⟩ t ht => (h t ht).antisymm (h' t ht),
    fun h => ⟨fun _ ht => (h ht).le, fun _ ht => (h ht).ge⟩⟩


theorem dominates_iff_risk [Nonempty Z] {A : Channel Bool Y ℝ} {B : Channel Bool Z ℝ} :
    A.BlackwellDominates B ↔ ∀ t ∈ Icc (0 : ℝ) 1, risk A 1 t ≤ risk B 1 t := by
  rw [← deficiency_zero, deficiency_eq_maxGap, (risk_profile _ _).maxGap_zero_iff
    (risk_profile _ _) zero_le_one]

theorem risk_disclosure (s : Bool → ℝ) (hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    risk (disclosure s hs) 1 t = min (s false * t) (s true * (1 - t)) := by
  simp [risk, Fintype.sum_option,
    min_eq_left (mul_nonneg (sub_nonneg.mpr (hs true).2) (sub_nonneg.mpr ht.2)),
    min_eq_right (mul_nonneg (sub_nonneg.mpr (hs false).2) ht.1)]


/-- There is one prior at which the decision to stay silent
leaves a tie. It witnesses every positive simulation deficit. -/
theorem disclosure_test [Nonempty Z] (s : Bool → ℝ) (hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1)
    (hp : 0 < s false + s true) (A : Channel Bool Z ℝ) :
    (disclosure s hs).deficiency A =
      max 0 (Coordinate.uncertainty s - risk A 1 (s true / (s false + s true))) := by
  have he : 1 - s true / (s false + s true) = s false / (s false + s true) := by
    field_simp
    ring
  rw [deficiency_from_disclosure, Coordinate.uncertainty, sub_div, overlap, risk, he,
    Finset.sum_div]
  congr 2
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← min_div_div_right hp.le, mul_comm (s true) (A false y), mul_comm (s false) (A true y),
    mul_div_assoc, mul_div_assoc]

end Rati.Learning.Channel.TwoState

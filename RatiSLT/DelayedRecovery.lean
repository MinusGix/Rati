/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.DelayedDecision

/-! # Identification as a uniform decision guarantee

If the original stream separates the two states, a late stop has
little effect on any bounded decision. In contrast, keeping just
the disclosure indicator and the revealed states can lose up to a
quarter of the payoff range, even in the limit of a long prefix.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning MeasureTheory Set Filter BinaryEvidence Rati.Math Channel.TwoState
open ProbabilityTheory
open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → Bool}
  {H J V : ProbePlan} {u v : ℝ} {n k : ℕ}
variable {t : ℝ}

theorem perfect_limit_iff :
    Channel.LimitExperiment (H.pairChannel u J v) Channel.id ↔
      H.actionLaw u ⟂ₘ J.actionLaw v := by
  rw [(pair_limit _ _ _ _).limit_iff]
  have he (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
      Channel.TwoState.risk (Channel.id (Θ := Bool)) 1 x = 0 := by
    simp [Channel.TwoState.risk, Channel.id, min_eq_right hx.1,
      min_eq_left (sub_nonneg.mpr hx.2)]
  constructor
  · intro h
    exact (residualRisk_zero_iff (t := 1 / 2) (by norm_num)).mp
      ((h (by norm_num : (1 / 2 : ℝ) ∈ Icc 0 1)).trans (he _ (by norm_num)))
  intro h t ht
  rw [he _ ht]
  have hl := residualRisk_le_mass H u J v ht
  rw [commonMass_zero_iff.mpr h, zero_mul] at hl
  exact hl.antisymm ((residualRisk_profile _ _ _ _).bounds t ht).1

theorem stationary_perfect (hb : H.Bounded) (hg : H.FairGrowth) (huv : u ≠ v) :
    Channel.LimitExperiment (H.pairChannel u H v) Channel.id :=
  perfect_limit_iff.mpr ((stationary_singular_iff hb huv).mpr hg)

theorem prefix_variation (h : H.actionLaw u ⟂ₘ J.actionLaw v) :
    Tendsto (fun k => Rati.Learning.tvDist (H.law u k) (J.law v k)) atTop (𝓝 1) := by
  have he := (pair_risk_zero_iff (t := 1 / 2) (by norm_num)).mpr h
  simp only [fair_risk, pairChannel, Bool.false_eq_true, ↓reduceIte] at he
  have ht := (he.mul_const 2).const_sub 1
  simp only [zero_mul, sub_zero, div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0),
    sub_sub_cancel] at ht
  exact ht

theorem delayed_prefix (H : ProbePlan) (u v : ℝ) (k : ℕ) :
    (H.delayedStop k).pairChannel u (H.delayedStop k) v k = H.pairChannel u H v k := by
  ext b a
  cases b <;> simp [pairChannel, delayed_law]

theorem delayed_uniform (hb : H.Bounded) (hg : H.FairGrowth) (huv : u ≠ v)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ n ≥ k,
      ((H.delayedStop k).pairChannel u (H.delayedStop k) v n).Simulates Channel.id ε := by
  filter_upwards [(stationary_perfect hb hg huv).to_limit.eventually (gt_mem_nhds hε)]
    with k hk n hn
  apply Channel.simulates_iff_deficiency.mpr
  have he := Channel.deficiency_mono
    (pair_refining (H.delayedStop k) u (H.delayedStop k) v hn)
    (Channel.BlackwellDominates.refl Channel.id)
  rw [delayed_prefix] at he
  exact he.trans (le_of_lt hk)

theorem delayed_deficiency (hb : H.Bounded) (hg : H.FairGrowth) (huv : u ≠ v) (k : ℕ) :
    let G := H.delayedStop k
    Tendsto (fun n => (G.overlapReport u G v).deficiency (G.pairChannel u G v n)) atTop
      (𝓝 (Rati.Learning.tvDist (H.law u k) (H.law v k) / 4)) := by
  have h := overlap_deficiency (H.delayedStop k) u (H.delayedStop k) v
  rw [delayed_variation hb hg huv] at h
  simp only [Coordinate.uncertainty, silenceMass, ↓reduceIte, Bool.false_eq_true,
    delayed_commonMass hb hg huv, delayed_commonMass hb hg huv.symm] at h
  convert h using 2
  ring

/-- The same prefix controls both simulation errors, without first
passing to an infinite continuation. -/
theorem delayed_bounds (hb : H.Bounded) (hg : H.FairGrowth) (huv : u ≠ v) (hn : k ≤ n) :
    let G := H.delayedStop k
    let E := G.pairChannel u G v n
    let D := G.overlapReport u G v
    let e := (H.pairChannel u H v k).deficiency Channel.id
    E.deficiency Channel.id ≤ e ∧
      D.deficiency E ∈ Icc (1 / 4 - e) (1 / 4) := by
  intro G E D e
  have he : E.deficiency Channel.id ≤ e := by
    dsimp only [e]
    rw [← delayed_prefix]
    exact Channel.deficiency_mono (pair_refining G u G v hn)
      (Channel.BlackwellDominates.refl _)
  have hd : D.deficiency Channel.id = 1 / 4 := by
    rw [show D = G.overlapReport u G v from rfl, overlapReport, Channel.deficiency_perfect]
    simp only [Coordinate.uncertainty, silenceMass, G, Bool.false_eq_true, ↓reduceIte,
      delayed_commonMass hb hg huv, delayed_commonMass hb hg huv.symm]
    norm_num
  refine ⟨he, ?_, ?_⟩
  · linarith only [hd, he, Channel.deficiency_triangle D E Channel.id]
  exact (Channel.deficiency_mono (Channel.BlackwellDominates.refl D)
    (show Channel.id.BlackwellDominates E from ⟨E, E.comp_id⟩)).trans_eq hd

theorem delayed_diagonal (hb : H.Bounded) (hg : H.FairGrowth) (huv : u ≠ v)
    {N : ℕ → ℕ} (hn : ∀ᶠ k in atTop, k ≤ N k) :
    let E := fun k => (H.delayedStop k).pairChannel u (H.delayedStop k) v (N k)
    let D := fun k => (H.delayedStop k).overlapReport u (H.delayedStop k) v
    Channel.LimitExperiment E Channel.id ∧
      Tendsto (fun k => (D k).deficiency (E k)) atTop (𝓝 (1 / 4)) := by
  intro E D
  have ht := (stationary_perfect hb hg huv).to_limit
  have hl := ht.const_sub (1 / 4)
  rw [sub_zero] at hl
  have h := hn.mono fun k hk => delayed_bounds hb hg huv hk
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds ht (Eventually.of_forall fun _ => Channel.deficiency_nonneg)
      (h.mono fun _ he => he.1)
  · exact tendsto_const_nhds.congr fun k =>
      (Channel.deficiency_zero.mpr (show Channel.id.BlackwellDominates (E k)
        from ⟨E k, (E k).comp_id⟩)).symm
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
    (h.mono fun _ he => he.2.1) (h.mono fun _ he => he.2.2)

end Rati.SLT.DiscountProbe.ProbePlan

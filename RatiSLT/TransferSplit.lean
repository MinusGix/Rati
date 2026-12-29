/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.TransferSign

/-! # Arbitrary sign proportions inside all deployment regions

Measure the negative action under the uniform direct reward prior.
The same subsequence realizes the specified proportion among all
deployments of either model at every fixed threshold with positive
limiting deployment share.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning Rati.Learning.Occupation MeasureTheory Set Filter Local Real Tube NormalBand
open scoped Topology

variable {Ω : Type*} {X : ℕ → Ω → Bool} {H : ProbePlan} {ω : Ω}
variable {a b c x y t B δ ε : ℝ} {i n : ℕ}
variable {D L : ℝ → ℕ → Prop} {φ : ℕ → ℕ} {F G : ℝ → ℝ}
variable {r s : ℝ}
variable {N : ℝ → ℕ → Prop} {w : ℝ → ℝ}
open ScaleIdentity
variable {p : ℕ → Prop}

/-- All three shares are measured relative to the full prefix. -/
structure SplitLimit (p : ℕ → Prop) (D : ℝ → ℕ → Prop) (φ : ℕ → ℕ)
    (a : ℝ) (G : ℝ → ℝ) : Prop where
  total : CurveLimit (countCurve D) φ G
  left : CurveLimit (countCurve fun r i => p i ∧ D r i) φ (fun r => a * G r)
  right : CurveLimit (countCurve fun r i => ¬p i ∧ D r i) φ (fun r => (1 - a) * G r)

def among (p q : ℕ → Prop) (n : ℕ) :=
  amount Occupation.count (fun i => p i ∧ q i) n / amount Occupation.count q n

theorem SplitLimit.among (h : SplitLimit p D φ a G) (hr : 0 < G r) :
    Tendsto (fun k => among p (D r) (φ k)) atTop (𝓝 a) := by
  have hh := (h.left r).div (h.total r) hr.ne'
  simp only [mul_div_cancel_right₀ _ hr.ne'] at hh
  have hp := (h.total r).eventually (lt_mem_nhds hr)
  refine hh.congr' ?_
  filter_upwards [hp] with k hk
  have hm : mass Occupation.count (φ k) ≠ 0 := by
    intro hz
    rw [countCurve, fraction_eq, hz, div_zero] at hk
    exact (lt_irrefl _ hk)
  change fraction Occupation.count (fun i => p i ∧ D r i) (φ k) /
    fraction Occupation.count (D r) (φ k) = _
  rw [fraction_eq, fraction_eq, div_div_div_cancel_right₀ hm, ProbePlan.among]

theorem TangentPath.split_limit (h : H.TangentPath X ω) (hp : StrictMono φ)
    (hf : CurveLimit (belowCount (fun i => H.scorePath 0 X i ω)) φ F)
    (hs : squareShare F = G) (hl : leftShare F = (fun r => a * G r))
    (hr : rightShare F = (fun r => (1 - a) * G r)) (hn : H.AtSlopes X ω N)
    (hd : ∀ r i, H.originAligned X ω r i → (D r i ↔ H.scorePath 0 X i ω ^ 2 < r)) :
    SplitLimit (N 0) D φ a G := by
  have he (i) (hi : H.scorePath 0 X i ω ≠ 0) : H.scorePath 0 X i ω < 0 ↔ N 0 i :=
    ⟨hn.cut.yes 0 i, fun h => (hn.cut.le 0 i h).lt_of_ne hi⟩
  have ht := hf.square hp h.score_rare
  have ht' := hf.leftCount hp h.score_rare
  have ht'' := hf.rightCount
  rw [hs] at ht
  rw [hl] at ht'
  rw [hr] at ht''
  refine ⟨(MatchesCounts.curve
    (matchesCounts_of_rare _ h.origin_rare (fun r i hh => hd r i (not_not.mp hh))) hp _).mpr ht,
    fun r => ?_, fun r => ?_⟩
  · refine share_transfer hp (share_union (h.score_rare 0) (h.origin_rare r))
      (fun i hi => ?_) (ht' r)
    obtain ⟨hu, hv⟩ := not_or.mp hi
    exact and_congr (he i hu) (hd _ _ (not_not.mp hv)).symm
  refine share_transfer hp (share_union (h.score_rare 0) (h.origin_rare r))
    (fun i hi => ?_) (ht'' r)
  obtain ⟨hu, hv⟩ := not_or.mp hi
  exact and_congr (not_lt.symm.trans (not_congr (he i hu))) (hd _ _ (not_not.mp hv)).symm

theorem OriginPath.split (h : H.OriginPath X ω) (hg : SquareCurve G) (ha : a ∈ Icc (0 : ℝ) 1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ N D L, H.AtSlopes X ω N → H.AtOrigin X ω D L →
      Tendsto (fun k => fraction Occupation.count (N 0) (φ k)) atTop (𝓝 a) ∧
        SplitLimit (N 0) D φ a G ∧ SplitLimit (N 0) L φ a G := by
  obtain ⟨F, hf, hz, hs, hl, hr⟩ := hg.split ha
  obtain ⟨φ, hp, he⟩ := h.profile.curve hf
  refine ⟨φ, hp, fun _ _ _ hn hd => ?_⟩
  have ht := (h.toTangentPath.slope_counts hn).curve hp F |>.mpr he
  have hu := ht 0
  rw [hz] at hu
  exact ⟨hu, h.toTangentPath.split_limit hp he hs hl hr hn
    (fun _ _ hi => (hd.aligned hi).1),
    h.toTangentPath.split_limit hp he hs hl hr hn (fun _ _ hi => (hd.aligned hi).2)⟩

end Rati.SLT.DiscountProbe.ProbePlan

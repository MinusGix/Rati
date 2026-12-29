/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.OriginCurves
import RatiSLT.Preference

/-! # Decisions about signed reward versus squared loss

On the same sample path, vary the prior slope for a one-step transfer
decision and the price for a squared-cost deployment decision. A
single empirical curve describes all three families of decisions.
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

def directValue (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω) (w : ℝ → ℝ) (i : ℕ) :=
  preference w (H.signalLikelihood X i ω)

def latentValue (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω) (w : ℝ → ℝ) (i : ℕ) :=
  preference w (slice (H.signalLikelihood X i ω))

theorem directions (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω) (hw : TiltedDensity w (-b))
    (i : ℕ) :
    SameDirection (H.directValue X ω w i) (H.scorePath 0 X i ω - b) ∧
    SameDirection (H.latentValue X ω w i) (-b) :=
  ⟨hw.direct (H.designs X ω i) (records X ω i),
    hw.latent (continuous_likelihood _ _) (likelihood_pos _ _)⟩

/-- The direct learner takes the negative action whenever its
expected signed reward is negative, with free choice at zero. -/
structure AtSlopes (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω) (N : ℝ → ℕ → Prop) : Prop where
  take : ∀ b i, H.directValue X ω (rewardTilt b) i < 0 → N b i
  le : ∀ b i, N b i → H.directValue X ω (rewardTilt b) i ≤ 0

theorem strict_slopes (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω) :
    H.AtSlopes X ω (fun b i => H.directValue X ω (rewardTilt b) i < 0) :=
  ⟨fun _ _ => id, fun _ _ hi => hi.le⟩

theorem AtSlopes.cut (hn : H.AtSlopes X ω N) :
    CutRule (fun i => H.scorePath 0 X i ω) N := by
  refine ⟨fun b i hi => hn.take b i ?_, fun b i hi => le_of_not_gt fun hh => ?_⟩
  · exact (H.directions X ω (rewardTilt_density b) i).1.neg.mpr (sub_neg.mpr hi)
  exact (hn.le _ _ hi).not_gt
    ((H.directions X ω (rewardTilt_density b) i).1.pos.mpr (sub_pos.mpr hh))

theorem TangentPath.slope_counts (h : H.TangentPath X ω) (hn : H.AtSlopes X ω N) :
    MatchesCounts (fun i => H.scorePath 0 X i ω) (countCurve N) :=
  matchesCounts_of_rare _ h.score_rare fun b i he =>
    ⟨fun hi => (hn.cut.le b i hi).lt_of_ne he, hn.cut.yes b i⟩

namespace OriginPath
variable (h : H.OriginPath X ω)
include h

theorem transfer_curves (hn : H.AtSlopes X ω N) (hd : H.AtOrigin X ω D L) (F G K : ℝ → ℝ) :
    (∃ φ : ℕ → ℕ, StrictMono φ ∧ CurveLimit (countCurve N) φ F ∧
      CurveLimit (countCurve D) φ G ∧ CurveLimit (countCurve L) φ K) ↔
        ShareCurve F ∧ squareShare F = G ∧ G = K := by
  have he := h.toTangentPath.slope_counts hn
  constructor
  · rintro ⟨φ, hp, hf, hg, hk⟩
    obtain rfl := ((h.curves hd G K).mp ⟨φ, hp, hg, hk⟩).2
    obtain ⟨hs, hu⟩ := (h.signed_curves hd F G).mp
      ⟨φ, hp, (he.curve hp _).mp hf, hg, hk⟩
    exact ⟨hs, hu, rfl⟩
  rintro ⟨hf, hg, rfl⟩
  obtain ⟨φ, hp, hs, hu⟩ := (h.signed_curves hd F G).mpr ⟨hf, hg⟩
  exact ⟨φ, hp, (he.curve hp _).mpr hs, hu⟩

theorem uniform_transfer (hn : H.AtSlopes X ω N) (hd : H.AtOrigin X ω D L)
    (F G K : ℝ → ℝ) :
    (∃ φ : ℕ → ℕ, StrictMono φ ∧ UniformLimit (countCurve N) φ F ∧
      UniformLimit (countCurve D) φ G ∧ UniformLimit (countCurve L) φ K) ↔
        ContinuousShare F ∧ squareShare F = G ∧ G = K := by
  constructor
  · rintro ⟨φ, hp, hf, hg, hk⟩
    exact ⟨hn.cut.necessary hp hf h.toTangentPath.score_rare,
      ((h.transfer_curves hn hd F G K).mp
        ⟨φ, hp, hf.pointwise, hg.pointwise, hk.pointwise⟩).2⟩
  rintro ⟨hf, rfl, rfl⟩
  obtain ⟨φ, hp, hs, hu, hv⟩ := (h.transfer_curves hn hd F _ _).mpr ⟨hf.share, rfl, rfl⟩
  have hsq : ContinuousShare (squareShare F) := by
    have hc := hf.continuous
    refine ⟨((h.curves hd _ _).mp ⟨φ, hp, hu, hv⟩).1.1, ?_, ?_, ?_⟩
    · unfold squareShare
      fun_prop
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_le_atBot 0] with x hx
      simp [squareShare, sqrt_eq_zero_of_nonpos hx]
    have ht := (hf.high.comp tendsto_sqrt_atTop).sub (hf.low.comp
      (tendsto_neg_atTop_atBot.comp tendsto_sqrt_atTop))
    rw [sub_zero] at ht
    exact ht
  obtain ⟨hd', hl'⟩ := hd.cuts h.toTypical
  exact ⟨φ, hp, hn.cut.uniform hf hs, hd'.uniform hp hsq hu, hl'.uniform hp hsq hv⟩

end OriginPath
end Rati.SLT.DiscountProbe.ProbePlan

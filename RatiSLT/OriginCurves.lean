/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.OriginDecisions
import Rati.Learning.SplitCurve

/-! # Simultaneous deployment curves at zero

Unlike a threshold at a positive standardized score, the origin
sees both signs of a bounded raw score. The two learners have a
common limiting curve which vanishes on the nonpositive half-line.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning Rati.Learning.Occupation MeasureTheory Set Filter Local Real Tube NormalBand
open scoped Topology

variable {Ω : Type*} {X : ℕ → Ω → Bool} {H : ProbePlan} {ω : Ω}
variable {a b c x y t B δ ε : ℝ} {i n : ℕ}
variable {D L : ℝ → ℕ → Prop} {φ : ℕ → ℕ} {F G : ℝ → ℝ}
variable {r s : ℝ}

namespace OriginPath
variable (h : H.OriginPath X ω)
include h

theorem signed_curves (hd : H.AtOrigin X ω D L) (F G : ℝ → ℝ) :
    (∃ φ : ℕ → ℕ, StrictMono φ ∧
      CurveLimit (belowCount (fun i => H.scorePath 0 X i ω)) φ F ∧
      CurveLimit (countCurve D) φ G ∧ CurveLimit (countCurve L) φ G) ↔
        ShareCurve F ∧ squareShare F = G := by
  obtain ⟨hu, hv⟩ := h.toTangentPath.origin_counts hd
  constructor
  · rintro ⟨φ, hp, he, hf, _⟩
    have hg := he.square hp h.toTangentPath.score_rare
    exact ⟨he.share, funext fun b => tendsto_nhds_unique (hg b) ((hu.curve hp G).mp hf b)⟩
  rintro ⟨hf, rfl⟩
  obtain ⟨φ, hp, he⟩ := h.profile.curve hf
  have hg := he.square hp h.toTangentPath.score_rare
  exact ⟨φ, hp, he, (hu.curve hp _).mpr hg, (hv.curve hp _).mpr hg⟩

theorem simultaneous (hg : SquareCurve G) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ D L, H.AtOrigin X ω D L →
      CurveLimit (countCurve D) φ G ∧ CurveLimit (countCurve L) φ G := by
  obtain ⟨φ, hp, he⟩ := (h.profile.square_curve h.toTangentPath.score_rare).mpr hg
  refine ⟨φ, hp, fun _ _ hd => ?_⟩
  obtain ⟨hu, hv⟩ := h.toTangentPath.origin_counts hd
  exact ⟨(hu.curve hp _).mpr he, (hv.curve hp _).mpr he⟩

theorem curves (hd : H.AtOrigin X ω D L) (F G : ℝ → ℝ) :
    (∃ φ : ℕ → ℕ, StrictMono φ ∧ CurveLimit (countCurve D) φ F ∧
      CurveLimit (countCurve L) φ G) ↔ SquareCurve F ∧ F = G := by
  obtain ⟨hu, hv⟩ := h.toTangentPath.origin_counts hd
  constructor
  · rintro ⟨φ, hp, hf, hg⟩
    have he := (hu.curve hp F).mp hf
    exact ⟨he.squareCurve, funext fun b => tendsto_nhds_unique (he b)
      ((hv.curve hp G).mp hg b)⟩
  rintro ⟨hf, rfl⟩
  obtain ⟨φ, hp, he⟩ := h.simultaneous hf
  exact ⟨φ, hp, he _ _ hd⟩

theorem joint_counts (hd : H.AtOrigin X ω D L) (r s x y : ℝ) :
    MapClusterPt (x, y) atTop (fun n =>
      (fraction Occupation.count (D r) n, fraction Occupation.count (L s) n)) ↔
        SquareShares r s x y := by
  obtain ⟨hu, hv⟩ := h.toTangentPath.origin_counts hd
  exact hu.square_joint hv h.profile h.toTangentPath.score_rare r s x y

theorem uniform_curves (hd : H.AtOrigin X ω D L) (F G : ℝ → ℝ) :
    (∃ φ : ℕ → ℕ, StrictMono φ ∧ UniformLimit (countCurve D) φ F ∧
      UniformLimit (countCurve L) φ G) ↔ ContinuousShare F ∧ F 0 = 0 ∧ F = G := by
  obtain ⟨hu, hv⟩ := hd.cuts h.toTypical
  constructor
  · rintro ⟨φ, hp, hf, hg⟩
    have he := (h.curves hd F G).mp ⟨φ, hp, hf.pointwise, hg.pointwise⟩
    exact ⟨hu.necessary hp hf h.toTangentPath.origin_ties.1, he.1.2, he.2⟩
  rintro ⟨hf, hz, rfl⟩
  obtain ⟨φ, hp, hd', hl⟩ := (h.curves hd F F).mpr ⟨⟨hf.share, hz⟩, rfl⟩
  exact ⟨φ, hp, hu.uniform hp hf hd', hv.uniform hp hf hl⟩

end OriginPath
end Rati.SLT.DiscountProbe.ProbePlan

/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.CountSupport
import Rati.Learning.ShareLimits

/-! # The complete family of ordinary deployment curves

For each fixed positive cutoff there is a single event on which
every nondecreasing share curve is a subsequential limit for both
learners. Even the choices at ties can be made after the subsequence
is selected. The convergence is pointwise in the displacement.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning Rati.Learning.Occupation MeasureTheory Set Filter Local Real Tube NormalBand
open scoped Topology

variable {Ω : Type*} {X : ℕ → Ω → Bool} {H : ProbePlan} {ω : Ω}
variable {a b c x y t B δ ε : ℝ} {i n : ℕ}
variable {D L : ℝ → ℕ → Prop} {φ : ℕ → ℕ} {F G : ℝ → ℝ}

/-- Each rule must deploy at a strict saving and reject at a strict loss. -/
structure AtOffers (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω) (a : ℝ)
    (D L : ℝ → ℕ → Prop) : Prop where
  direct : ∀ b i, H.directPath X i ω < H.directOffer X ω a b i → D b i
  direct_le : ∀ b i, D b i → H.directPath X i ω ≤ H.directOffer X ω a b i
  latent : ∀ b i, H.latentPath X i ω < H.latentOffer X ω a b i → L b i
  latent_le : ∀ b i, L b i → H.latentPath X i ω ≤ H.latentOffer X ω a b i

theorem strict_offers (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω) (a : ℝ) :
    H.AtOffers X ω a (fun b i => H.directPath X i ω < H.directOffer X ω a b i)
      (fun b i => H.latentPath X i ω < H.latentOffer X ω a b i) :=
  ⟨fun _ _ => id, fun _ _ he => he.le, fun _ _ => id, fun _ _ he => he.le⟩

theorem weak_offers (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω) (a : ℝ) :
    H.AtOffers X ω a (fun b i => H.directPath X i ω ≤ H.directOffer X ω a b i)
      (fun b i => H.latentPath X i ω ≤ H.latentOffer X ω a b i) :=
  ⟨fun _ _ he => he.le, fun _ _ => id, fun _ _ he => he.le, fun _ _ => id⟩

theorem AtOffers.aligned (hd : H.AtOffers X ω a D L) (he : H.tangentAligned X ω a b i) :
    (D b i ↔ H.absoluteOffset X ω a i < b) ∧ (L b i ↔ H.absoluteOffset X ω a i < b) := by
  rcases he.prices with ⟨hb, h₁, h₂⟩ | ⟨hb, h₁, h₂⟩
  · exact ⟨iff_of_true (hd.direct _ _ h₁) hb, iff_of_true (hd.latent _ _ h₂) hb⟩
  exact ⟨iff_of_false (fun h => h₁.not_ge (hd.direct_le _ _ h)) hb.not_gt,
    iff_of_false (fun h => h₂.not_ge (hd.latent_le _ _ h)) hb.not_gt⟩

theorem TangentPath.counts (h : H.TangentPath X ω) (ha : 0 < a)
    (hd : H.AtOffers X ω a D L) :
    MatchesCounts (H.absoluteOffset X ω a) (countCurve D) ∧
    MatchesCounts (H.absoluteOffset X ω a) (countCurve L) := by
  let E := fun b i => ¬H.tangentAligned X ω a b i
  have he (b) : Tendsto (fraction Occupation.count (E b)) atTop (𝓝 0) := by
    simpa only [E, le_refl, true_and] using (h.aligned ha |b|).limit count_weights (a, b)
  exact ⟨matchesCounts_of_rare E he (fun _ _ hh => (hd.aligned (not_not.mp hh)).1),
    matchesCounts_of_rare E he (fun _ _ hh => (hd.aligned (not_not.mp hh)).2)⟩

namespace ProfilePath
variable (h : H.ProfilePath X ω a)
include h

theorem curves (hd : H.AtOffers X ω a D L) (F G : ℝ → ℝ) :
    (∃ φ : ℕ → ℕ, StrictMono φ ∧ CurveLimit (countCurve D) φ F ∧
      CurveLimit (countCurve L) φ G) ↔ ShareCurve F ∧ F = G := by
  obtain ⟨hu, hv⟩ := h.toTangentPath.counts h.pos hd
  exact hu.paired hv h.profile F G

theorem simultaneous (hF : ShareCurve F) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ D L, H.AtOffers X ω a D L →
      CurveLimit (countCurve D) φ F ∧ CurveLimit (countCurve L) φ F := by
  obtain ⟨φ, hp, he⟩ := h.profile.curve hF
  refine ⟨φ, hp, fun _ _ hd => ?_⟩
  obtain ⟨hu, hv⟩ := h.toTangentPath.counts h.pos hd
  exact ⟨(hu.curve hp F).mpr he, (hv.curve hp F).mpr he⟩

theorem joint_counts (hd : H.AtOffers X ω a D L) (b c x y : ℝ) :
    MapClusterPt (x, y) atTop (fun n =>
      (fraction Occupation.count (D b) n, fraction Occupation.count (L c) n)) ↔
        OrderedShares b c x y := by
  obtain ⟨hu, hv⟩ := h.toTangentPath.counts h.pos hd
  exact hu.joint hv h.profile b c x y

end ProfilePath
end Rati.SLT.DiscountProbe.ProbePlan

/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.OriginReciprocal
import Rati.Learning.EventualCut

/-! # Decision rules for posterior prices near zero

Starting with actual prices permits arbitrary tie breaking. Once the
accumulated information exceeds one, both price comparisons are cuts
in squared score units. Ties at any fixed cut have vanishing frequency.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning Rati.Learning.Occupation MeasureTheory Set Filter Local Real Tube NormalBand
open scoped Topology

variable {Ω : Type*} {X : ℕ → Ω → Bool} {H : ProbePlan} {ω : Ω}
variable {a b c x y t B δ ε : ℝ} {i n : ℕ}
variable {D L : ℝ → ℕ → Prop} {φ : ℕ → ℕ} {F G : ℝ → ℝ}
variable {r s : ℝ}

structure AtOrigin (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω)
    (D L : ℝ → ℕ → Prop) : Prop where
  direct : ∀ r i, H.directPath X i ω < H.originD X ω r i → D r i
  direct_le : ∀ r i, D r i → H.directPath X i ω ≤ H.originD X ω r i
  latent : ∀ r i, H.latentPath X i ω < H.originL X ω r i → L r i
  latent_le : ∀ r i, L r i → H.latentPath X i ω ≤ H.originL X ω r i

theorem strict_origin (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω) :
    H.AtOrigin X ω (fun r i => H.directPath X i ω < H.originD X ω r i)
      (fun r i => H.latentPath X i ω < H.originL X ω r i) :=
  ⟨fun _ _ => id, fun _ _ he => he.le, fun _ _ => id, fun _ _ he => he.le⟩

theorem weak_origin (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω) :
    H.AtOrigin X ω (fun r i => H.directPath X i ω ≤ H.originD X ω r i)
      (fun r i => H.latentPath X i ω ≤ H.originL X ω r i) :=
  ⟨fun _ _ he => he.le, fun _ _ => id, fun _ _ he => he.le, fun _ _ => id⟩

theorem AtOrigin.aligned (hd : H.AtOrigin X ω D L) (he : H.originAligned X ω r i) :
    (D r i ↔ H.scorePath 0 X i ω ^ 2 < r) ∧ (L r i ↔ H.scorePath 0 X i ω ^ 2 < r) := by
  rcases he with ⟨hb, h₁, h₂⟩ | ⟨hb, h₁, h₂⟩
  · exact ⟨iff_of_true (hd.direct _ _ h₁) hb, iff_of_true (hd.latent _ _ h₂) hb⟩
  exact ⟨iff_of_false (fun h => h₁.not_ge (hd.direct_le _ _ h)) hb.not_gt,
    iff_of_false (fun h => h₂.not_ge (hd.latent_le _ _ h)) hb.not_gt⟩

def originBidD (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω) (i : ℕ) :=
  originDirect (H.infoPath X ω i) (H.directPath X i ω)

def originBidL (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω) (i : ℕ) :=
  originLatent (H.infoPath X ω i) (H.latentPath X i ω)

theorem AtOrigin.cuts (hd : H.AtOrigin X ω D L) (h : H.Typical X ω) :
    EventualCut (H.originBidD X ω) D ∧ EventualCut (H.originBidL X ω) L := by
  have hh := h.info_top.eventually (eventually_gt_atTop 1)
  constructor
  · filter_upwards [hh] with i hi r
    have he := direct_origin_iff (zero_lt_one.trans hi) (H.directPath X i ω) r
    exact ⟨fun hr => hd.direct _ _ (he.1.mpr hr),
      fun hr => le_of_not_gt fun hy => (hd.direct_le _ _ hr).not_gt (he.2.mpr hy)⟩
  filter_upwards [hh] with i hi r
  have he := latent_origin_iff hi (H.latentPath_mem X ω i) r
  exact ⟨fun hr => hd.latent _ _ (he.1.mpr hr),
    fun hr => le_of_not_gt fun hy => (hd.latent_le _ _ hr).not_gt (he.2.mpr hy)⟩

namespace TangentPath
variable (h : H.TangentPath X ω)
include h

theorem origin_rare (r : ℝ) :
    Tendsto (fraction Occupation.count (fun i => ¬H.originAligned X ω r i)) atTop (𝓝 0) := by
  simpa only [le_refl, true_and] using (h.origin_aligned r).limit count_weights r

theorem origin_counts (hd : H.AtOrigin X ω D L) :
    MatchesCounts (fun i => H.scorePath 0 X i ω ^ 2) (countCurve D) ∧
    MatchesCounts (fun i => H.scorePath 0 X i ω ^ 2) (countCurve L) :=
  ⟨matchesCounts_of_rare _ h.origin_rare (fun _ _ hh => (hd.aligned (not_not.mp hh)).1),
    matchesCounts_of_rare _ h.origin_rare (fun _ _ hh => (hd.aligned (not_not.mp hh)).2)⟩

theorem score_rare : RareLevels (fun i => H.scorePath 0 X i ω) := by
  intro x
  refine squeeze_zero (fun _ => (fraction_mem count_weights.nonneg _ _).1)
    (fraction_mono count_weights.nonneg (fun i hi he => ?_)) (h.origin_rare (x ^ 2))
  exact he.elim (fun hh => hh.1.ne (congrArg (· ^ 2) hi))
    (fun hh => hh.1.ne' (congrArg (· ^ 2) hi))

theorem origin_ties : RareLevels (H.originBidD X ω) ∧ RareLevels (H.originBidL X ω) := by
  have ht (r : ℝ) : Tendsto (fraction Occupation.count (fun i =>
      H.originBidD X ω i = r ∨ H.originBidL X ω i = r)) atTop (𝓝 0) := by
    let E := fun (_ : ℝ) i => H.originBidD X ω i = r ∨ H.originBidL X ω i = r
    suffices UniformRare Occupation.count E from this.limit count_weights r
    apply ((h.origin_aligned r).map (fun _ : ℝ => r)).eventually_mono count_weights
    filter_upwards [h.toTypical.info_top.eventually (eventually_gt_atTop 1)] with i hi _ hh
    have hd := direct_origin_iff (zero_lt_one.trans hi) (H.directPath X i ω) r
    have hl := latent_origin_iff hi (H.latentPath_mem X ω i) r
    refine ⟨le_rfl, fun he => ?_⟩
    rcases he with ⟨_, hu, hv⟩ | ⟨_, hu, hv⟩
    · exact hh.elim (hd.1.mp hu).ne (hl.1.mp hv).ne
    exact hh.elim (hd.2.mp hu).ne' (hl.2.mp hv).ne'
  have hn := count_weights.nonneg
  exact ⟨fun r => squeeze_zero (fun _ => (fraction_mem hn _ _).1)
      (fraction_mono hn (fun _ => Or.inl)) (ht r),
    fun r => squeeze_zero (fun _ => (fraction_mem hn _ _).1)
      (fraction_mono hn (fun _ => Or.inr)) (ht r)⟩

end TangentPath
end Rati.SLT.DiscountProbe.ProbePlan

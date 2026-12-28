/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.DeploymentCurves
import Rati.Learning.UniformCountCurve

/-! # Recovering a deployment threshold from each posterior

For either learner the signed distance of the cost from the
unshifted price, in the appropriate coordinates, gives the exact
threshold in raw score units. This holds at every finite horizon.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning Rati.Learning.Occupation MeasureTheory Set Filter Local Real Tube NormalBand
open scoped Topology

variable {Ω : Type*} {X : ℕ → Ω → Bool} {H : ProbePlan} {ω : Ω}
variable {a b c x y t B δ ε : ℝ} {i n : ℕ}
variable {D L : ℝ → ℕ → Prop} {φ : ℕ → ℕ} {F G : ℝ → ℝ}

def directBid (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω) (a : ℝ) (i : ℕ) :=
  (H.directLevel X ω i - (1 + a ^ 2)) * √(H.timePath X i ω) / (2 * a)

def latentBid (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω) (a : ℝ) (i : ℕ) :=
  (H.latentInverse X ω i - logShift a) * √(H.timePath X i ω) / (2 * logSlope a)

private theorem bid {s : ℝ} (ht : 0 < t) (hs : 0 < s) (x y b : ℝ) :
    ((x - y) * t / s < b ↔ x < y + s * b / t) ∧
    (b < (x - y) * t / s ↔ y + s * b / t < x) := by
  rw [div_lt_iff₀' hs, ← lt_div_iff₀ ht, lt_div_iff₀' hs, ← div_lt_iff₀ ht]
  constructor <;> constructor <;> intro hh <;> linarith only [hh]

theorem directBid_iff (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω) (ha : 0 < a) (b : ℝ)
    (i : ℕ) :
    (H.directBid X ω a i < b ↔ H.directPath X i ω < H.directOffer X ω a b i) ∧
    (b < H.directBid X ω a i ↔ H.directOffer X ω a b i < H.directPath X i ω) := by
  have ht := zero_lt_two.trans_le (H.time_ge X i ω)
  simp only [directOffer, tangentDirectPrice, directTangent, lt_div_iff₀' ht, div_lt_iff₀' ht]
  exact bid (sqrt_pos.mpr ht) (mul_pos zero_lt_two ha) (H.directLevel X ω i) _ _

theorem latentBid_iff (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω) (ha : 0 < a) (b : ℝ)
    (i : ℕ) :
    (H.latentBid X ω a i < b ↔ H.latentPath X i ω < H.latentOffer X ω a b i) ∧
    (b < H.latentBid X ω a i ↔ H.latentOffer X ω a b i < H.latentPath X i ω) := by
  have ht := zero_lt_two.trans_le (H.time_ge X i ω)
  have hy := H.latentPath_mem X ω i
  simp only [latentOffer, tangentLatentPrice, latentTangent, lt_capped hy, capped_lt hy]
  exact bid (sqrt_pos.mpr ht) (mul_pos zero_lt_two (logSlope_pos ha)) (H.latentInverse X ω i) _ _

theorem AtOffers.cuts (hd : H.AtOffers X ω a D L) (ha : 0 < a) :
    CutRule (H.directBid X ω a) D ∧ CutRule (H.latentBid X ω a) L := by
  refine ⟨⟨fun b i hi => hd.direct b i ((H.directBid_iff X ω ha b i).1.mp hi), ?_⟩,
    ⟨fun b i hi => hd.latent b i ((H.latentBid_iff X ω ha b i).1.mp hi), ?_⟩⟩
  · exact fun b i hi => le_of_not_gt fun hh =>
      (hd.direct_le _ _ hi).not_gt ((H.directBid_iff X ω ha b i).2.mp hh)
  exact fun b i hi => le_of_not_gt fun hh =>
    (hd.latent_le _ _ hi).not_gt ((H.latentBid_iff X ω ha b i).2.mp hh)

theorem TangentPath.bid_ties (h : H.TangentPath X ω) (ha : 0 < a) (b : ℝ) :
    Tendsto (fraction Occupation.count (fun i => H.directBid X ω a i = b)) atTop (𝓝 0) ∧
    Tendsto (fraction Occupation.count (fun i => H.latentBid X ω a i = b)) atTop (𝓝 0) := by
  have he := h.match_limit ha b
  have hh (i) : H.directBid X ω a i = b ∨ H.latentBid X ω a i = b →
      H.tangentConflict X ω a b b i := by
    have hd := H.directBid_iff X ω ha b i
    have hl := H.latentBid_iff X ω ha b i
    unfold tangentConflict conflict
    grind
  have hn := count_weights.nonneg
  exact ⟨squeeze_zero (fun _ => (fraction_mem hn _ _).1)
      (fraction_mono hn (fun i hi => hh i (Or.inl hi))) he,
    squeeze_zero (fun _ => (fraction_mem hn _ _).1)
      (fraction_mono hn (fun i hi => hh i (Or.inr hi))) he⟩

namespace ProfilePath
variable (h : H.ProfilePath X ω a)
include h

theorem uniform_curves (hd : H.AtOffers X ω a D L) (F G : ℝ → ℝ) :
    (∃ φ : ℕ → ℕ, StrictMono φ ∧ UniformLimit (countCurve D) φ F ∧
      UniformLimit (countCurve L) φ G) ↔ ContinuousShare F ∧ F = G := by
  have hc := hd.cuts h.pos
  constructor
  · rintro ⟨φ, hp, hf, hg⟩
    exact ⟨hc.1.necessary hp hf (fun b => (h.toTangentPath.bid_ties h.pos b).1),
      ((h.curves hd F G).mp ⟨φ, hp, hf.pointwise, hg.pointwise⟩).2⟩
  rintro ⟨hf, rfl⟩
  obtain ⟨φ, hp, hu, hv⟩ := (h.curves hd F F).mpr ⟨hf.share, rfl⟩
  exact ⟨φ, hp, hc.1.uniform hf hu, hc.2.uniform hf hv⟩

omit h in
private theorem sandwich {u v z : ℝ} (hu : dist x u < ε) (hv : dist x v < ε)
    (hl : u ≤ z) (hh : z ≤ v) : |z - x| < ε := by
  rw [Real.dist_eq, abs_lt] at hu hv
  rw [abs_lt]
  constructor <;> linarith only [hu.2, hv.1, hl, hh]

/-- Uniformly in displacement and in tie policy, including policies
chosen separately for each observed prefix. -/
theorem uniform_all (hf : ContinuousShare F) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ ε > (0 : ℝ), ∀ᶠ k in atTop,
      ∀ D L, H.AtOffers X ω a D L → ∀ b,
        |countCurve D (φ k) b - F b| < ε ∧ |countCurve L (φ k) b - F b| < ε := by
  obtain ⟨φ, hp, he⟩ := h.simultaneous hf.share
  have hu := H.strict_offers X ω a
  have hv := H.weak_offers X ω a
  have hu' := he _ _ hu
  have hv' := he _ _ hv
  obtain ⟨hd, hl⟩ := hu.cuts h.pos
  obtain ⟨hd', hl'⟩ := hv.cuts h.pos
  refine ⟨φ, hp, fun ε hε => ?_⟩
  filter_upwards [Metric.tendstoUniformly_iff.mp (hd.uniform hf hu'.1) ε hε,
    Metric.tendstoUniformly_iff.mp (hl.uniform hf hu'.2) ε hε,
    Metric.tendstoUniformly_iff.mp (hd'.uniform hf hv'.1) ε hε,
    Metric.tendstoUniformly_iff.mp (hl'.uniform hf hv'.2) ε hε] with k h₁ h₂ h₃ h₄ D L r b
  have hn := count_weights.nonneg
  exact ⟨sandwich (h₁ b) (h₃ b) (fraction_mono hn (r.direct b) _)
      (fraction_mono hn (r.direct_le b) _),
    sandwich (h₂ b) (h₄ b) (fraction_mono hn (r.latent b) _) (fraction_mono hn (r.latent_le b) _)⟩

end ProfilePath

end Rati.SLT.DiscountProbe.ProbePlan

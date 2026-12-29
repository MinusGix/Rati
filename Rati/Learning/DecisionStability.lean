/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.DecisionCertificate

/-!
# A finite bound for an approximate summary

One direction of simulation can be imperfect. A single test still
controls the reverse direction linearly, even if the alphabet of
the summary changes.
-/

noncomputable section
namespace Rati.Learning.Channel.DecisionTest
open Set Rati.Math Filter
open scoped Topology

variable {Θ Y Z A : Type} [Fintype Θ] [Nonempty Θ] [Fintype Y] [Nonempty Y]
    [Fintype Z] [Nonempty Z] [Fintype A] [Nonempty A]
    {B : Channel Θ Y ℝ} {π : ProbDist Θ ℝ} {u : Θ → A → ℝ} {d c : ℝ}

/-- An operational bound in terms of the suboptimality margin,
the smallest prior mass, and the forward simulation error. -/
theorem Separates.approx (h : Separates B π u) (b : UnitPayoff u)
    (hd : 0 < d) (m : Margin B π u d) (hc : 0 < c) (p : ∀ θ, c ≤ π θ)
    (K : Channel Θ Z ℝ) :
    d * c * K.deficiency B ≤ B.bayesValue π u - K.bayesValue π u +
      (1 + d * c) * B.deficiency K := by
  obtain ⟨G,l,r⟩ := best_readout B K
  have t := h.recovery hd m hc p (K := G.comp B) ⟨G,rfl⟩
  have a := (bayes_le_deficiency _ K π b).trans l
  have e := (deficiency_triangle K (G.comp B) B).trans (add_le_add r le_rfl)
  linarith only [t,a,mul_le_mul_of_nonneg_left e (mul_pos hd hc).le]

theorem Certifies.stable (h : Certifies B π u) (b : UnitPayoff u) (p : ∀ θ, 0 < π θ) :
    ∃ t : ℝ, 0 < t ∧ ∀ {D : Type} [Fintype D] [Nonempty D] (K : Channel Θ D ℝ),
      t * K.deficiency B ≤ B.bayesValue π u - K.bayesValue π u +
        (1 + t) * B.deficiency K := by
  obtain ⟨d,hd,m⟩ := margin_exists B π u
  exact ⟨_,mul_pos hd (min_prior_pos p),fun K =>
    h.separates.approx b hd m (min_prior_pos p) (finMin_le π.prob) K⟩

variable {I : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Nonempty (I i)]
    {F : ∀ i, Channel Θ (I i) ℝ}

theorem Certifies.limit_iff (h : Certifies B π u) (b : UnitPayoff u) (p : ∀ θ, 0 < π θ)
    (k : Tendsto (fun i => B.deficiency (F i)) atTop (𝓝 0)) :
    LimitExperiment F B ↔
      Tendsto (fun i => (F i).bayesValue π u) atTop (𝓝 (B.bayesValue π u)) := by
  constructor
  · exact fun g => g.bayes π b
  intro e
  obtain ⟨t,w,f⟩ := h.stable b p
  have v := ((e.const_sub (B.bayesValue π u)).add (k.const_mul (1 + t))).div_const t
  simp only [sub_self,mul_zero,add_zero,zero_div] at v
  exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds v
    (fun _ => deficiency_nonneg) (fun i => (le_div_iff₀' w).mpr (f (F i))),k⟩

theorem forecast_iff_info (p : ∀ θ, 0 < π θ) {ρ : ProbDist Θ ℝ} (q : ∀ θ, 0 < ρ θ)
    (k : Tendsto (fun i => B.deficiency (F i)) atTop (𝓝 0)) :
    Tendsto (fun i => (F i).bayesValue π (forecast B π)) atTop
      (𝓝 (B.bayesValue π (forecast B π))) ↔
    Tendsto (fun i => mutualInfo ρ (F i)) atTop (𝓝 (mutualInfo ρ B)) :=
  (Certifies.limit_iff (forecast_certifies B p) (forecast_unit B π) p k).symm.trans
    (limit_iff_info_of_approx k q)

end Rati.Learning.Channel.DecisionTest

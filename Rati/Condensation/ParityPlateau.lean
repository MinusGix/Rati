/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityContender
import Rati.Condensation.ParityCommonValue

/-!
# When the gate remains optimal beyond the crossing

Openness of a strict exclusion on closed simplices gives a nonzero
right neighborhood. In particular, two independent binary masks
with identical laws cannot improve the gate immediately.
-/

noncomputable section
namespace Rati.Condensation
open Set

namespace NoisyParity.Masks
open Priority

variable {U V : Type} [Fintype U] [Fintype V] {μ : Law U} {ν : Law V} {n : Noise}

namespace Table

/-- Excluding a frequent optimizer at the crossing gives an open
interval around it, uniform over a compact family of mask laws. -/
theorem exclusion {Z : Type} [TopologicalSpace Z] {K : Set Z}
    {a : Z → U → ℝ} {b : Z → V → ℝ} (hc : IsCompact K)
    (ha : Continuous a) (hb : Continuous b)
    (no : ∀ z ∈ K, ¬ contender star.p (a z) (b z)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p ∈ Ioo (star.p - ε) (star.p + ε),
      ∀ z ∈ K, ¬ contender p (a z) (b z) := by
  have h : IsClosed {p | ∃ z ∈ K, contender p (a z) (b z)} := by
    apply Seed.closed_exists (r := fun p z => contender p (a z) (b z)) hc
    exact closed_contender.preimage
      (show Continuous (fun x : ℝ × Z => (x.1,a x.2,b x.2)) by fun_prop)
  have out : star.p ∈ {p | ∃ z ∈ K, contender p (a z) (b z)}ᶜ := by
    rintro ⟨z,hz,e⟩
    exact no z hz e
  obtain ⟨ε,pos,sub⟩ := Metric.isOpen_iff.mp h.isOpen_compl _ out
  refine ⟨ε,pos,fun p hp z hz c => sub (a := p) ?_ ⟨z,hz,c⟩⟩
  rw [Metric.mem_ball,Real.dist_eq,abs_lt]
  exact ⟨by linarith only [hp.1],by linarith only [hp.2]⟩

theorem contender_of_saving (h : Weak.CanSave n μ ν) : contender n.p μ.p ν.p := by
  have k := contender_of_lt (Function.Embedding.refl U) (Function.Embedding.refl V)
    ((fixed_lt_iff.mpr h).trans_le (min_le_left _ _))
  change contender n.p (μ.mass id) (ν.mass id) at k
  rwa [show μ.mass id = μ.p from funext μ.push_id,show ν.mass id = ν.p from funext ν.push_id] at k

theorem crossing_fits (h : contender star.p μ.p ν.p) : Weak.Fits crossingNoise μ ν := by
  apply fits_of_contender (Function.Embedding.refl U) (Function.Embedding.refl V)
  change contender star.p (μ.mass id) (ν.mass id)
  rwa [show μ.mass id = μ.p from funext μ.push_id,show ν.mass id = ν.p from funext ν.push_id]

end Table

theorem high_of_saving (h : Weak.CanSave n μ ν) : star.p < n.p :=
  (helps_iff n).mp ((helps_iff_optimum_lt n).mpr
    ((fixed_bounds n μ ν).1.trans_lt (fixed_lt_iff.mpr h)))

/-- Missing the crossing events excludes any gain on a whole interval. -/
theorem fixed_plateau (miss : ¬ Weak.Fits crossingNoise μ ν) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ n : Noise, n.p < star.p + ε → fixedValue n μ ν = n.target := by
  obtain ⟨ε,pos,near⟩ := Table.exclusion (isCompact_singleton (x := ()))
    (continuous_const (y := (μ.p : U → ℝ))) (continuous_const (y := (ν.p : V → ℝ)))
    (fun _ _ c => miss (Table.crossing_fits c))
  refine ⟨ε,pos,fun n hp => ((fixed_bounds n μ ν).2).eq_or_lt.resolve_right ?_⟩
  intro lt
  have h := fixed_lt_iff.mp lt
  exact near _ ⟨(sub_lt_self _ pos).trans (high_of_saving h),hp⟩ () rfl
    (Table.contender_of_saving h)

/-- A single right neighborhood works for *all* choices of a common
binary bias, even biases depending on the noise. -/
theorem binary_plateau :
    ∃ ε : ℝ, 0 < ε ∧ ∀ n : Noise, n.p < star.p + ε → commonValue Bool n.p = n.target := by
  have miss (w : Bool → ℝ) (hw : w ∈ Seed.weights Bool) : ¬ Table.contender star.p w w := by
    obtain ⟨F,inst,ρ,e,rfl⟩ := Seed.support hw
    intro h
    have fit := Table.fits_of_contender e e h
    have size := fit.identical_lower (pinScore_pinned crossingNoise le_rfl)
    have le := Fintype.card_le_of_injective e e.injective
    simp only [Fintype.card_bool] at le
    omega
  obtain ⟨ε,pos,near⟩ :=
    Table.exclusion (Seed.weights_compact Bool) continuous_id continuous_id miss
  refine ⟨ε,pos,fun n hp => ((common_bounds n Bool).2).eq_or_lt.resolve_right ?_⟩
  intro lt
  obtain ⟨μ,eq,_⟩ := common_minimum n Bool
  have h := fixed_lt_iff.mp (eq.trans_lt lt)
  have am : (μ.p : Bool → ℝ) ∈ Seed.weights Bool := by
    rw [← show μ.mass id = μ.p from funext μ.push_id]
    exact Seed.in_weights μ id
  exact near _ ⟨(sub_lt_self _ pos).trans (high_of_saving h),hp⟩ μ.p am
    (Table.contender_of_saving h)

end NoisyParity.Masks

end Rati.Condensation

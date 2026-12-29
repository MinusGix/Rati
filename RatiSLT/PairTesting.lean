/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.OnePersonLimit
import RatiSLT.PairBudget

/-! # The sharp threshold for two specified populations

The first differing moment controls separation in weak records.
A growing number of people is also needed unless the latent laws
are mutually singular. No monotonicity of the design is assumed.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily
open scoped ENNReal Topology
open Real

variable {m k j : ℕ} {d : ℝ} {μ ν : Population}
variable {S : Schedule} {φ : ℕ → ℕ}

def Schedule.along (S : Schedule) (φ : ℕ → ℕ) : Schedule where
  m := S.m ∘ φ
  N := S.N ∘ φ
  d := S.d ∘ φ

theorem Vanishing.along (hs : Vanishing S) (hφ : Tendsto φ atTop atTop) :
    Vanishing (S.along φ) := ⟨hφ.eventually hs.positive, hs.limit.comp hφ⟩

theorem Budget.along (h : Budget S k) (hφ : Tendsto φ atTop atTop) :
    Budget (S.along φ) k := by
  unfold Budget at h
  exact h.comp hφ

theorem Budget.nonempty (h : Budget S k) : ∀ᶠ i in atTop, 0 < S.N i := by
  filter_upwards [h.eventually (eventually_gt_atTop 0)] with i hi
  exact Nat.pos_of_ne_zero fun he => by simp [he] at hi

theorem Budget.informative (h : Budget S k) {n : ℕ} (hn : ∀ i, S.N i ≤ n) :
    Informative S := by
  refine tendsto_atTop.mpr fun b => ?_
  filter_upwards [h.eventually (eventually_gt_atTop (n * (max 0 b)^k : ℝ))] with i hi
  by_contra! hlt
  exact hi.not_ge (mul_le_mul (Nat.cast_le.mpr (hn i))
    (pow_le_pow_left₀ (by unfold info; positivity)
      (hlt.le.trans (le_max_right _ _)) _) (by unfold info; positivity) (by positivity))

theorem separated_of_singular (hs : Vanishing S) (hm : ∀ᶠ i in atTop, 2 ≤ S.m i)
    (hk : 0 < k) (h : MatchBelow k μ ν) (he : moment k μ ≠ moment k ν)
    (ho : (μ : Measure Signal) ⟂ₘ (ν : Measure Signal)) (hb : Budget S k) :
    Separated S μ ν := by
  refine tendsto_of_subseq_tendsto fun φ hφ => ?_
  by_cases hg : Tendsto (S.N ∘ φ) atTop atTop
  · exact ⟨id, (separated_iff_of_growing (hs.along hφ) (hφ.eventually hm)
      hk h he hg).mpr (hb.along hφ)⟩
  rw [tendsto_atTop] at hg
  obtain ⟨n, hn⟩ := not_forall.mp hg
  obtain ⟨ψ, hψ, hp⟩ := exists_seq_forall_of_frequently (not_eventually.mp hn)
  have hi := hb.along (hφ.comp hψ)
  have hh : ∀ i, (S.along (φ ∘ ψ)).N i ≤ n := fun i => (lt_of_not_ge (hp i)).le
  exact ⟨ψ, (hi.informative hh).separates (hs.along (hφ.comp hψ)) hi.nonempty ho⟩

/-- A complete test criterion for a fixed pair. In particular a
single increasingly informative record can distinguish mutually
singular populations, but no bounded panel can consistently
distinguish populations sharing positive mass. -/
theorem separated_iff (hs : Vanishing S) (hm : ∀ᶠ i in atTop, 2 ≤ S.m i)
    (hk : 0 < k) (h : MatchBelow k μ ν) (he : moment k μ ≠ moment k ν) :
    Separated S μ ν ↔ Budget S k ∧
      (Tendsto S.N atTop atTop ∨ (μ : Measure Signal) ⟂ₘ (ν : Measure Signal)) := by
  refine ⟨fun ht => ⟨ht.budget hs hk h, or_iff_not_imp_right.mpr ht.people⟩, ?_⟩
  rintro ⟨hb, hN | ho⟩
  · exact (separated_iff_of_growing hs hm hk h he hN).mpr hb
  exact separated_of_singular hs hm hk h he ho hb

end Rati.SLT.DiscountProbe.FreshPanel

/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityEventLimit

/-!
# Testing reusable masks at finitely many noise levels

A dense set above the transition suffices. For each desired accuracy
there is a finite test suite drawn from this set and a common price
tolerance. The two laws may differ and their alphabets may grow.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Stability
open Real Set Rati.Learning TwoReader

open Priority Search Filter Topology

/-- The tests can approximate every noise above the crossing. -/
def Samples (D : Set Noise) :=
  ∀ n : Noise, star.p < n.p → ∀ δ > (0:ℝ),
    ∃ m ∈ D, star.p < m.p ∧ |n.p-m.p| < δ

/-- Rational probes suffice, even though the optimal marks there
cannot both be rational. -/
theorem rational_samples : Samples {m | ∃ q : ℚ, m.p = q} := by
  intro n high δ d
  obtain ⟨q,l,u⟩ := exists_rat_btwn (max_lt high (sub_lt_self n.p d))
  obtain ⟨a,b⟩ := max_lt_iff.mp l
  refine ⟨⟨q,by linarith only [a,star_ge],u.trans n.small⟩,⟨q,rfl⟩,a,?_⟩
  exact abs_sub_lt_iff.mpr ⟨by dsimp; linarith only [b],(sub_neg.mpr u).trans d⟩

variable {D : Set Noise} {δ ε : ℝ}

theorem Samples.net (h : Samples D) (d : 0 < δ) :
    ∃ s : Finset Noise, (∀ m ∈ s, m ∈ D ∧ star.p < m.p) ∧
      ∀ n : Noise, star.p < n.p → ∃ m ∈ s, |n.p-m.p| < δ := by
  let A := {m : Noise | m ∈ D ∧ star.p < m.p}
  have c : TotallyBounded (Noise.p '' A) := by
    refine (isCompact_Icc (a := star.p) (b := 1/2)).totallyBounded.subset ?_
    rintro _ ⟨m,hm,rfl⟩
    exact ⟨hm.2.le,m.small.le⟩
  obtain ⟨t,sub,f,cover⟩ := Metric.finite_approx_of_totallyBounded c _ (half_pos d)
  obtain ⟨s,eq⟩ := (f.preimage Noise.p_injective.injOn).exists_finset_coe
  refine ⟨s,?_,?_⟩
  · intro m hm
    obtain ⟨z,hz,hp⟩ := sub (show m ∈ Noise.p ⁻¹' t by rwa [← eq])
    exact Noise.p_injective hp ▸ hz
  intro n high
  obtain ⟨m,hm,a,l⟩ := h n high _ (half_pos d)
  obtain ⟨p,hp,r⟩ := mem_iUnion₂.mp (cover (mem_image_of_mem Noise.p
    (show m ∈ A from ⟨hm,a⟩)))
  obtain ⟨z,_,rfl⟩ := sub hp
  rw [Metric.mem_ball,Real.dist_eq] at r
  refine ⟨z,show z ∈ (s : Set Noise) by rw [eq]; exact hp,?_⟩
  exact (abs_sub_le _ m.p _).trans_lt ((add_lt_add l r).trans_eq (add_halves δ))

/-- To test a pair to uniform precision ε it suffices to test the
same laws to precision η at finitely many points of D. -/
theorem Samples.finite_tests (h : Samples D) (e : 0 < ε) :
    ∃ s : Finset Noise, (∀ m ∈ s, m ∈ D ∧ star.p < m.p) ∧
      ∃ η > (0:ℝ), ∀ {U V : Type} [Fintype U] [Fintype V] (μ : Law U) (ν : Law V),
        (∀ m ∈ s, fixedValue m μ ν < optimum m + η) →
          ∀ n : Noise, fixedValue n μ ν < optimum n + ε := by
  obtain ⟨δ,d,g⟩ := transfer_trial e
  obtain ⟨s,sub,f⟩ := h.net d
  have all : ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ m ∈ s, ∀ {U V : Type} [Fintype U] [Fintype V]
      (μ : Law U) (ν : Law V), fixedValue m μ ν < optimum m + η → Close m μ ν δ := by
    apply (eventually_all_finset s).mpr
    intro m hm
    obtain ⟨r,rp,k⟩ := necessary (sub m hm).2 d
    filter_upwards [Ioc_mem_nhdsGT rp] with η hη
    intro U V _ _ μ ν low
    exact k μ ν (low.trans_le (by gcongr; exact hη.2))
  obtain ⟨η,hη,w⟩ := ((eventually_mem_set.mpr self_mem_nhdsWithin).and all).exists
  refine ⟨s,sub,η,hη,?_⟩
  intro U V _ _ μ ν good n
  rcases le_or_gt n.p star.p with a|a
  · rw [fixed_eq_iff.mpr (Or.inl a)]
    exact lt_add_of_pos_right _ e
  obtain ⟨m,hm,p⟩ := f n a
  exact g p μ ν (w m hm μ ν (good m hm))

/-- Pointwise convergence on the probes implies uniform convergence
on the entire open noise interval. -/
theorem Samples.uniform (h : Samples D) {ι : Type*} {l : Filter ι}
    {U V : ι → Type} [∀ i, Fintype (U i)] [∀ i, Fintype (V i)]
    (μ : ∀ i, Law (U i)) (ν : ∀ i, Law (V i))
    (pointwise : ∀ n ∈ D, star.p < n.p →
      Tendsto (fun i => fixedValue n (μ i) (ν i)) l (𝓝 (optimum n))) :
    ∀ ε > (0:ℝ), ∀ᶠ i in l, ∀ n : Noise, fixedValue n (μ i) (ν i) < optimum n + ε := by
  intro ε e
  obtain ⟨s,sub,η,hη,f⟩ := h.finite_tests e
  have all : ∀ᶠ i in l, ∀ n ∈ s, fixedValue n (μ i) (ν i) < optimum n + η := by
    apply (eventually_all_finset s).mpr
    intro n hn
    exact (pointwise n (sub n hn).1 (sub n hn).2).eventually
      (gt_mem_nhds (lt_add_of_pos_right _ hη))
  exact all.mono fun _ a => f _ _ a

end Rati.Condensation.NoisyParity.Masks.Stability

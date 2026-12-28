/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.OrderMenu
import Rati.Condensation.OrderBoundary

/-!
# Exact uniform and pointwise boundaries for promised orders

If zero is allowed, only countably many biases are excluded
from the open window. This is enough to retain the upper bounds
from the Baire argument. If zero is excluded the remaining
promise is countable and the exact answer is learnable.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Set Filter Topology Rati.Learning Rati.Learning.Classification Law

open Marginal Marginal.Arithmetic
variable {E : Type} [Fintype E] {σ : Law E} {V : Set ℝ} {L : Set (WithTop ℕ)}

theorem menu_baire (σ : Law E) (ho : IsOpen V) (hz : 0 ∈ L) :
    BaireSpace (orderMenu σ V L) := by
  have hc : ((tagOrder σ ⁻¹' L)ᶜ).Countable := by
    apply (finiteBits_countable σ 0).mono
    intro z h
    by_contra hu
    exact h (by rw [mem_preimage,tagOrder_zero.mpr hu]; exact hz)
  have hg := hc.isGδ_compl
  rw [compl_compl] at hg
  exact ((ho.inter isOpen_Ioo).isGδ.inter hg).baireSpace_of_t2Space_locallyCompactSpace

variable (m : Mixed σ) (ho : IsOpen V) (hn : (V ∩ Ioo (0 : ℝ) 1).Nonempty)
include m ho hn

theorem menu_uniform {s : Finset (WithTop ℕ)} (hs : ↑s ⊆ range (tagOrder σ))
    (hne : s.Nonempty) (N : ℕ) (b : ℝ) :
    (∃ C : Classification.Rule (Fin N → Bool) (WithTop ℕ),
      UniformSuccess (menuSamples σ V s) (menuLabel σ V s) C b) ↔ b ≤ 1 / (s.card : ℝ) := by
  have hr := menu_range m ho hn hs
  obtain ⟨k,hk⟩ := hne
  obtain ⟨x,_⟩ := (show k ∈ range (menuLabel σ V s) by rwa [hr])
  exact (menu_dense m ho _).uniform x hr.symm N b

theorem menu_uniform_infinite (hs : L ⊆ range (tagOrder σ)) (hi : L.Infinite)
    (N : ℕ) (b : ℝ) :
    (∃ C : Classification.Rule (Fin N → Bool) (WithTop ℕ),
      UniformSuccess (menuSamples σ V L) (menuLabel σ V L) C b) ↔ b ≤ 0 :=
  uniform_infinite (by rw [menu_range m ho hn hs]; exact hi) N b

theorem menu_beats_iff (hs : L ⊆ range (tagOrder σ)) :
    Beats (menuSamples σ V L) (menuLabel σ V L) 1 ↔ 0 ∉ L ∨ L ⊆ {0} := by
  by_cases hz : 0 ∈ L
  · have hr := menu_range m ho hn hs
    obtain ⟨x,hx⟩ := (show 0 ∈ range (menuLabel σ V L) by rwa [hr])
    have hb := (biasStatistic (orderMenu_inside σ V L)).beats_iff_constant
      (g := tagOrder σ) x (by rw [Subtype.range_coe]; exact menu_baire σ ho hz) (menu_dense m ho L)
    refine hb.trans ⟨fun h => .inr ?_,fun h y => ?_⟩
    · rintro k hk
      obtain ⟨u,rfl⟩ := (show k ∈ range (menuLabel σ V L) by rwa [hr])
      exact (h u).trans hx
    exact (show tagOrder σ y = 0 from (h.resolve_left (not_not.mpr hz)) y.property.2).trans hx.symm
  exact iff_of_true ((learnable_iff_beats _ _).mp (menu_learnable σ V hz)) (.inl hz)

theorem menu_half_iff (hs : L ⊆ range (tagOrder σ)) :
    (∃ D, EventuallyHalf (menuSamples σ V L) (menuLabel σ V L) D) ↔
      0 ∉ L ∨ ∃ a b, L ⊆ {a,b} := by
  by_cases hz : 0 ∈ L
  · have hr := menu_range m ho hn hs
    obtain ⟨x,hx⟩ := (show 0 ∈ range (menuLabel σ V L) by rwa [hr])
    have hb := (biasStatistic (orderMenu_inside σ V L)).half_iff
      (g := tagOrder σ) x (by rw [Subtype.range_coe]; exact menu_baire σ ho hz) (menu_dense m ho L)
    refine hb.trans ⟨fun ⟨a,b,h⟩ => .inr ⟨a,b,?_⟩,fun h => ?_⟩
    · intro k hk
      obtain ⟨u,rfl⟩ := (show k ∈ range (menuLabel σ V L) by rwa [hr])
      exact h u
    obtain ⟨a,b,hl⟩ := h.resolve_left (not_not.mpr hz)
    exact ⟨a,b,fun u => hl u.property.2⟩
  obtain ⟨C,h⟩ := menu_learnable σ V hz
  exact iff_of_true ⟨C,fun θ => (h θ).eventually_const_le (by norm_num)⟩ (.inl hz)

end Rati.Condensation.TwoReader.Experiment

/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.MenuCoverage
import Rati.Learning.UniformResolution
import Rati.Learning.StreamLearning

/-!
# Recovering tag orders on a stream and certifying a finite list

At most two guesses eventually include the correct order on almost
every stream. On a dense infinite menu, time-uniform confidence limits
the probability of *ever* producing any nonempty finite list, even
if the size is chosen only after seeing the observations.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Set Filter Topology Rati.Learning Rati.Learning.Classification Law

open Marginal Marginal.Arithmetic ProbDist

variable {E : Type} [Fintype E] {σ : Law E} {V : Set ℝ} {L : Set (WithTop ℕ)}

theorem menu_two (σ : Law E) (V : Set ℝ) (L : Set (WithTop ℕ)) :
    ∃ S : Reports Bool (Finset (WithTop ℕ)), (∀ n w, (S n w).card ≤ 2) ∧
      Recovers (menuSamples σ V L) (menuLabel σ V L) S :=
  (pointwise_iff_recovers _ _ (by decide : 0 < 2)).mp
    (order_exceptions σ (orderMenu_inside σ V L) id)

theorem menu_stabilizes (σ : Law E) (V : Set ℝ) (hz : 0 ∉ L) :
    ∃ D : Reports Bool (WithTop ℕ), Stabilizes (menuSamples σ V L) (menuLabel σ V L) D :=
  (learnable_iff_stabilizes _ _).mp (menu_learnable σ V hz)

variable (m : Mixed σ) (ho : IsOpen V) (hn : (V ∩ Ioo (0 : ℝ) 1).Nonempty)
include m ho hn

theorem menu_stabilizes_iff (hs : L ⊆ range (tagOrder σ)) :
    (∃ D : Reports Bool (WithTop ℕ), Stabilizes (menuSamples σ V L) (menuLabel σ V L) D) ↔
      0 ∉ L ∨ L ⊆ {0} := by
  rw [← learnable_iff_stabilizes,learnable_iff_beats]
  exact menu_beats_iff m ho hn hs

theorem menu_local_iff (hs : L ⊆ range (tagOrder σ)) (x : orderMenu σ V L) (j : ℕ) :
    LocalMenu (menuSamples σ V L) (menuLabel σ V L) (menuSamples σ V L x) j ↔
      ∃ s : Finset (WithTop ℕ), s.card ≤ j ∧ L ⊆ ↑s := by
  constructor
  · intro h
    obtain ⟨s,hc,ht⟩ := h.subset
    refine ⟨s,hc,?_⟩
    rw [← menu_range m ho hn hs]
    exact fun a ha => ht _ (menu_dense m ho L x a ha)
  rintro ⟨s,hc,ht⟩
  exact ⟨1,one_pos,s,hc,fun θ _ => ht θ.property.2⟩

theorem menu_finite_limit (hs : L ⊆ range (tagOrder σ)) (hi : L.Infinite)
    {C : Regions Bool (WithTop ℕ)} {δ : ℝ}
    (hc : Confidence (menuSamples σ V L) (menuLabel σ V L) C δ) (x : orderMenu σ V L) :
    (menuSamples σ V L x).stream.real {z | ∃ n, (C n (samplePrefix n z)).Nonempty ∧
      (C n (samplePrefix n z)).Finite} ≤ δ := by
  apply hc.finite_le
  intro j hj
  obtain ⟨s,_,hu⟩ := (menu_local_iff m ho hn hs x j).mp hj
  exact hi (s.finite_toSet.subset hu)

theorem menu_short_limit {s : Finset (WithTop ℕ)} (hs : ↑s ⊆ range (tagOrder σ))
    {C : Regions Bool (WithTop ℕ)} {δ : ℝ}
    (hc : Confidence (menuSamples σ V s) (menuLabel σ V s) C δ)
    (x : orderMenu σ V s) {j : ℕ} (hj : j < s.card) :
    ((s.card : ℝ) - j) * C.resolution (menuSamples σ V s x) j ≤ s.card * δ := by
  apply hc.resolution_le hj
  intro hl
  obtain ⟨t,ht,hu⟩ := (menu_local_iff m ho hn hs x _).mp hl
  have hst : s.card ≤ t.card := Finset.card_le_card (Finset.coe_subset.mp hu)
  omega

end Rati.Condensation.TwoReader.Experiment

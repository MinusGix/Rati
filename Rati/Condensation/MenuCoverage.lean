/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.MenuBoundary
import Rati.Learning.AbstainingGuess

/-!
# The price of requiring reliable answers

These bounds are pointwise at every allowed bias. They hold
even if the decisions at successive deadlines need not agree.
The attaining rules can give their final answer immediately.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Set Filter Topology Rati.Learning Rati.Learning.Classification Law

open Marginal Marginal.Arithmetic
variable {E : Type} [Fintype E] {σ : Law E} {V : Set ℝ} {L : Set (WithTop ℕ)}
  (m : Mixed σ) (ho : IsOpen V) (hn : (V ∩ Ioo (0 : ℝ) 1).Nonempty)
include m ho hn

theorem menu_coverage {s : Finset (WithTop ℕ)} (hs : ↑s ⊆ range (tagOrder σ))
    (hm : 1 < s.card) (x : orderMenu σ V s) (δ b : ℝ) :
    (∃ D : Procedure Bool (WithTop ℕ),
      (∀ n, Reliable (menuSamples σ V s) (menuLabel σ V s) (D n) δ) ∧
      definite D (menuSamples σ V s x) = b) ↔
        b ∈ Icc 0 (min 1 (s.card * δ / ((s.card : ℝ) - 1))) :=
  (menu_dense m ho _).coverage x (menu_range m ho hn hs).symm hm

theorem menu_infinite_coverage (hs : L ⊆ range (tagOrder σ)) (hi : L.Infinite)
    (x : orderMenu σ V L) {δ : ℝ} (hd : δ ∈ Icc (0 : ℝ) 1) (b : ℝ) :
    (∃ D : Procedure Bool (WithTop ℕ),
      (∀ n, Reliable (menuSamples σ V L) (menuLabel σ V L) (D n) δ) ∧
      definite D (menuSamples σ V L x) = b) ↔ b ∈ Icc 0 δ :=
  (menu_dense m ho _).infinite_coverage x (by rw [menu_range m ho hn hs]; exact hi) hd

/-- A promise eliminating zero can give consistency without any
exponential rate at even a single allowed bias. -/
theorem menu_slow (hs : L ⊆ range (tagOrder σ)) (hi : L.Nontrivial)
    {D : Procedure Bool (WithTop ℕ)}
    (hc : Consistent (menuSamples σ V L) (menuLabel σ V L) D)
    (x : orderMenu σ V L) {b : ℝ} (hb : b ∈ Ioo (0 : ℝ) 1) :
    ∀ᶠ n in atTop, (D n).response (menuSamples σ V L x).prob (tagOrder σ x) < 1 - b^n := by
  obtain ⟨k,hk,hne⟩ := hi.exists_ne (tagOrder σ x)
  obtain ⟨u,rfl⟩ := (show k ∈ range (menuLabel σ V L) by rw [menu_range m ho hn hs]; exact hk)
  exact (menu_dense m ho L).slow (bias_same_support _) hc x u hne.symm hb

end Rati.Condensation.TwoReader.Experiment

/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.TagLearning
import Rati.Condensation.DenseHierarchy

/-!
# Which order menus can be offered?

Restrict the allowed orders arbitrarily, then restrict the bias
to a nonempty open window. For a mixed source every achievable
order in the menu still occurs there. Non-power-of-two roots of
one half allow the entire menu, including zero and infinity.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Set Filter Topology Rati.Learning Rati.Learning.Classification Law

open Marginal Marginal.Arithmetic
variable {E : Type} [Fintype E] {σ : Law E} {V : Set ℝ} {L : Set (WithTop ℕ)}

/-- Promise a window of tag biases and an arbitrary set of orders. -/
def orderMenu (σ : Law E) (V : Set ℝ) (L : Set (WithTop ℕ)) :=
  V ∩ Ioo (0 : ℝ) 1 ∩ tagOrder σ ⁻¹' L

theorem orderMenu_inside (σ : Law E) (V : Set ℝ) (L : Set (WithTop ℕ)) :
    orderMenu σ V L ⊆ Ioo (0 : ℝ) 1 :=
  fun _ h => h.1.2

def menuSamples (σ : Law E) (V : Set ℝ) (L : Set (WithTop ℕ)) :=
  biasChannel (orderMenu_inside σ V L)

def menuLabel (σ : Law E) (V : Set ℝ) (L : Set (WithTop ℕ)) (x : orderMenu σ V L) :=
  tagOrder σ x

theorem menu_dense (m : Mixed σ) (ho : IsOpen V) (L : Set (WithTop ℕ)) :
    DenseLabels (menuSamples σ V L) (menuLabel σ V L) :=
  order_dense_labels m (orderMenu_inside σ V L) ho (L := L) rfl id

theorem menu_range (m : Mixed σ) (ho : IsOpen V)
    (hn : (V ∩ Ioo (0 : ℝ) 1).Nonempty) (hs : L ⊆ range (tagOrder σ)) :
    range (menuLabel σ V L) = L := by
  ext k
  constructor
  · rintro ⟨u,rfl⟩
    exact u.property.2
  intro hk
  obtain ⟨x,hx⟩ := hs hk
  obtain ⟨z,hz,hi,he⟩ := tagOrder_dense m hx V ho hn
  exact ⟨⟨z,⟨hz,hi⟩,show tagOrder σ z ∈ L by rwa [he]⟩,he⟩

theorem menu_learnable (σ : Law E) (V : Set ℝ) (hz : 0 ∉ L) :
    Learnable (menuSamples σ V L) (menuLabel σ V L) := by
  apply learn_order_of_draw σ (orderMenu_inside σ V L) _ id
  intro z h
  by_contra hb
  exact hz (tagOrder_zero.mpr hb ▸ show tagOrder σ z ∈ L from h.2)

theorem radical_menu {τ : Law Bool} {d : ℕ} (l : 0 < d)
    (u : ¬∃ k, d = 2 ^ k) (v : τ.p true ^ d = 1 / 2) :
    Mixed τ ∧ Function.Surjective (tagOrder τ) := by
  have h := half_draw l v
  refine ⟨((uniform_iff τ (by decide : 1 < 2)).mp h).1,fun k => ?_⟩
  induction k using WithTop.recTopCoe with
  | top =>
    have hp : (1/2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
    refine ⟨1/2,(tagOrder_fraction hp).mpr ?_⟩
    have den : HasDenominator (2 ^ 1) (toss (1/2) hp).p := by
      rintro (_|_) <;> exact ⟨1,by norm_num [toss]⟩
    obtain ⟨k,hk,hr⟩ := draw_supply_rate h (by decide) den
    exact ⟨k,hk,fun _ _ ha hb => tag_iff.mpr (hr ha hb)⟩
  | coe k =>
    cases k with
    | zero =>
      exact ⟨0,tagOrder_zero.mpr fun h0 => (lt_irrefl 0) h0.1.1⟩
    | succ r =>
      obtain ⟨x,_,hx⟩ := radical_dense l u v r isOpen_univ
        ⟨1/2,mem_univ _,by constructor <;> norm_num⟩
      exact ⟨x,tagOrder_succ.mpr hx⟩

theorem cube_menu :
    ∃ τ : Law Bool, τ.p true ^ 3 = 1 / 2 ∧ Mixed τ ∧ Function.Surjective (tagOrder τ) := by
  obtain ⟨τ,h⟩ := half_exists (d := 3) (by decide)
  refine ⟨τ,h,radical_menu (by decide) ?_ h⟩
  rintro ⟨k,e⟩
  exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow
    (show 3 ∣ 2 ^ k by rw [← e]))

end Rati.Condensation.TwoReader.Experiment

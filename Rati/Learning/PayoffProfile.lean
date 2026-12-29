/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.SimulatedActions

/-!
# A numerical representation of the essential choices

Store the differences between essential actions for each menu.
Use zero in unused coordinates. An approximation with max error
less than r suffices for regret at most 2r simultaneously across
menus. Pairwise differences are redundant but avoid a choice of
origin.
-/

noncomputable section
namespace Rati.Learning.Experiments
open Filter Set
open scoped Topology

variable {Θ B I D : Type*} [TopologicalSpace Θ] [Fintype B] [Nonempty B]
    {A : ℕ → Type*} [∀ i, Fintype (A i)] {P : Sequence Θ A} {M : Mixtures Θ}
    {u : I → Θ → B → ℝ} {F : Θ → D}

variable [Fintype I]

def gapProfile (u : I → Θ → B → ℝ) (x : Θ) (k : I × B × B) : ℝ := by
  classical
  exact if Essential (u k.1) k.2.1 ∧ Essential (u k.1) k.2.2 then
    u k.1 x k.2.1 - u k.1 x k.2.2 else 0

omit [Fintype I] [Fintype B] [Nonempty B] [TopologicalSpace Θ] in
theorem gapProfile_eq {x y : Θ} :
    gapProfile u x = gapProfile u y ↔ ∀ i a, Essential (u i) a → ∀ b, Essential (u i) b →
      u i x a - u i x b = u i y a - u i y b := by
  constructor
  · intro h i a ha b hb
    simpa only [gapProfile, ite_eq_left (And.intro ha hb)] using congrFun h (i, a, b)
  intro h
  funext k
  unfold gapProfile
  split
  · rename_i he
    exact h _ _ he.1 _ he.2
  rfl

omit [Fintype I] [Fintype B] [Nonempty B] [TopologicalSpace Θ] in
theorem fromGaps_profile (u : I → Θ → B → ℝ) : FromGaps u (gapProfile u) :=
  fun _ _ => gapProfile_eq.mpr

omit [Fintype I] [Fintype B] [Nonempty B] in
theorem continuous_gapProfile (hu : ∀ i a, Continuous (fun x => u i x a)) :
    Continuous (gapProfile u) := by
  apply continuous_pi
  intro j
  unfold gapProfile
  split
  · exact (hu _ _).sub (hu _ _)
  exact continuous_const

omit [Fintype I] [Fintype B] [Nonempty B] in
theorem affine_gapProfile (ha : ∀ i a, M.Affine (fun x => u i x a)) (k : I × B × B) :
    M.Affine (fun x => gapProfile u x k) := by
  intro x y t ht
  have he (i a) : u i (M.mix x y t) a = (1 - t) * u i x a + t * u i y a := ha i a _ _ _ ht
  simp only [gapProfile, he]
  split <;> ring

omit [Fintype I] [Fintype B] in
theorem gapProfile_mix_iff [Finite B] (hu : ∀ i a, Continuous (fun x => u i x a))
    (ha : ∀ i a, M.Affine (fun x => u i x a)) {x y : Θ} :
    gapProfile u x = gapProfile u y ↔ ∀ i, CompatibleUnderMix M (u i) x y :=
  gapProfile_eq.trans (forall_congr' fun i => (compatibleUnderMix_iff (hu i) (ha i)).symm)

variable [Nonempty Θ]

theorem gapProfile_decoder (hu : ∀ i a, Continuous (fun x => u i x a))
    (ha : ∀ i a, M.Affine (fun x => u i x a)) (i : I) :
    ∃ d : (I × B × B → ℝ) → B, ∀ x z r, 0 < r → dist z (gapProfile u x) < r →
      actionRegret (u i) x (d z) ≤ 2 * r := by
  classical
  obtain ⟨a, ha', _⟩ := essential_optimal (hu i) (ha i) (Classical.arbitrary Θ)
  let s := Finset.univ.filter (Essential (u i))
  have hm (b) : b ∈ s ↔ Essential (u i) b := by simp [s]
  have hn : s.Nonempty := ⟨a, (hm a).mpr ha'⟩
  choose d hd hmax using fun z : I × B × B → ℝ => s.exists_max_image (fun b => z (i,b,a)) hn
  refine ⟨d, fun x z r hr he => ?_⟩
  obtain ⟨b, hb, ho⟩ := essential_optimal (hu i) (ha i) x
  have h (c) (hc : Essential (u i) c) :
      |z (i,c,a) - (u i x c - u i x a)| < r := by
    have e := (dist_pi_lt_iff hr).mp he (i,c,a)
    simpa only [Real.dist_eq, gapProfile, ite_eq_left (And.intro hc ha')] using e
  have e := hmax z b ((hm b).mpr hb)
  have hh := actionRegret_zero.mpr ho
  unfold actionRegret at hh ⊢
  linarith only [hh, e, (abs_lt.mp (h b hb)).1,
    (abs_lt.mp (h (d z) ((hm _).mp (hd z)))).2]

end Rati.Learning.Experiments

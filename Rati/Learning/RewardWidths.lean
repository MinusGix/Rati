/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.RewardRectangle

/-!
# Effective weights for decisions through a bit

Two actions give opposite differences in the two projected
states. The nonnegative magnitudes of such differences are the
admissible weights. The rectangle lemma lifts every test in
this budget to the original states without extra actions.
-/

noncomputable section
namespace Rati.Learning.Channel.Intermediate
open Set Rati.Math

variable {X A : Type*} [Fintype X] (C : Channel X Bool ℝ)
    {W : Set (X → ℝ)}

/-- The coordinate differences between two projected actions,
each taken in the direction of its own preferred action. -/
def widths (u : X → Bool → ℝ) (i : Bool) :=
  reduce C u i i - reduce C u i (!i)

def weights (C : Channel X Bool ℝ) (W : Set (X → ℝ)) :=
  widths C '' tests W ∩ Ici 0

theorem nonneg (v : Bool → ℝ) (b : v ∈ weights C W) (i : Bool) : 0 ≤ v i := b.2 i

theorem convex (c : Convex ℝ W) : Convex ℝ (weights C W) := by
  refine Convex.inter ?_ (convex_Ici _)
  rintro _ ⟨u,h,rfl⟩ _ ⟨v,g,rfl⟩ a b x y e
  refine ⟨_,convex_tests_set c h g x y e,?_⟩
  funext i
  simp only [widths,reduce,project,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,
    Finset.sum_add_distrib,Finset.mul_sum,mul_sub,mul_left_comm (C _ _)]
  ring

theorem compact {X : Type} [Fintype X] (C : Channel X Bool ℝ) {W : Set (X → ℝ)}
    (p : ∀ w ∈ W, ∀ x, 0 ≤ w x) (k : IsCompact W) : IsCompact (weights C W) :=
  ((compact_tests (A := Bool) p k).image (f := widths C)
    (by unfold widths reduce project; fun_prop)).inter_right isClosed_Ici

theorem zero_mem (p : ∀ w ∈ W, ∀ x, 0 ≤ w x) (e : W.Nonempty) :
    (0 : Bool → ℝ) ∈ weights C W := by
  obtain ⟨w,b⟩ := e
  exact ⟨⟨fun _ _ => 0,⟨w,b,fun x _ => ⟨le_rfl,p w b x⟩⟩,by ext; simp [widths,reduce]⟩,
    mem_Ici.mpr le_rfl⟩

/-- Lift a complete table. The added constants are the same
for every action, and work for every downstream channel. -/
theorem lift {v : Bool → A → ℝ} (f : v ∈ tests (weights C W)) :
    ∃ u ∈ tests W, ∃ d : Bool → ℝ, ∀ i a, reduce C u i a = d i + v i a := by
  obtain ⟨_,⟨⟨t,⟨w,g,h⟩,rfl⟩,_⟩,b⟩ := f
  let z (i) := project C (fun x => t x i)
  have a (i) : z i ∈ project C '' Icc 0 w :=
    ⟨fun x => t x i,⟨fun x => (h x i).1,fun x => (h x i).2⟩,rfl⟩
  have e : (0 : X → ℝ) ≤ w := fun x => (h x false).1.trans (h x false).2
  have l (i) : project C 0 ≤ z i := project_mono C fun x => (h x i).1
  have r (i) : z i ≤ project C w := project_mono C fun x => (h x i).2
  let d (i : Bool) := z (!i) i
  have j (i s) : d i + v i s ∈ Icc (z (!i) i) (z i i) :=
    ⟨le_add_of_nonneg_right (b i s).1,by
      have q : v i s ≤ z i i - d i := (b i s).2
      linarith only [q]⟩
  have m (s) : (fun i => d i + v i s) ∈ project C '' Icc 0 w :=
    rectangle (convex_project C w) ⟨0,⟨le_rfl,e⟩,rfl⟩ ⟨w,⟨e,le_rfl⟩,rfl⟩
      (a false) (a true) (l false) (r true) (j false s) (j true s)
      (l true false) (r false false)
  choose u k q using m
  exact ⟨fun x s => u s x,⟨w,g,fun x s => ⟨(k s).1 x,(k s).2 x⟩⟩,d,
    fun i s => congrFun (q s) i⟩

end Rati.Learning.Channel.Intermediate

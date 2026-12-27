/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractivePathRules

/-!
# Bounds for every prefix at a prescribed price
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive
open Real Set Priority Local Parallel Dialogue TwoReader

variable {I J S : Type} [Fintype I] [Fintype J] [Finite S] {n : Noise}
  {x : Axis I} {y : Axis J} {s : I × J → S} {u : I → Bool} {v : J → Bool} {r : ℝ}

/-- A message whose every label has mass at most one half costs
at least as much as revealing a full bit on the remaining rows. -/
theorem Reads.full {B : Type} [Finite B] {f : J → B} (m : Reads s u f)
    (n : Noise) (a : width x u ≤ 1) (low : ∀ z, y.marginal.mass f z ≤ 1 / 2) :
    Priority.left n.p (width x u) 1 ≤ Axis.cost n x y s := by
  let _ := Fintype.ofFinite B
  let k := fun i => (conditional n y i).H f
  have o (i : Bool) : binEntropy n.p ≤ k i := by
    unfold k
    rw [row_eq]
    exact row_floor n y f low i
  have g := account n x y (s := s) (u := u) (a := u) le_rfl a k (fun _ => 0)
    (fun i z => Law.H_mono _ (m i z)) (fun i _ => Law.H_nonneg _ _)
    (add_le_add (o false) (o true)) o (γ := 0) (fun i => by simpa using o (!i))
  rw [bit_reply]
  linarith only [g,cost_fst n x y s]

/-- At prices below both the equal-width and full-reply costs,
a branch survives with each excluded width less than r. -/
theorem inside (i : r ∈ Ioc (0 : ℝ) 1) (a : Axis.cost n x y s < Priority.left n.p r r)
    (b : Axis.cost n x y s < Priority.left n.p r 1) :
    Keeps x y s (fun u v => u < r ∧ v < r) where
  small h := ⟨h.1.le.trans i.2,h.2.le.trans i.2⟩
  popular := by
    intro u v h z B inst f l e m
    by_contra! low
    have k := m.full n (z.2.le.trans i.2) low
    rw [Axis.cost_swap] at k
    exact b.not_ge ((left_anti n z.2.le (right_mem_Icc.mpr zero_le_one)).trans k)
  extend := by
    intro u v w h z m k l j
    have e := j.lower n (z.2.le.trans i.2) k
    rw [Axis.cost_swap] at e
    refine ⟨?_,z.2⟩
    by_contra! q
    have g := left_anti n z.2.le (show width x w ∈ Icc (0 : ℝ) 1 from
      ⟨width_nonneg x w,k⟩)
    rcases k.eq_or_lt with t|lt
    · rw [t] at g e
      exact b.not_ge (g.trans e)
    rcases q.eq_or_lt with t|t
    · rw [← t] at g e
      exact a.not_ge (g.trans e)
    exact (lt_min a b).not_ge ((left_between n i.2 i.1.le t lt).le.trans
      (g.trans e))

theorem window {d : ℕ} (i : r ∈ Ioc (0 : ℝ) 1)
    (a : Axis.cost n x y s < Priority.left n.p r r)
    (b : Axis.cost n x y s < Priority.left n.p r 1) (h : Transcript d s) :
    Reaches x y s s (fun u v => u < r ∧ v < r) := by
  refine reaches ⟨i.1,i.1⟩ (inside i a b) ?_ h fun _ _ z => z
  have e : flip (fun u v => u < r ∧ v < r) = (fun u v => u < r ∧ v < r) := by
    funext u v
    exact propext and_comm
  rw [e]
  exact inside (n := n) i (by rwa [Axis.cost_swap]) (by rwa [Axis.cost_swap])

end Rati.Condensation.NoisyParity.Masks.Interactive

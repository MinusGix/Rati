/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlAlphabet

/-!
# When does a product of effects descend to physical states?

Without full reset capabilities, agreeing at one state need not mean that
the two individual parts agree there. Under common reachability, preserving
these equalities is necessary and sufficient for a maximum-time product to
arise from a physical decomposition. A generating start suffices for the test.
-/

@[expose] public section

namespace Rati.Physics.Embedded.Plant

open EditFactors.Cost

variable {S O A : Type} {P : Plant S O A} {L R : Set P.Effect}

/-- Equality at this start is preserved when projecting either part. -/
def SeparatesAt (d : Direct L R) (s : S) : Prop :=
  ∀ f g : P.Effect, f.act s = g.act s →
    (d.fst f).act s = (d.fst g).act s ∧ (d.snd f).act s = (d.snd g).act s

theorem SeparatesAt.combine {d : Direct L R} {s : S} (h : SeparatesAt d s)
    {f g u v : P.Effect} (first : f.act s = u.act s) (second : g.act s = v.act s) :
    (d.combine f g).act s = (d.combine u v).act s := by
  have mid : (d.combine f g).act s = (d.combine u g).act s := by
    simp only [Direct.combine, Effect.mul_act, (h f u first).1]
  rw [mid, Direct.combine, Direct.combine, d.commute _ (d.fst_mem u) _ (d.snd_mem g),
    d.commute _ (d.fst_mem u) _ (d.snd_mem v), Effect.mul_act, Effect.mul_act, (h g v second).2]

/-- A single initial state suffices if all others are reachable from it. -/
theorem SeparatesAt.reachable {d : Direct L R} {s : S} (h : SeparatesAt d s)
    (k : P.Effect) : SeparatesAt d (k.act s) := by
  intro f g eq
  have first := h.combine (f := k * f) (u := k * g) (g := k * 1) (v := k * 1) eq rfl
  have second := h.combine (f := k * 1) (u := k * 1) (g := k * f) (v := k * g) rfl eq
  rw [Direct.combine_mul, Direct.combine_mul, Direct.combine_self] at first second
  have one := d.parts d.unitL d.unitR
  rw [one_mul] at one
  simp only [Direct.combine, one.1, one.2, one_mul, mul_one, Effect.mul_act] at first second
  exact ⟨first, second⟩

/-- Mixing two effects of a genuine physical decomposition just splices
their resulting states. -/
theorem Decomposition.combine_action (d : P.Decomposition) (k : Direct L R)
    (l : d.first = L) (r : d.flip.first = R) (f g : P.Effect) (s : S) :
    (k.combine f g).act s = d.pick (f.act s) (g.act s) := by
  have left (x) : k.fst x ∈ d.first := l.symm ▸ k.fst_mem x
  have right (x) : k.snd x ∈ d.flip.first := r.symm ▸ k.snd_mem x
  apply d.reconstruct
  · have fromFirst : d.left (f.act s) ((k.fst f).act s) := by
      have h : d.left ((k.fst f * k.snd f).act s) ((k.fst f).act s) := right f _
      rwa [k.pair] at h
    exact d.left.trans (right g _) (d.left.symm fromFirst)
  · have swap (x y) : k.combine x y = k.snd y * k.fst x :=
      k.commute _ (k.fst_mem x) _ (k.snd_mem y)
    have fromSecond : d.flip.left (g.act s) ((k.snd g).act s) := by
      have eq := swap g g
      rw [Direct.combine_self] at eq
      have h : d.flip.left ((k.snd g * k.fst g).act s) ((k.snd g).act s) := left g _
      rwa [← eq] at h
    rw [swap]
    exact d.flip.left.trans (left f _) (d.flip.left.symm fromSecond)

theorem Decomposition.separatesAt (d : P.Decomposition) (k : Direct L R)
    (l : d.first = L) (r : d.flip.first = R) (s : S) : SeparatesAt k s := by
  intro f g same
  have first := d.combine_action k l r f 1 s
  have second := d.combine_action k l r 1 f s
  rw [same, ← d.combine_action k l r] at first second
  have one := k.parts k.unitL k.unitR
  rw [one_mul] at one
  simp only [Direct.combine, one.1, one.2, one_mul, mul_one] at first second
  exact ⟨first, second⟩

namespace CommonStart

variable (reach : P.CommonStart) (k : P.cost.MaxSplit L R)

theorem pair (reach : P.CommonStart) (x y : S) :
    ∃ (s : S) (f g : P.Effect), f.act s = x ∧ g.act s = y := by
  obtain ⟨s, _, p, q, hp, hq⟩ := reach x y
  exact ⟨s, Effect.ofPlan P p, Effect.ofPlan P q, hp, hq⟩

include reach in
private theorem selection (sep : ∀ s, SeparatesAt k.toDirect s) :
    ∃ pick : S → S → S, ∀ (f g : P.Effect) (s : S),
      (k.toDirect.combine f g).act s = pick (f.act s) (g.act s) := by
  choose root a b ha hb using reach.pair
  refine ⟨fun x y => (k.toDirect.combine (a x y) (b x y)).act (root x y), ?_⟩
  intro f g s
  let x := f.act s
  let y := g.act s
  obtain ⟨w, u, v, hu, hv⟩ := reach.pair s (root x y)
  have left : (u * f).act w = (v * a x y).act w := by
    rw [Effect.mul_act, Effect.mul_act, hu, hv, ha]
  have right : (u * g).act w = (v * b x y).act w := by
    rw [Effect.mul_act, Effect.mul_act, hu, hv, hb]
  have eq := (sep w).combine left right
  rw [Direct.combine_mul, Direct.combine_mul, Direct.combine_self, Direct.combine_self,
    Effect.mul_act, Effect.mul_act, hu, hv] at eq
  exact eq

include reach in
/-- An intrinsic test that does not quantify over candidate state factors. -/
theorem representable_iff (wait : P.Implements 1 id) :
    (∃! d : P.Decomposition, d.first = L ∧ d.flip.first = R) ↔
      ∀ s, SeparatesAt k.toDirect s := by
  refine ⟨fun ⟨d, ⟨l, r⟩, _⟩ => d.separatesAt k.toDirect l r, fun sep => ?_⟩
  obtain ⟨pick, act⟩ := reach.selection k sep
  have diagonal (x : S) : pick x x = x := by
    simpa only [Direct.combine_self, Effect.one_act] using (act 1 1 x).symm
  have rectangle (x y z w : S) : pick (pick x y) (pick z w) = pick x w := by
    obtain ⟨s, f, g, rfl, rfl⟩ := reach.pair x y
    obtain ⟨t, u, v, rfl, rfl⟩ := reach.pair z w
    obtain ⟨m, a, b, rfl, rfl⟩ := reach.pair s t
    change pick (pick ((a * f).act m) ((a * g).act m))
      (pick ((b * u).act m) ((b * v).act m)) = pick ((a * f).act m) ((b * v).act m)
    simp only [← act, Direct.combine_combine]
  let d : P.Decomposition := {
    pick
    diag := diagonal
    rect := rectangle
    preserve := by
      intro n f ok x y
      let z : P.Effect := ⟨f, n, ok⟩
      obtain ⟨s, u, v, rfl, rfl⟩ := reach.pair x y
      have eq := act (u * z) (v * z) s
      rw [Direct.combine_mul, Direct.combine_self, Effect.mul_act, act] at eq
      exact eq
    merge := by
      intro n f g a b
      let u : P.Effect := ⟨f, n, a⟩
      let v : P.Effect := ⟨g, n, b⟩
      have le : (k.toDirect.combine u v).duration ≤ n :=
        (k.combine_le u v).trans (max_le (u.least a) (v.least b))
      have valid := ((k.toDirect.combine u v).by_deadline wait n).mpr le
      rwa [funext (act u v)] at valid }
  refine ⟨d, ⟨?_, ?_⟩, fun e he => ?_⟩
  · ext x
    rw [Decomposition.mem_first, ← k.toDirect.combine_one]
    exact ⟨fun eq => Effect.ext fun s => (act x 1 s).trans (eq s),
      fun eq s => (act x 1 s).symm.trans (congrArg (fun f => f.act s) eq)⟩
  · ext x
    rw [Decomposition.mem_first, ← k.toDirect.one_combine]
    exact ⟨fun eq => Effect.ext fun s => (act 1 x s).trans (eq s),
      fun eq s => (act 1 x s).symm.trans (congrArg (fun f => f.act s) eq)⟩
  · apply Decomposition.ext
    intro x y
    obtain ⟨s, f, g, rfl, rfl⟩ := reach.pair x y
    exact (e.combine_action k.toDirect he.1 he.2 f g s).symm.trans (act f g s)

end CommonStart

/-- It suffices to check one generating start, even for an infinite system. -/
theorem representable_at_root (wait : P.Implements 1 id) (k : P.cost.MaxSplit L R)
    (s : S) (root : ∀ t, ∃ f : P.Effect, f.act s = t) :
    (∃! d : P.Decomposition, d.first = L ∧ d.flip.first = R) ↔ SeparatesAt k.toDirect s := by
  have reach : P.CommonStart := by
    intro x y
    obtain ⟨f, rfl⟩ := root x
    obtain ⟨g, rfl⟩ := root y
    let n := max f.duration g.duration
    obtain ⟨p, a⟩ := (f.by_deadline wait n).mpr (le_max_left _ _)
    obtain ⟨q, b⟩ := (g.by_deadline wait n).mpr (le_max_right _ _)
    exact ⟨s, n, p, q, congrFun a s, congrFun b s⟩
  rw [reach.representable_iff k wait]
  refine ⟨fun all => all s, fun localTest t => ?_⟩
  obtain ⟨f, rfl⟩ := root t
  exact localTest.reachable f

end Rati.Physics.Embedded.Plant

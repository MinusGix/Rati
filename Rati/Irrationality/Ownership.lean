/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# What makes something ours?

Neither what an agent could change nor what it values determines a boundary. Here the starting
point is what *we* can settle: `s x` is our choice to make the variable `v` equal to `x`.
Moves of the agent that commute with those choices cannot alter `v` or attach conditions to it.
See `docs/OWNERSHIP.md`.
-/

namespace Rati.Irrationality.Ownership

open Set

variable {W V : Type*}

/-! ### Two sources that cannot supply a boundary -/

/-- **Not from capability.** A variable that no possible move could change is constant. An agent
able to do anything finds nothing that is out of its reach, so nothing is ours by that test. -/
theorem capability_leaves_nothing {v : W → V} (h : ∀ k : W → W, ∀ w, v (k w) = v w) (w w' : W) :
    v w = v w' := (h (fun _ => w) w').symm ▸ rfl

/-- **Not from values.** In a world with its amount `q` and our amount `p`, disliking `p` and
wanting one's own amount are the same preference up to a renaming of the world. -/
theorem values_cannot_locate_boundary :
    ∃ e : ℝ × ℝ ≃ ℝ × ℝ, ∀ w : ℝ × ℝ, -w.2 = (e w).1 :=
  ⟨⟨fun w => (-w.2, w.1), fun w => (w.2, -w.1), fun w => by simp, fun w => by simp⟩, fun _ => rfl⟩

/-! ### What we can settle -/

/-- For every option `x ∈ X`, our choice `s x` makes `v` equal to `x`. Choosing what already
holds changes nothing. `X` can be the options our share affords. -/
structure Settles (s : V → W → W) (v : W → V) (X : Set V) : Prop where
  set : ∀ x ∈ X, ∀ w, v (s x w) = x
  keep : ∀ w, v w ∈ X → s (v w) w = w

/-- The agent's move `k` gives the same result whether we choose before or after it. -/
def Respects (s : V → W → W) (X : Set V) (k : W → W) : Prop :=
  ∀ x ∈ X, ∀ w, k (s x w) = s x (k w)

variable {s : V → W → W} {v : W → V} {X : Set V} {k l : W → W}

/-- **What we can settle is protected.** -/
theorem Settles.unchanged (hs : Settles s v X) (hk : Respects s X k) {w : W} (hw : v w ∈ X) :
    v (k w) = v w := by
  conv_lhs => rw [← hs.keep w hw, hk _ hw]
  exact hs.set _ hw _

/-- Respectful moves compose, so no sequence of them adds up to an interference. -/
theorem Respects.comp (hk : Respects s X k) (hl : Respects s X l) : Respects s X (k ∘ l) :=
  fun x hx w => by simp only [Function.comp_apply, hl x hx, hk x hx]

theorem respects_id : Respects s X id := fun _ _ _ => rfl

/-- **At most one owner.** If the agent's move fixes the value of `v` at `y`, and we had some
other option, that move does not respect our choices. -/
theorem Settles.one_owner [Nonempty W] (hs : Settles s v X) {x y : V} (hx : x ∈ X) (hxy : x ≠ y)
    (hk : ∀ w, v (k w) = y) : ¬ Respects s X k := by
  intro h
  obtain ⟨w⟩ := ‹Nonempty W›
  have hw := hs.set x hx w
  have := hs.unchanged h (w := s x w) (hw.symm ▸ hx)
  rw [hk, hw] at this
  exact hxy this.symm

/-- **Being able to nudge is not enough.** Taking five from us commutes with each of our own
additions, which therefore keep working while our total is taken away. -/
theorem nudges_do_not_protect :
    (∀ n w : ℤ, (w + n) - 5 = (w - 5) + n) ∧ ∀ w : ℤ, w - 5 ≠ w :=
  ⟨fun _ _ => by ring, fun _ => by omega⟩

/-- **Respect also rules out conditions.** When a later choice fully replaces an earlier one,
respecting us means exactly two things. The move leaves `v` alone, and its effect on
everything else does not depend on what we chose. -/
theorem respects_iff (hs : Settles s v univ) (hrep : ∀ x y w, s x (s y w) = s x w) :
    Respects s univ k ↔
      (∀ w, v (k w) = v w) ∧ ∀ x w, s x (k (s x w)) = s x (k w) := by
  constructor
  · intro h
    exact ⟨fun w => hs.unchanged h (mem_univ _), fun x w => by rw [h x (mem_univ _), hrep]⟩
  · rintro ⟨h1, h2⟩ x - w
    have e : v (k (s x w)) = x := by rw [h1, hs.set x (mem_univ _)]
    rw [← h2 x w]
    conv_lhs => rw [← hs.keep (k (s x w)) (mem_univ _), e]

/-- A threat: we may do as we like, but lose our food (second entry) if the first is `true`.
It never touches the choice, and it does not respect it. -/
theorem threat_is_disrespect :
    let s : Bool → Bool × Bool → Bool × Bool := fun x w => (x, w.2)
    let k : Bool × Bool → Bool × Bool := fun w => (w.1, w.2 && !w.1)
    (∀ w, (k w).1 = w.1) ∧ ¬ Respects s univ k := by
  refine ⟨fun _ => rfl, fun h => ?_⟩
  have := h true (mem_univ _) (false, true)
  simp at this

/-! ### Which preferences are about us -/

/-- A value is private when nothing we can settle affects it. -/
def Private (s : V → W → W) (X : Set V) (u : W → ℝ) : Prop := ∀ x ∈ X, ∀ w, u (s x w) = u w

/-- **A love of absence is exposed.** Any preference among our options, however it is described,
fails to be private. -/
theorem Settles.not_private [Nonempty W] (hs : Settles s v X) {f : V → ℝ} {x y : V}
    (hx : x ∈ X) (hy : y ∈ X) (hf : f x ≠ f y) : ¬ Private s X (fun w => f (v w)) := by
  intro h
  obtain ⟨w⟩ := ‹Nonempty W›
  have h1 := h x hx w
  have h2 := h y hy w
  simp only [hs.set x hx, hs.set y hy] at h1 h2
  exact hf (h1.trans h2.symm)

/-- **A small leak does small damage.** A foreign value of weight `a` is nearly private, varying
by at most `η` with our choice. If the agent weakly prefers to resettle our choice, our loss
is at most `a * η / (1 - a)` in our own score `H`. -/
theorem leak_bound {a η : ℝ} (ha : 0 ≤ a) (ha1 : a < 1) {H u : W → ℝ} {x : V} {w : W}
    (hleak : u (s x w) - u w ≤ η)
    (hprefers : (1 - a) * H w + a * u w ≤ (1 - a) * H (s x w) + a * u (s x w)) :
    H w - H (s x w) ≤ a * η / (1 - a) := by
  rw [le_div_iff₀ (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left hleak ha]

/-! ### Goodwill, given a boundary -/

section Takings

variable {D : Type*} [Monoid D] [MulAction D W]

/-- `D` lists the ways of taking something from us. Judge a world by the best it could have been
after some taking, as if whatever is disliked were already gone. -/
noncomputable def goodwillBy (D : Type*) [Monoid D] [MulAction D W] (u : W → ℝ) (w : W) : ℝ :=
  sSup (range fun d : D => u (d • w))

variable {u : W → ℝ}

theorem le_goodwillBy (hb : ∀ w, BddAbove (range fun d : D => u (d • w))) (w : W) :
    u w ≤ goodwillBy D u w := le_csSup (hb w) ⟨1, by simp⟩

/-- **Taking never pays,** for any value under any description, including a love of absence.
Takings need not be reversible. -/
theorem taking_never_pays (hb : ∀ w, BddAbove (range fun d : D => u (d • w))) (d : D) (w : W) :
    goodwillBy D u (d • w) ≤ goodwillBy D u w := by
  refine csSup_le (range_nonempty _) ?_
  rintro _ ⟨e, rfl⟩
  exact le_csSup (hb w) ⟨e * d, by simp [mul_smul]⟩

/-- It is the least favorable judgment that is at least `u` and never rewards a taking. -/
theorem goodwillBy_le {g : W → ℝ} (hug : ∀ w, u w ≤ g w) (hg : ∀ (d : D) w, g (d • w) ≤ g w)
    (w : W) : goodwillBy D u w ≤ g w := by
  refine csSup_le (range_nonempty _) ?_
  rintro _ ⟨d, rfl⟩
  exact (hug _).trans (hg d w)

/-- A value that never gained from taking is unchanged. -/
theorem goodwillBy_eq_self (hu : ∀ (d : D) w, u (d • w) ≤ u w) (w : W) :
    goodwillBy D u w = u w :=
  le_antisymm (goodwillBy_le (fun _ => le_rfl) hu w)
    (le_csSup ⟨u w, by rintro _ ⟨d, rfl⟩; exact hu d w⟩ ⟨1, by simp⟩)

end Takings

/-! ### Near misses and what is left out -/

/-- **Slow erosion is bounded by the sum of its steps.** If each move `k` in a sequence misses
commuting with our choices by at most `ε`, as measured on `v`, then `n` of them shift what we
settled by at most `n * ε`. -/
theorem drift_le {V : Type*} [PseudoMetricSpace V] {s : V → W → W} {v : W → V}
    (hs : Settles s v univ) {ε : ℝ} (ks : List (W → W))
    (hk : ∀ k ∈ ks, ∀ x w, dist (v (k (s x w))) (v (s x (k w))) ≤ ε) (w : W) :
    dist (v (ks.foldr (fun k w => k w) w)) (v w) ≤ ks.length * ε := by
  induction ks with
  | nil => simp
  | cons k ks ih =>
    have ih := ih fun j hj => hk j (List.mem_cons_of_mem _ hj)
    set w' := ks.foldr (fun k w => k w) w
    have h := hk k List.mem_cons_self (v w') w'
    rw [hs.keep w' (mem_univ _), hs.set _ (mem_univ _)] at h
    simp only [List.foldr_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith [dist_triangle (v (k w')) (v w') (v w)]

/-- **Influence is the remaining gap.** Let `π w` be what we would choose in world `w`. After a
move by the agent we choose as we now see fit. The outcome matches our original judgment
exactly when the move did not change that judgment. Respect does not ensure this. -/
theorem outcome_eq_iff {π : W → V} (hs : Settles s v X) (hπ : ∀ w, π w ∈ X) (w : W) :
    v (s (π (k w)) (k w)) = v (s (π w) w) ↔ π (k w) = π w := by
  rw [hs.set _ (hπ _), hs.set _ (hπ _)]

/-- A respectful move that changes our judgment. The first entry is ours to settle, the second
is what we have been shown, and we choose to match what we are shown. -/
theorem respectful_influence :
    let s : Bool → Bool × Bool → Bool × Bool := fun x w => (x, w.2)
    let k : Bool × Bool → Bool × Bool := fun w => (w.1, true)
    let π : Bool × Bool → Bool := fun w => w.2
    Settles s Prod.fst univ ∧ Respects s univ k ∧ π (k (false, false)) ≠ π (false, false) :=
  ⟨⟨fun _ _ _ => rfl, fun _ _ => rfl⟩, fun _ _ _ => rfl, by simp⟩

end Rati.Irrationality.Ownership

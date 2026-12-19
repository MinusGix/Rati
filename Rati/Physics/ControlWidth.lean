/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Fintype.Option
import Mathlib.Logic.Equiv.Basic

/-!
# Rigidity of independent choices with a shared register

Suppose a table of outputs can use at most m distinct values. At each
row we may try a different rectangular decomposition of the output type.
If there are more than m rows and more than m possible outputs, and m ≥ 2,
the only such splices preserving the bound are the two global projections.
-/

@[expose] public section

namespace Rati.Physics.ControlFactors

variable {X T M : Type}

/-- All outputs fit through a common alphabet of messages. -/
def Width (M : Type) (f : T → X) : Prop := Nonempty (Set.range f ↪ M)

theorem Width.of_factors {U Y : Type} {f : T → X} {g : U → Y} (w : Width M g)
    (p : T → U) (h : Function.FactorsThrough f (g ∘ p)) : Width M f := by
  obtain ⟨e⟩ := w
  choose rep hit using fun x : Set.range f => x.property
  refine ⟨(⟨fun x => Set.rangeFactorization g (p (rep x)), ?_⟩ :
    Set.range f ↪ Set.range g).trans e⟩
  intro x y eq
  exact Subtype.ext ((hit x).symm.trans ((h (congrArg Subtype.val eq)).trans (hit y)))

theorem Width.of_cover {f : T → X} (g : M → X) (cover : ∀ i, ∃ m, g m = f i) :
    Width M f := by
  choose p eq using cover
  refine Width.of_factors (g := id) ⟨Function.Embedding.subtype _⟩ p ?_
  intro i j same
  exact (eq i).symm.trans ((congrArg g same).trans (eq j))

theorem Width.collision [Finite M] {f : T → X} (w : Width M f) (s : Option M → T) :
    ¬ Function.Injective (f ∘ s) := by
  let _ := Fintype.ofFinite M
  obtain ⟨e⟩ := w
  intro inj
  have small := Fintype.card_le_of_injective (fun i => e (Set.rangeFactorization f (s i)))
    (fun i j eq => inj (congrArg Subtype.val (e.injective eq)))
  rw [Fintype.card_option] at small
  exact Nat.not_succ_le_self _ small

namespace Width

private theorem two {K : Type} (space : Nonempty (K ↪ X)) {i j : K} (ne : i ≠ j)
    {x y : X} (diff : x ≠ y) : ∃ e : K ↪ X, e i = x ∧ e j = y := by
  classical
  obtain ⟨p⟩ := space
  let q := p.trans (Equiv.swap (p i) x).toEmbedding
  have qi : q i = x := Equiv.swap_apply_left _ _
  refine ⟨q.trans (Equiv.swap (q j) y).toEmbedding, ?_, Equiv.swap_apply_left _ _⟩
  change Equiv.swap (q j) y (q i) = x
  rw [Equiv.swap_apply_of_ne_of_ne (q.injective.ne ne) (qi ▸ diff : q i ≠ y), qi]

private theorem three {K : Type} (space : Nonempty (K ↪ X))
    {i j k : K} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    {x y z : X} (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    ∃ e : K ↪ X, e i = x ∧ e j = y ∧ e k = z := by
  classical
  obtain ⟨q, qi, qj⟩ := two space ij xy
  refine ⟨q.trans (Equiv.swap (q k) z).toEmbedding, ?_, ?_, Equiv.swap_apply_left _ _⟩
  · change Equiv.swap (q k) z (q i) = x
    rw [Equiv.swap_apply_of_ne_of_ne (q.injective.ne ik) (qi ▸ xz : q i ≠ z), qi]
  · change Equiv.swap (q k) z (q j) = y
    rw [Equiv.swap_apply_of_ne_of_ne (q.injective.ne jk) (qj ▸ yz : q j ≠ z), qj]

/-- Splice each row in place while respecting the shared bound. -/
def Preserves (M : Type) (d : T → X → X → X) : Prop :=
  ∀ f g, Width M f → Width M g → Width M (fun t => d t (f t) (g t))

variable {d : T → X → X → X}

private theorem test [Finite M] (ok : Preserves M d) (s : Option M ↪ T)
    (f g : Option M → X) (hf : ∃ m, f (some m) = f none) (hg : ∃ m, g (some m) = g none) :
    ¬ Function.Injective (fun k => d (s k) (f k) (g k)) := by
  let route := Function.invFun s
  have can (u : Option M → X) (hit : ∃ m, u (some m) = u none) : Width M (u ∘ route) := by
    apply Width.of_cover (fun m => u (some m))
    intro t
    simp only [Function.comp_apply]
    cases route t with
    | none => exact hit
    | some m => exact ⟨m, rfl⟩
  have no := (ok _ _ (can f hf) (can g hg)).collision s
  simpa only [Function.comp_def, route, Function.leftInverse_invFun s.injective _] using no

variable [Finite M] (ok : Preserves M d) (diag : ∀ t x, d t x x = x)
  (rows : Nonempty (Option M ↪ T)) (values : Nonempty (Option M ↪ X))

include ok diag rows values in
/-- The same pair at two rows must always give the same answer. Otherwise
fill the remaining positions with new values shared by both inputs. -/
theorem Preserves.uniform [Nonempty M] (i j : T) (x y : X) :
    d i x y = d j x y := by
  classical
  by_contra diff
  obtain ⟨m⟩ := ‹Nonempty M›
  -- For this argument we need the two rows to extend to a full test.
  have ne : i ≠ j := fun eq => diff (by rw [eq])
  obtain ⟨s, si, sj⟩ := two rows (show none ≠ some m by simp) ne
  obtain ⟨e, ei, ej⟩ := two values (show none ≠ some m by simp) diff
  let fill (z : X) (k : Option M) := if k = none ∨ k = some m then z else e k
  apply test ok s (fill x) (fill y) ⟨m, by simp [fill]⟩ ⟨m, by simp [fill]⟩
  suffices (fun k => d (s k) (fill x k) (fill y k)) = e from this ▸ e.injective
  funext k
  by_cases a : k = none
  · simp [fill, a, si, ei]
  by_cases b : k = some m
  · simp [fill, b, sj, ej]
  simp [fill, a, b, diag]

include ok diag rows values in
/-- Creating a third value from two old ones would take m distinct
entries to m+1. Use two slots to keep both originals in the result. -/
theorem Preserves.conservative [Nontrivial M] (i : T) (x y : X) :
    d i x y = x ∨ d i x y = y := by
  by_contra! bad
  have xy : x ≠ y := by
    rintro rfl
    exact bad.1 (diag i x)
  obtain ⟨a, b, ne⟩ := exists_pair_ne M
  obtain ⟨e, e0, ea, eb⟩ := three values (show none ≠ some a by simp)
    (show none ≠ some b by simp) (by simpa using ne : some a ≠ some b) bad.1 bad.2 xy
  obtain ⟨s⟩ := rows
  let fill (z : X) : Option M → X
    | none => z
    | some m => e (some m)
  apply test ok s (fill x) (fill y) ⟨a, ea⟩ ⟨b, eb⟩
  suffices (fun k => d (s k) (fill x k) (fill y k)) = e from this ▸ e.injective
  funext k
  cases k with
  | none => exact (ok.uniform diag ⟨s⟩ values (s none) i x y).trans e0.symm
  | some m => exact diag _ _

include ok diag rows values in
/-- No nontrivial independent product of output tables survives a binding
shared bound. The output set and the row set may themselves be infinite. -/
theorem Preserves.projection [Nontrivial M]
    (rect : ∀ t x y z w, d t (d t x y) (d t z w) = d t x w) :
    (∀ t x y, d t x y = x) ∨ ∀ t x y, d t x y = y := by
  by_contra! bad
  obtain ⟨⟨i, x, y, xy⟩, ⟨j, z, w, zw⟩⟩ := bad
  rw [ok.uniform diag rows values j i] at zw
  rcases ok.conservative diag rows values i (d i z x) (d i w y) with eq | eq
  · rw [rect] at eq
    apply xy
    have h := congrArg (d i (d i x x)) eq
    rw [rect, rect, diag] at h
    exact h
  · rw [rect] at eq
    apply zw
    have h := congrArg (fun a => d i a (d i w w)) eq
    rw [rect, rect, diag] at h
    exact h

end Width
end Rati.Physics.ControlFactors

/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlShiftCost

/-!
# The independent components at each intermediate budget

For two requests and d extra controller states, each of the first d
columns can be chosen separately in each row. Every later column must
have a single common value but can be chosen separately from the others.

At three or more requests and at least three symbols, the first d columns
form *one* component across *all* requests. The status of every later
column is unchanged. Both results hold from d = 0 through d = n.
-/

@[expose] public section

namespace Rati.Physics.EditAction

variable {A X Y K Q P : Type} {n d : ℕ}

theorem Installed.reindex {E : EditAction X A} {step : X → X} {read : X → Y}
    {f : Q → Y → Y} (h : E.Installed step read f K) (σ : P → Q) :
    E.Installed step read (fun p => f (σ p)) K := by
  obtain ⟨D, boot, run⟩ := h
  exact ⟨D, boot ∘ σ, fun p => run (σ p)⟩

namespace Shift

open ControlFactors

private def suffixes (f : Q → Fin n → Fin n) (p : Q × Fin (n + 1)) :=
  (List.ofFn (f p.1)).drop p.2.val

private theorem range_suffixes (f : Q → Fin n → Fin n) :
    Set.range (suffixes f) = Driver.pool (fun q => List.ofFn (f q)) := by
  ext v
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨p.1, List.drop_suffix _ _⟩
  · rintro ⟨q, sub⟩
    exact ⟨(q, ⟨(List.ofFn (f q)).length - v.length, by rw [List.length_ofFn]; omega⟩),
      (List.suffix_iff_eq_drop.mp sub).symm⟩

variable [Nontrivial (Fin n)]

/-- Coalescing equalities separately in each column can never require
more register states, even with infinitely many requests. -/
theorem coalesce {f g : Q → Fin n → Fin n}
    (ok : (edits n).Installed step Prod.snd f K)
    (keep : ∀ q r i, f q i = f r i → g q i = g r i) :
    (edits n).Installed step Prod.snd g K := by
  rw [installed_iff, ← range_suffixes] at ok ⊢
  apply Width.of_factors (g := suffixes f) ok id
  rintro ⟨q, i⟩ ⟨r, j⟩ eq
  change (List.ofFn (f q)).drop i.val = (List.ofFn (f r)).drop j.val at eq
  have len := congrArg List.length eq
  simp only [List.length_drop, List.length_ofFn] at len
  have same : i = j := Fin.ext (by omega)
  subst j
  exact (suffix_eq_iff _ _ i.val).mpr fun a ha => keep q r a ((suffix_eq_iff ..).mp eq a ha)

/-- Table entries are indexed by request and current reading. -/
def family (n d : ℕ) (Q : Type) : Set (Q × Fin n → Fin n) :=
  (edits n).menu step Prod.snd (Fin (n + 1 + d)) Q

variable (bound : d ≤ n)

include bound

theorem tail_agree {x : Q × Fin n → Fin n} (hx : x ∈ family n d Q)
    (q r : Q) (i : Fin n) (late : d ≤ i.val) : x (q, i) = x (r, i) := by
  let σ : Bool → Q := fun b => if b then q else r
  change (edits n).Installed step Prod.snd (Function.curry x) _ at hx
  exact (pair_iff _ bound).mp (hx.reindex σ) true false i late

theorem uniform (g : Fin n → Fin n) : (fun p => g p.2) ∈ family n d Q :=
  ((pair_iff (fun _ => g) bound).mpr (fun _ _ _ _ => rfl)).reindex (fun _ => false)

/-- A late column is always a single common component on its own. -/
theorem tail_cut {B : Set (Q × Fin n)} (cut : Cut (family n d Q) B)
    (q r : Q) (i : Fin n) (late : d ≤ i.val) :
    (q, i) ∈ B ↔ (r, i) ∈ B := by
  obtain ⟨a, b, ne⟩ := exists_pair_ne (Fin n)
  have same := tail_agree bound (cut _ (uniform bound (fun _ => a))
    _ (uniform bound (fun _ => b))) q r i late
  by_cases l : (q, i) ∈ B <;> by_cases h : (r, i) ∈ B <;>
    simp [splice, l, h, ne, Ne.symm ne] at same ⊢

theorem pair_cut_iff (B : Set (Bool × Fin n)) :
    Cut (family n d Bool) B ↔
      ∀ q r (i : Fin n), d ≤ i.val → ((q, i) ∈ B ↔ (r, i) ∈ B) := by
  refine ⟨tail_cut bound, fun late x hx y hy => ?_⟩
  apply (pair_iff (Function.curry (splice B x y)) bound).mpr
  intro q r i hi
  by_cases h : (q, i) ∈ B
  · exact (splice_inside h).trans ((tail_agree bound hx q r i hi).trans
      (splice_inside ((late q r i hi).mp h)).symm)
  · exact (splice_outside h).trans ((tail_agree bound hy q r i hi).trans
      (splice_outside (mt (late q r i hi).mpr h)).symm)

omit bound in
theorem third (many : Fin 3 ↪ Q) (q r : Q) : ∃ t, t ≠ q ∧ t ≠ r := by
  by_contra! no
  have range (i) : many i = q ∨ many i = r := or_iff_not_imp_left.mpr (no _)
  have ne (i j : Fin 3) (diff : i ≠ j) : many i ≠ many j := many.injective.ne diff
  have a := ne 0 1 (by decide)
  have b := ne 0 2 (by decide)
  have c := ne 1 2 (by decide)
  rcases range 0 with l | l <;> rcases range 1 with m | m <;>
    rcases range 2 with h | h <;> grind

open scoped Classical in
/-- A single changed cell at any early position is implementable. -/
theorem mark (q : Q) (i : Fin n) (early : i.val < d) (a b : Fin n) :
    (fun p => if p = (q, i) then a else b) ∈ family n d Q := by
  let f (u : Bool) (j : Fin n) := if u = true ∧ j = i then a else b
  have ok : (edits n).Installed step Prod.snd f (Fin (n + 1 + d)) := by
    rw [pair_iff _ bound]
    intro _ _ j hj
    have ne : j ≠ i := by intro eq; subst j; omega
    simp [f, ne]
  have eq : (fun p => if p = (q, i) then a else b) =
      Function.uncurry (fun p : Q => f (decide (p = q))) := by
    funext ⟨r, j⟩
    simp [f]
  rw [eq]
  exact ok.reindex (fun p : Q => decide (p = q))

omit bound [Nontrivial (Fin n)] in
private theorem three_rows (f : Fin 3 → Fin n → Fin n)
    (l : f 0 ≠ f 1) (m : f 0 ≠ f 2) (h : f 1 ≠ f 2) : width f 0 = 3 := by
  have inj : Function.Injective f := by
    intro i j eq
    have cases : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
    have := cases i
    have := cases j
    grind
  simp only [width, List.drop_zero]
  rw [Finset.card_image_of_injective _ (fun _ _ eq => inj (List.ofFn_injective eq))]
  simp

variable (many : Fin 3 ↪ Q) (symbols : 3 ≤ n)
include many symbols

/-- Two changes in different rows leave a third row untouched. With
the second change in the last free column, three rows exceed the budget. -/
private theorem cannot_separate {B : Set (Q × Fin n)} (cut : Cut (family n d Q) B)
    (q r : Q) (ne : q ≠ r) (i j : Fin n) (early : i.val < d) (last : d = j.val + 1)
    (inside : (q, i) ∈ B) (outside : (r, j) ∉ B) : False := by
  classical
  obtain ⟨t, tq, tr⟩ := third many q r
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  let c : Fin n := ⟨2, by omega⟩
  have ab : a ≠ b := by simp [a, b]
  have ac : a ≠ c := by simp [a, c]
  have bc : b ≠ c := by simp [b, c]
  let x := fun p => if p = (q, i) then a else c
  let y := fun p => if p = (r, j) then b else c
  let z := splice B x y
  have ok : (edits n).Installed step Prod.snd (Function.curry z) (Fin (n + 1 + d)) :=
    cut _ (mark bound q i early a c) _ (mark bound r j (by omega) b c)
  let route := fun u : Fin 3 => if u = 0 then q else if u = 1 then r else t
  let f := fun u => Function.curry z (route u)
  have paid : cost f ≤ n + 1 + d := by
    simpa only [Fintype.card_fin] using (installed_iff_cost f _).mp (ok.reindex route)
  have left : f 0 i = a := by simp [f, route, z, splice, inside, x]
  have right : f 1 j = b := by simp [f, route, z, splice, outside, y]
  have other : f 1 i ≠ a := by
    simp only [f, route, Function.curry_apply, z, splice, x, y]
    split_ifs <;> grind
  have rest (k) : f 2 k = c := by simp [f, route, z, splice, x, y, tq, tr]
  have diff : f 1 j ≠ f 2 j := by rwa [right, rest]
  have large := three_rows f (fun eq => other ((congrFun eq i).symm.trans left))
    (fun eq => ac (left.symm.trans ((congrFun eq i).trans (rest i))))
    (fun eq => diff (congrFun eq j))
  rw [last] at paid
  have := tight f diff paid
  omega

theorem prefix_together {B : Set (Q × Fin n)} (cut : Cut (family n d Q) B)
    (q r : Q) (i j : Fin n) (l : i.val < d) (h : j.val < d) :
    (q, i) ∈ B ↔ (r, j) ∈ B := by
  obtain ⟨t, tq, tr⟩ := third many q r
  let k : Fin n := ⟨d - 1, by omega⟩
  have last : d = k.val + 1 := by dsimp [k]; omega
  have bridge (u) (ne : u ≠ t) (a : Fin n) (first : a.val < d) :
      (u, a) ∈ B ↔ (t, k) ∈ B :=
    ⟨fun yes => by_contra (cannot_separate bound many symbols cut u t ne a k first last yes),
      fun yes => by_contra fun no =>
        cannot_separate bound many symbols cut.compl u t ne a k first last no (fun h => h yes)⟩
  exact (bridge q tq.symm i l).trans (bridge r tr.symm j h).symm

omit many symbols in
private theorem combine {B : Set (Q × Fin n)}
    (late : ∀ q r (i : Fin n), d ≤ i.val → ((q, i) ∈ B ↔ (r, i) ∈ B))
    (early : ∀ q (i : Fin n), i.val < d → (q, i) ∈ B) :
    Cut (family n d Q) B := by
  intro x hx y hy
  apply coalesce (f := Function.curry x) (g := Function.curry (splice B x y)) hx
  intro q r i eq
  by_cases h : i.val < d
  · exact (splice_inside (early q i h)).trans (eq.trans (splice_inside (early r i h)).symm)
  · have le := le_of_not_gt h
    by_cases mem : (q, i) ∈ B
    · exact (splice_inside mem).trans (eq.trans (splice_inside ((late q r i le).mp mem)).symm)
    · exact (splice_outside mem).trans ((tail_agree bound hy q r i le).trans
        (splice_outside (mt (late q r i le).mpr mem)).symm)

/-- Exact classification at all intermediate budgets. There is a single
block of early cells and one separate block per late column. -/
theorem many_cut_iff (B : Set (Q × Fin n)) :
    Cut (family n d Q) B ↔
      (∀ q r (i : Fin n), d ≤ i.val → ((q, i) ∈ B ↔ (r, i) ∈ B)) ∧
      (∀ q r (i j : Fin n), i.val < d → j.val < d → ((q, i) ∈ B ↔ (r, j) ∈ B)) := by
  refine ⟨fun cut => ⟨tail_cut bound cut, prefix_together bound many symbols cut⟩, ?_⟩
  rintro ⟨late, same⟩
  by_cases nonempty : ∃ (q : Q) (i : Fin n), i.val < d ∧ (q, i) ∈ B
  · obtain ⟨q, i, h, mem⟩ := nonempty
    exact combine bound late (fun r j hj => (same q r i j h hj).mp mem)
  · push Not at nonempty
    have cut : Cut (family n d Q) Bᶜ :=
      combine bound (fun q r i h => not_congr (late q r i h)) nonempty
    simpa using cut.compl

end Shift
end Rati.Physics.EditAction

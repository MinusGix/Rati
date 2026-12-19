/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlSharing
public import Rati.Physics.ControlLimits

/-!
# Which response components can cross requests?

Suppose that a computation receives a request solely through its initial
register, with an arbitrary loading function. Its response table is closed
under reindexing rows, including feeding different requests the same value.

We classify the components of *any* such relation. A set of columns either
forms a separate copy in each row or belongs to a single common component in
all the rows. In particular there can be no component joining one output in
one request to a different output in another while separating their copies.
-/

@[expose] public section

namespace Rati.Physics.ControlFactors

variable {I : Type} {W : I → Type} {S : Set ((i : I) → W i)} {B C : Set I}

theorem Cut.inter (h : Cut S B) (g : Cut S C) : Cut S (B ∩ C) := by
  intro x hx y hy
  have eq : splice (B ∩ C) x y = splice B (splice C x y) y := by
    funext i
    by_cases b : i ∈ B <;> by_cases c : i ∈ C <;> simp [splice, b, c]
  rw [eq]
  exact h _ (g x hx y hy) y hy

variable {Q E : Type} {V : E → Type} (R : Set (Responses Q V))

def reroute (f : Q → Q) (x : Responses Q V) : Responses Q V :=
  fun p => x (f p.1, p.2)

/-- This condition has no cost, size or finiteness assumptions. -/
def Reindexable : Prop := ∀ f : Q → Q, ∀ x ∈ R, reroute f x ∈ R

/-- The partition of columns obtained from a single row in the full
relation. The constraints from serving *other* rows still apply. -/
def columns : Setoid E where
  r e f := ∀ q : Q, inseparable R (q, e) (q, f)
  iseqv := ⟨fun _ _ => (inseparable R).refl _, fun h _ => (inseparable R).symm (h _),
    fun h g _ => (inseparable R).trans (h _) (g _)⟩

/-- All copies of the column must stay together. -/
def Shared (e : E) : Prop := ∀ q r, inseparable R (q, e) (r, e)

namespace Reindexable

variable {R} (h : Reindexable R) {B : Set (Q × E)}
  {e f : E} {q r : Q}

include h

theorem permute (cut : Cut R B) (g : Equiv.Perm Q) :
    Cut R {p | (g p.1, p.2) ∈ B} := by
  intro x hx y hy
  have eq : splice {p | (g p.1, p.2) ∈ B} x y =
      reroute g (splice B (reroute g.symm x) (reroute g.symm y)) := by
    funext ⟨i, a⟩
    by_cases mem : (g i, a) ∈ B
    · simpa only [reroute, splice_inside mem, splice_inside
        (show (i, a) ∈ {p : Q × E | (g p.1, p.2) ∈ B} from mem)] using
        congrArg (fun j => show V a from x (j, a)) (g.symm_apply_apply i).symm
    · simpa only [reroute, splice_outside mem, splice_outside
        (show (i, a) ∉ {p : Q × E | (g p.1, p.2) ∈ B} from mem)] using
        congrArg (fun j => show V a from y (j, a)) (g.symm_apply_apply i).symm
  rw [eq]
  exact h g _ (cut _ (h g.symm _ hx) _ (h g.symm _ hy))

/-- If two rows of a cut differ, their difference may be changed in
just the first row. This also handles the case of exactly two requests. -/
theorem isolate (cut : Cut R B) (q r : Q) :
    Cut R {p | p.1 = q ∧ (q, p.2) ∈ B ∧ (r, p.2) ∉ B} := by
  classical
  let swap := Equiv.swap q r
  let C := B ∩ {p | (swap p.1, p.2) ∈ B}ᶜ
  have use : Cut R C := cut.inter (h.permute cut swap).compl
  intro x hx y hy
  let z := splice B (reroute (fun _ => q) x) (reroute (fun _ => r) y)
  have good : z ∈ R := cut _ (h _ x hx) _ (h _ y hy)
  have eq : splice {p | p.1 = q ∧ (q, p.2) ∈ B ∧ (r, p.2) ∉ B} x y =
      splice C (reroute (fun _ => q) z) y := by
    funext ⟨i, a⟩
    by_cases atQ : i = q
    · subst i
      by_cases l : (q, a) ∈ B <;> by_cases u : (r, a) ∈ B <;>
        simp [splice, C, z, swap, reroute, l, u]
    by_cases atR : i = r
    · subst i
      by_cases l : (q, a) ∈ B <;> by_cases u : (r, a) ∈ B <;>
        simp [splice, C, z, swap, reroute, l, u, atQ]
    · have fixed : swap i = i := Equiv.swap_apply_of_ne_of_ne atQ atR
      simp [splice, C, fixed, atQ]
  rw [eq]
  exact use _ (h _ z good) y hy

theorem same_row (same : inseparable R (q, e) (q, f)) : columns R e f := by
  classical
  intro i B cut
  simpa only [Set.mem_ofPred_eq, Equiv.swap_apply_left] using
    same _ (h.permute cut (Equiv.swap q i))

theorem across (same : inseparable R (q, e) (r, f)) (ne : q ≠ r) : Shared R e := by
  have one (i : Q) (B : Set (Q × E)) (cut : Cut R B) (hq : (q, e) ∈ B) : (i, e) ∈ B := by
    by_contra hi
    have member := (same _ (h.isolate cut q i)).mp ⟨rfl, hq, hi⟩
    exact ne member.1.symm
  have all (i : Q) : inseparable R (q, e) (i, e) := fun B cut =>
    ⟨one i B cut, fun hi => by_contra fun hq => one i Bᶜ cut.compl hq hi⟩
  exact fun i j => (inseparable R).trans ((inseparable R).symm (all i)) (all j)

/-- Every class is either one copy of a column class or the product of
all requests with that column class. -/
theorem inseparable_iff :
    inseparable R (q, e) (r, f) ↔ columns R e f ∧ (q = r ∨ Shared R e) := by
  constructor
  · intro same
    by_cases eq : q = r
    · subst r
      exact ⟨h.same_row same, Or.inl rfl⟩
    · have all := h.across same eq
      exact ⟨h.same_row ((inseparable R).trans (all r q) same), Or.inr all⟩
  · rintro ⟨cols, eq | all⟩
    · subst r; exact cols q
    · exact (inseparable R).trans (all q r) (cols r)

theorem block_iff_columns (fin : FiniteCharacter R) :
    (r, f) ∈ block R (q, e) ↔ columns R e f ∧ (q = r ∨ Shared R e) := by
  rw [block_iff fin]
  exact h.inseparable_iff

/-- To verify an independent cut, check column components within each
row and the sharing condition separately. -/
theorem cut_iff_columns (fin : FiniteCharacter R) (B : Set (Q × E)) :
    Cut R B ↔
      (∀ q e f, columns R e f → ((q, e) ∈ B ↔ (q, f) ∈ B)) ∧
      (∀ e, Shared R e → ∀ q r, (q, e) ∈ B ↔ (r, e) ∈ B) := by
  refine ⟨fun ok => ⟨fun q _ _ same => same q _ ok, fun _ all q r => all q r _ ok⟩, ?_⟩
  rintro ⟨cols, all⟩
  rw [cut_iff fin]
  rintro ⟨q, e⟩ hq ⟨r, f⟩ path
  obtain ⟨same, eq | shared⟩ := (h.block_iff_columns fin).mp path
  · subst r
    exact (cols q e f same).mp hq
  · exact (cols r e f same).mp ((all e shared q r).mp hq)

end Reindexable

theorem shared_iff {R : Set (Responses Q V)} {e f : E} (same : columns R e f) :
    Shared R e ↔ Shared R f := by
  let s := inseparable R
  exact ⟨fun h q r => s.trans (s.symm (same q)) (s.trans (h q r) (same r)),
    fun h q r => s.trans (same q) (s.trans (h q r) (s.symm (same r)))⟩

end Rati.Physics.ControlFactors

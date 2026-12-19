/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlMemory
import Mathlib.Logic.Equiv.Basic

/-!
# A two-tick obstruction for every finite register

An endpoint is shown first. Next the plant displays both endpoints and
echoes the first command. To indicate which endpoint it saw, the circuit
must encode the vertex into its register and that echo. This realizes graph
coloring. Even for fixed register size and binary commands there is no
uniform bound on the size of minimal impossible requests as the number
of different sensor readings grows.
-/

@[expose] public section

namespace Rati.Physics.Embedded.Endpoint

open ControlFactors

variable {V M : Type}

abbrev Trial (V : Type) := V × V × Bool

inductive Signal (V : Type)
  | vertex (x : V)
  | edge (x y : V) (echo : Bool)
  | off

inductive Scene (V : Type)
  | showOne (x y : V) (right : Bool)
  | ask (x y : V) (echo : Bool)
  | answer (right : Bool)

def plant (V : Type) : Plant (Scene V) (Signal V) Bool where
  sense
    | .showOne x y b => .vertex (if b then y else x)
    | .ask x y b => .edge x y b
    | .answer _ => .off
  advance s a := match s with
    | .showOne x y _ => .ask x y a
    | .ask .. => .answer a
    | .answer b => .answer b

def start (e : Trial V) := Scene.showOne e.1 e.2.1 e.2.2

def read (_ : Trial V) : Scene V → Bool
  | .answer b => b
  | _ => false

/-- Every trial starts with the same register contents. -/
def menu (V : Type) (m : M) :=
  (plant V).memoryMenu (fun _ => m) start (fun _ => 2) read

private theorem output_eq (m : M) (code : Table M (Signal V) Bool) (x y : V) (b : Bool) :
    let first := code m (.vertex (if b then y else x))
    read (x, y, b) ((plant V).result code m (start (x, y, b)) 2) =
      (code first.2 (.edge x y first.1)).1 := rfl

/-- Draw an edge whenever both trials are required and their answers differ.
Exactly one color per combination of the echo and the register is available. -/
theorem fits_iff (m : M) (p : Trial V → Bool) (D : Set (Trial V)) :
    Fits (menu V m) p D ↔ ∃ c : V → Bool × M,
      ∀ x y, (x, y, false) ∈ D → (x, y, true) ∈ D →
        p (x, y, false) ≠ p (x, y, true) → c x ≠ c y := by
  classical
  constructor
  · rintro ⟨_, ⟨code, rfl⟩, ok⟩
    refine ⟨fun x => code m (.vertex x), fun x y hl hr ne eq => ?_⟩
    apply ne
    rw [← ok _ hl, ← ok _ hr]
    change read (x, y, false) ((plant V).result code m (start (x, y, false)) 2) =
      read (x, y, true) ((plant V).result code m (start (x, y, true)) 2)
    change code m (.vertex x) = code m (.vertex y) at eq
    simp only [output_eq, Bool.false_eq_true, ↓reduceIte, eq]
  · rintro ⟨c, separate⟩
    let code : Table M (Signal V) Bool := fun r o => match o with
      | .vertex x => c x
      | .edge x y echo =>
        (if (x, y, false) ∈ D ∧ (echo, r) = c x then p (x, y, false)
         else p (x, y, true), r)
      | .off => (false, r)
    refine ⟨_, ⟨code, rfl⟩, ?_⟩
    rintro ⟨x, y, b⟩ hb
    change read (x, y, b) ((plant V).result code m (start (x, y, b)) 2) = _
    rw [output_eq]
    cases b
    · simp [code, hb]
    · simp only [code, ↓reduceIte, Prod.mk.eta]
      split
      · rename_i h
        exact by_contra fun ne => separate x y h.1 hb ne h.2.symm
      · rfl

/-- With enough memory every non-loop trial can have an arbitrary response. -/
theorem full_recall (p : Trial V → Bool) (D : Set (Trial V))
    (proper : ∀ e ∈ D, e.1 ≠ e.2.1) :
    Fits ((plant V).menu 2 start read) p D := by
  have fit := (fits_iff (none : Option V) p D).mpr
    ⟨fun x => (false, some x), fun x y hx _ _ eq => proper _ hx
      (Option.some.inj (congrArg Prod.snd eq))⟩
  obtain ⟨_, ⟨code, rfl⟩, ok⟩ := fit
  refine ⟨_, ⟨Plan.unroll code 2 none, rfl⟩, fun e he => ?_⟩
  let C : Circuit (Option V) (Signal V) Bool := ⟨none, code⟩
  change read e ((Plan.unroll C.tick 2 C.initial).run (plant V) (start e)) = _
  rw [Plan.run_unroll]
  exact ok e he

/-! ## Long chains of forced equalities

Each row is a clique as large as the palette. The distinguished vertex
of the next row is joined to all but the distinguished vertex of this row.
This forces their colors to agree. A final edge requires them to differ.
-/

abbrev Vertex (M : Type) (n : ℕ) := Fin (n + 1) × (Bool × M)

def edge (m : M) (n : ℕ) (x y : Vertex M n) : Prop :=
  (x.1 = y.1 ∧ x.2 ≠ y.2) ∨
  (x.1.val + 1 = y.1.val ∧ x.2 ≠ (false, m) ∧ y.2 = (false, m)) ∨
  (x = (Fin.last n, false, m) ∧ y = (0, false, m))

def casesOf (m : M) (n : ℕ) : Set (Trial (Vertex M n)) :=
  {e | edge m n e.1 e.2.1}

def target (e : Trial V) : Bool := e.2.2

theorem impossible [Finite M] (m : M) (n : ℕ) :
    ¬ Fits (menu (Vertex M n) m) target (casesOf m n) := by
  rw [fits_iff]
  rintro ⟨c, hc⟩
  have diff (x y : Vertex M n) (h : edge m n x y) : c x ≠ c y :=
    hc x y h h Bool.false_ne_true
  have onto (i : Fin (n + 1)) : Function.Surjective (fun b => c (i, b)) := by
    apply Finite.surjective_of_injective
    intro a b eq
    by_contra ne
    exact diff (i, a) (i, b) (.inl ⟨rfl, ne⟩) eq
  have same (i : ℕ) (hi : i < n + 1) : c (⟨i, hi⟩, false, m) = c (0, false, m) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      let j : Fin (n + 1) := ⟨i, by omega⟩
      obtain ⟨b, eq⟩ := onto j (c (⟨i + 1, hi⟩, false, m))
      have forced : b = (false, m) := by
        by_contra ne
        exact diff (j, b) (⟨i + 1, hi⟩, false, m) (.inr (.inl ⟨rfl, ne, rfl⟩)) eq
      rw [forced] at eq
      exact eq.symm.trans (ih j.isLt)
  exact diff _ _ (.inr (.inr ⟨rfl, rfl⟩)) (same n (by omega))

/-- Miss a row, and the colors after it can be permuted to meet the last edge. -/
theorem small (m : M) (n : ℕ) (U : Finset (Trial (Vertex M n)))
    (sub : ↑U ⊆ casesOf m n) (size : U.card < n) :
    Fits (menu (Vertex M n) m) target ↑U := by
  classical
  let rows := U.image (fun e => e.1.1.val)
  obtain ⟨i, hi, gap⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show rows.card < (Finset.range n).card by
      rw [Finset.card_range]
      exact Finset.card_image_le.trans_lt size)
  have lt := Finset.mem_range.mp hi
  let perm (j : ℕ) : Equiv.Perm (Bool × M) :=
    if i < j then Equiv.swap (false, m) (true, m) else Equiv.refl _
  rw [fits_iff]
  refine ⟨fun v => perm v.1.val v.2, fun x y hx _ _ => ?_⟩
  have missing : x.1.val ≠ i := fun e => gap (Finset.mem_image.mpr ⟨_, hx, e⟩)
  change perm x.1.val x.2 ≠ perm y.1.val y.2
  rcases sub hx with ⟨same, ne⟩ | ⟨step, ne, mark⟩ | ⟨last, first⟩
  · change x.1 = y.1 at same
    rw [same]
    exact (perm _).injective.ne ne
  · change x.1.val + 1 = y.1.val at step
    have eq : perm x.1.val = perm y.1.val := by
      simp only [perm, show i < x.1.val ↔ i < y.1.val by omega]
    rw [eq, show y.2 = (false, m) from mark]
    exact (perm _).injective.ne ne
  · change x = _ at last
    change y = _ at first
    subst x y
    simp [perm, lt]

/-- No bound in terms of the register, command alphabet and horizon alone.
The full-recall controller can realize *every* pattern on these same trials. -/
theorem large_conflict [Finite M] (m : M) (n : ℕ) (pos : 0 < n) :
    (∃ U : Finset (Trial (Vertex M n)), ↑U ⊆ casesOf m n ∧ n ≤ U.card ∧
      Conflict (menu (Vertex M n) m) target U) ∧
    ∀ p, Fits ((plant (Vertex M n)).menu 2 start read) p (casesOf m n) := by
  constructor
  · obtain ⟨U, sub, h⟩ := (finiteCharacter_of_finite _).conflict (impossible m n)
    exact ⟨U, sub, le_of_not_gt fun lt => h.1 (small m n U sub lt), h⟩
  · intro p
    apply full_recall
    rintro ⟨x, y, b⟩ he
    change edge m n x y at he
    change x ≠ y
    rintro rfl
    rcases he with ⟨_, ne⟩ | ⟨h, _⟩ | ⟨h, g⟩
    · exact ne rfl
    · omega
    · have eq := congrArg (fun v : Vertex M n => v.1.val) (h.symm.trans g)
      simp [Nat.ne_of_gt pos] at eq

end Rati.Physics.Embedded.Endpoint

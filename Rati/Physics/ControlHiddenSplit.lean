/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlHidden

/-!
# Which splits of the writable values are physical?

Each physical split chooses a fixed side for each visible bit and
each Boolean guard. Conversely, if each guard depends on one side
only, keeping its flag on that same side implements the desired split.
This tests all possible lifts, including nonlinear changes of coordinates.
-/

@[expose] public section

namespace Rati.Physics.EditAction.Hidden

open Embedded ControlFactors
open HistoryGroups (paint)

variable {I J : Type}

/-- Each flag's guard must come from the side that holds the flag. -/
structure Local (G : J → Bits I → Bool) (B : Set I) (C : Set J) : Prop where
  left : ∀ j ∈ C, ∀ x y, G j (splice B x y) = G j x
  right : ∀ j ∉ C, ∀ x y, G j (splice B x y) = G j y

noncomputable def select (B : Set I) (C : Set J) (x y : State I J) : State I J :=
  (splice B x.1 y.1, splice C x.2 y.2)

@[simp] theorem same (B : Set I) (x : I → α) : splice B x x = x := by
  funext i
  simp [splice]

private theorem rect (B : Set I) (x y z w : Bits I) :
    splice B (splice B x y) (splice B z w) = splice B x w := by
  funext i
  by_cases hi : i ∈ B <;> simp [hi]

theorem paint_splice (B : Set I) (x y : Bits I) (u v : I → Option Bool) :
    paint (splice B u v) (splice B x y) = splice B (paint u x) (paint v y) := by
  funext i
  by_cases hi : i ∈ B <;> simp [paint, hi]

/-- The display by itself admits every cut. -/
theorem display_split (B : Set I) : (display I J).actions.Split (splice B) := by
  rw [actions_split_iff]
  refine ⟨same B, rect B, ?_⟩
  rintro (w | j)
  · refine ⟨fun x y => ?_, ⟨[.inl (splice B w (fun _ => none))], fun x y => ?_⟩,
      ⟨[.inl (splice B (fun _ => none) w)], fun x y => ?_⟩⟩
    · simpa only [same] using! paint_splice B x y w w
    · exact paint_splice B x y w (fun _ => none)
    · exact paint_splice B x y (fun _ => none) w
  · exact ⟨fun _ _ => rfl, ⟨[], fun _ _ => rfl⟩, ⟨[], fun _ _ => rfl⟩⟩

/-- A single-bit write has precisely the chosen bit fiber as fixed points. -/
private theorem visible {X : Type} {P : EditAction X (Input I J)} (read : X → Bits I)
    (writes : ∀ x w, read (P.move x (.inl w)) = paint w (read x))
    (fixes : ∀ x w, paint w (read x) = read x → P.move x (.inl w) = x)
    {d : X → X → X} (h : P.actions.Split d) :
    ∃ B : Set I, ∀ x y, read (d x y) = splice B (read x) (read y) := by
  classical
  let B := {i | ∀ x y, read (d x y) i = read x i}
  refine ⟨B, fun x y => funext fun i => ?_⟩
  by_cases hi : i ∈ B
  · rw [splice_inside hi]
    exact hi x y
  rw [splice_outside hi]
  suffices (∀ x y, read (d x y) i = read x i) ∨ ∀ x y, read (d x y) i = read y i from
    this.resolve_left hi x y
  apply h.binary (fun x => read x i)
  intro u v eq
  let w (k : I) := if k = i then some (read u i) else none
  have fix (z : X) (sameBit : read z i = read u i) : P.move z (.inl w) = z := by
    apply fixes
    funext k
    by_cases e : k = i <;> simp [paint, w, e, sameBit]
  have ok : P.move (d u v) (.inl w) = d u v :=
    (h.preserve [.inl w] () u v).trans (congrArg₂ d (fix u rfl) (fix v eq.symm))
  have atBit := congrFun ((writes (d u v) w).symm.trans (congrArg read ok)) i
  simpa [paint, w] using atBit.symm

theorem display_selects {c : Bits I → Bits I → Bits I} (h : (display I J).actions.Split c) :
    ∃ B : Set I, c = splice B := by
  obtain ⟨B, eq⟩ := visible id (fun _ _ => rfl) (fun _ _ e => e) h
  exact ⟨B, funext fun x => funext (eq x)⟩

variable [DecidableEq J] {G : J → Bits I → Bool} {B : Set I} {C : Set J}
    {d : State I J → State I J → State I J}

theorem selects (h : (device G).actions.Split d) :
    ∃ B : Set I, ∀ x y, (d x y).1 = splice B x.1 y.1 :=
  visible Prod.fst (fun _ _ => rfl) (fun _ _ e => Prod.ext e rfl) h

/-- A necessary condition obtained using pairs of words whose equality
can test the value of a guard. -/
theorem guards (h : (device G).actions.Split d)
    (displayed : ∀ x y, (d x y).1 = splice B x.1 y.1) :
    ∃ C, Local G B C := by
  have choice (j) : (∀ x y, G j (splice B x y) = G j x) ∨
      ∀ x y, G j (splice B x y) = G j y := by
    have closed (x y) (eq : G j x.1 = G j y.1) : G j (d x y).1 = G j x.1 :=
      (probe_iff G j x.1 _).mp (h.equalizer (a := [.inr j, writeAll x.1])
        (b := [writeAll x.1, .inr j]) (t := ()) (u := ()) (x := x) (y := y)
        ((probe_iff G j x.1 x).mpr rfl) ((probe_iff G j x.1 y).mpr eq.symm))
    let s (x : Bits I) : State I J := (x, fun _ => false)
    rcases h.binary (fun x => G j x.1) closed with l | r
    · exact Or.inl fun x y => (congrArg (G j) (displayed (s x) (s y)).symm).trans (l _ _)
    · exact Or.inr fun x y => (congrArg (G j) (displayed (s x) (s y)).symm).trans (r _ _)
  exact ⟨{j | ∀ x y, G j (splice B x y) = G j x},
    fun _ hj => hj, fun j hj => (choice j).resolve_left hj⟩

private theorem toggle_left {j : J} (hj : j ∈ C) (u v : Bits J) (b c : Bool) :
    toggle (splice C u v) j b = splice C (toggle u j b) (toggle v j c) := by
  funext i
  by_cases e : i = j
  · subst i
    simp [hj]
  · by_cases hi : i ∈ C <;> simp [toggle, e, hi]

private theorem toggle_right {j : J} (hj : j ∉ C) (u v : Bits J) (b c : Bool) :
    toggle (splice C u v) j c = splice C (toggle u j b) (toggle v j c) := by
  funext i
  by_cases e : i = j
  · subst i
    simp [hj]
  · by_cases hi : i ∈ C <;> simp [toggle, e, hi]

theorem Local.split (ok : Local G B C) : (device G).actions.Split (select B C) := by
  rw [actions_split_iff]
  refine ⟨fun x => Prod.ext (same ..) (same ..),
    fun _ _ _ _ => Prod.ext (rect ..) (rect ..), ?_⟩
  rintro (w | j)
  · refine ⟨fun x y => Prod.ext ?_ rfl, ⟨[.inl (splice B w (fun _ => none))], fun x y =>
      Prod.ext (paint_splice B _ _ w (fun _ => none)) rfl⟩,
      ⟨[.inl (splice B (fun _ => none) w)], fun x y =>
        Prod.ext (paint_splice B _ _ (fun _ => none) w) rfl⟩⟩
    simpa only [same] using! paint_splice B x.1 y.1 w w
  · by_cases hj : j ∈ C
    · have test (x y : State I J) (c : Bool) :
          toggle (splice C x.2 y.2) j (G j (splice B x.1 y.1)) =
            splice C (toggle x.2 j (G j x.1)) (toggle y.2 j c) := by
        rw [ok.left _ hj, toggle_left hj _ _ _ c]
      refine ⟨fun x y => Prod.ext rfl (test x y _),
        ⟨[.inr j], fun x y => Prod.ext rfl ?_⟩, ⟨[], fun x y => Prod.ext rfl ?_⟩⟩
      · simpa only [toggle_false] using! test x y false
      · simpa only [toggle_false] using! toggle_left hj x.2 y.2 false (G j y.1)
    · have test (x y : State I J) (b : Bool) :
          toggle (splice C x.2 y.2) j (G j (splice B x.1 y.1)) =
            splice C (toggle x.2 j b) (toggle y.2 j (G j y.1)) := by
        rw [ok.right _ hj, toggle_right hj _ _ b]
      refine ⟨fun x y => Prod.ext rfl (test x y _),
        ⟨[], fun x y => Prod.ext rfl ?_⟩, ⟨[.inr j], fun x y => Prod.ext rfl ?_⟩⟩
      · simpa only [toggle_false] using! toggle_right hj x.2 y.2 (G j x.1) false
      · simpa only [toggle_false] using! test x y false

theorem lift_iff (G : J → Bits I → Bool) (B : Set I) :
    (∃ d, (device G).actions.Split d ∧ ∀ x y, (d x y).1 = splice B x.1 y.1) ↔
      ∃ C, Local G B C := by
  constructor
  · exact fun ⟨_, h, eq⟩ => guards h eq
  · exact fun ⟨_, ok⟩ => ⟨_, ok.split, fun _ _ => rfl⟩

variable [Finite I] [Finite J]

theorem marks_split (G : J → Bits I → Bool) (B : Set I) :
    (device G).onMarks.actions.Split ((writable G).rename (splice B)) :=
  (writable G).split_rename (read_step G) (display_split B)

theorem marks_lift_iff (G : J → Bits I → Bool) (B : Set I) :
    (∃ d, ∃ h : (device G).actions.Split d, combineMarks h = (writable G).rename (splice B)) ↔
      ∃ C, Local G B C := by
  simp only [(writable G).agrees_iff, exists_prop]
  exact lift_iff G B

end Rati.Physics.EditAction.Hidden

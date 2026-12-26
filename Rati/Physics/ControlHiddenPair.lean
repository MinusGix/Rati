/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlHiddenSplit
public import Rati.Physics.ControlPair

/-!
# Rigidity of physical splits with nonconstant guards

Assume each flag can be toggled on some display and left unchanged on
another. The pair graph then meets the diagonal in every component,
even though a common word cannot merge two different flag vectors at
the same display. The locality criterion determines the *entire* split.
-/

@[expose] public section

namespace Rati.Physics.EditAction.Hidden

open Embedded ControlFactors

variable {I J : Type} [DecidableEq J] {G : J → Bits I → Bool}

/-- Both outcomes occur, possibly on different displays for each flag. -/
def Varies (G : J → Bits I → Bool) : Prop :=
  ∀ j, ∃ x y, G j x = true ∧ G j y = false

variable [Finite J]

theorem toggle_induction (P : Bits J → Prop) (v : Bits J) (base : P v)
    (step : ∀ u, P u → ∀ j, P (toggle u j true)) (u : Bits J) : P u := by
  let _ := Fintype.ofFinite J
  let f (s : Finset J) (i : J) := if i ∈ s then u i else v i
  have ok (s : Finset J) : P (f s) := by
    induction s using Finset.induction_on with
    | empty => simpa [show f ∅ = v from funext fun i => by simp [f]] using base
    | @insert j s hj ih =>
      have flip : f (insert j s) = toggle (f s) j (v j ^^ u j) := by
        funext i
        by_cases eq : i = j
        · subst i
          simp [f, hj]
        · simp [f, toggle, eq]
      rw [flip]
      cases v j ^^ u j
      · simpa using ih
      · exact step _ ih j
  simpa [show f Finset.univ = u from funext fun i => by simp [f]] using ok Finset.univ

/-- Even the undirected invariant context carries no information here. -/
theorem Varies.reaches (active : Varies G) (x y : State I J) :
    ∃ w, (device G).execute w x = y := by
  have move (v : Bits J) (a : Bits I) : ∃ w, (device G).execute w x = (a, v) := by
    revert a
    apply toggle_induction (fun u => ∀ a, ∃ w, (device G).execute w x = (a, u)) x.2
      (fun z => ⟨[writeAll z], rfl⟩)
    intro u ih j b
    obtain ⟨z, _, onG, _⟩ := active j
    obtain ⟨w, eq⟩ := ih z
    refine ⟨w ++ [.inr j, writeAll b], ?_⟩
    rw [execute_append, eq]
    change (b, toggle u j (G j z)) = _
    rw [onG]
  exact move y.2 y.1

/-- Equal display writes let us change the two displays freely along
undirected paths. A test then toggles just the first copy of a flag. -/
theorem Varies.diagonal (active : Varies G) : (device G).Diagonal := by
  apply (device G).diagonal_iff.mpr
  intro P base step x y
  have rewire (a b c d : Bits I) (u v : Bits J) : P (a, u) (b, v) ↔ P (c, u) (d, v) :=
    (step _ _ (writeAll a)).trans (step (c, u) (d, v) (writeAll a)).symm
  apply toggle_induction (fun u => P (x.1, u) (y.1, y.2)) y.2
    ((rewire _ _ y.1 y.1 _ _).mpr (base y))
  intro u ih j
  obtain ⟨a, b, onG, offG⟩ := active j
  have hit := (step _ _ (.inr j)).mp ((rewire _ _ a b _ _).mp ih)
  change P (a, toggle u j (G j a)) (b, toggle y.2 j (G j b)) at hit
  rw [onG, offG, toggle_false] at hit
  exact (rewire _ _ _ _ _ _).mp hit

omit [Finite J] in
/-- With any flags present, no single word collapses the state space. -/
theorem no_reset [Nonempty J] (G : J → Bits I → Bool) :
    ¬ ∃ w, ∀ x y, (device G).execute w x = (device G).execute w y := by
  obtain ⟨j⟩ := ‹Nonempty J›
  rintro ⟨w, eq⟩
  let x : State I J := (fun _ => false, fun _ => false)
  let y : State I J := (x.1, fun _ => true)
  have impossible := ((writable G).transport x w).injOn (x₁ := x) (x₂ := y) rfl rfl (eq x y)
  exact Bool.false_ne_true (congrArg (fun z => z.2 j) impossible)

variable [Finite I]

/-- Every physical split is a literal cut on both sets of bits. -/
theorem Varies.split_iff (active : Varies G) (d : State I J → State I J → State I J) :
    (device G).actions.Split d ↔ ∃ B C, Local G B C ∧ d = select B C := by
  constructor
  · intro h
    obtain ⟨B, visible⟩ := selects h
    obtain ⟨C, ok⟩ := guards h visible
    refine ⟨B, C, ok, active.diagonal.unique (writable G).covered h ok.split ?_⟩
    exact (((writable G).agrees_iff h (splice B)).mpr visible).trans
      (((writable G).agrees_iff ok.split (splice B)).mpr (fun _ _ => rfl)).symm
  · rintro ⟨_, _, ok, rfl⟩
    exact ok.split

end Rati.Physics.EditAction.Hidden

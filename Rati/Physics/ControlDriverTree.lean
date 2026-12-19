/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlDriver

/-!
# Shared control as a tree of preconditions

Consider the graph whose root is the vector of requested postconditions.
An edge pulls every set in the vector back through one local edit. A
vertex serves a request if the corresponding entry accepts all hidden
starts. A controller with a given register exists exactly when a rooted
tree in this graph fits the register and meets all the requests.

A vertex can be used in several programs. The proof of sufficiency
installs one instruction for each vertex, following the tree toward the
root. For necessity, identify suffixes having the same preconditions and
use shortest representatives to avoid introducing cycles.
-/

@[expose] public section

namespace Rati.Physics.EditAction

variable {K A X Y Q : Type} (E : EditAction X A) (goal : Q → Set X)

/-- Meet each postcondition using the same local table. -/
def Supplies (K : Type) : Prop :=
  ∃ (D : Driver K A) (boot : Q → K), ∀ q, ∃ w,
    D.Emits (boot q) w ∧ ∀ x, E.execute w x ∈ goal q

def pre (w : List A) : Q → Set X := fun q => E.execute w ⁻¹' goal q

def pull (p : Q → Set X) (a : A) : Q → Set X := fun q => {x | E.move x a ∈ p q}

@[simp] theorem pre_nil : E.pre goal [] = goal := rfl

theorem pre_cons (a : A) (w : List A) : E.pre goal (a :: w) = E.pull (E.pre goal w) a := rfl

/-- A certificate on sets of states, with no controller, program words or
time traces. For empty request sets the empty graph is allowed. -/
def Tree (V : Set (Q → Set X)) : Prop :=
  (∀ q, ∃ p : V, p.val q = Set.univ) ∧
    ∃ depth : V → ℕ, ∀ p : V, p.val = goal ∨
      ∃ (a : A) (u : V), depth u < depth p ∧ p.val = E.pull u.val a

theorem supplies_iff (K : Type) :
    E.Supplies goal K ↔
      ∃ words, (∀ q, ∀ x, E.execute (words q) x ∈ goal q) ∧ Nonempty (Driver.pool words ↪ K) := by
  constructor
  · rintro ⟨D, boot, ok⟩
    choose words emitted works using ok
    exact ⟨words, works, (Driver.schedule_iff _ _).mp ⟨D, boot, emitted⟩⟩
  · rintro ⟨words, works, enough⟩
    obtain ⟨D, boot, run⟩ := (Driver.schedule_iff _ _).mpr enough
    exact ⟨D, boot, fun q => ⟨_, run q, works q⟩⟩

private theorem extract_tree {words : Q → List A}
    (works : ∀ q x, E.execute (words q) x ∈ goal q)
    (code : Driver.pool words ↪ K) :
    ∃ V, E.Tree goal V ∧ Nonempty (V ↪ K) := by
  classical
  let out := fun w : Driver.pool words => E.pre goal w.val
  let V := Set.range out
  have exists_length (p : V) : ∃ n, ∃ w : Driver.pool words, out w = p.val ∧ w.val.length = n := by
    obtain ⟨w, eq⟩ := p.property
    exact ⟨_, w, eq, rfl⟩
  let depth (p : V) := Nat.find (exists_length p)
  have repr (p : V) := Nat.find_spec (exists_length p)
  choose rep same len using repr
  have inj : Function.Injective rep := fun p u eq =>
    Subtype.ext ((same p).symm.trans ((congrArg out eq).trans (same u)))
  refine ⟨V, ⟨?_, depth, ?_⟩, ⟨(⟨rep, inj⟩ : V ↪ Driver.pool words).trans code⟩⟩
  · intro q
    let w : Driver.pool words := ⟨_, Driver.mem_pool q⟩
    exact ⟨⟨out w, w, rfl⟩, Set.eq_univ_of_forall (works q)⟩
  · intro p
    have witness : ∃ w : Driver.pool words, out w = p.val ∧ w.val.length = depth p :=
      ⟨rep p, same p, len p⟩
    obtain ⟨⟨_ | ⟨a, v⟩, hv⟩, eq, size⟩ := witness
    · exact Or.inl eq.symm
    · let w : Driver.pool words := ⟨v, Driver.tail_mem_pool hv⟩
      let u : V := ⟨out w, w, rfl⟩
      have le : depth u ≤ v.length := Nat.find_min' (exists_length u) ⟨w, rfl, rfl⟩
      exact Or.inr ⟨a, u, size ▸ Nat.lt_succ_of_le le, eq.symm⟩

private theorem install_tree {V : Set (Q → Set X)}
    (tree : E.Tree goal V) (code : V ↪ K) : E.Supplies goal K := by
  obtain ⟨covers, depth, earlier⟩ := tree
  have instruction (p : V) : ∃ i : Option (A × V), match i with
      | none => p.val = goal
      | some (a, u) => depth u < depth p ∧ p.val = E.pull u.val a := by
    rcases earlier p with root | ⟨a, u, lt, edge⟩
    · exact ⟨none, root⟩
    · exact ⟨some (a, u), lt, edge⟩
  choose table ok using instruction
  let D := Driver.install code table
  have implements (n : ℕ) (p : V) (h : depth p ≤ n) :
      ∃ w, D.Emits (code p) w ∧ E.pre goal w = p.val := by
    induction n using Nat.strong_induction_on generalizing p with
    | ind n ih =>
      have spec := ok p
      cases eq : table p with
      | none =>
        rw [eq] at spec
        exact ⟨[], .halt (by unfold D; rw [Driver.install_at, eq]; rfl), Eq.symm spec⟩
      | some i =>
        obtain ⟨a, u⟩ := i
        rw [eq] at spec
        obtain ⟨lt, edge⟩ := spec
        obtain ⟨w, run, same⟩ := ih _ (lt_of_lt_of_le lt h) u le_rfl
        exact ⟨a :: w, .send (by unfold D; rw [Driver.install_at, eq]; rfl) run,
          by rw [pre_cons, same, edge]⟩
  choose start hits using covers
  refine ⟨D, fun q => code (start q), fun q => ?_⟩
  obtain ⟨w, run, eq⟩ := implements _ (start q) le_rfl
  refine ⟨w, run, fun x => ?_⟩
  change x ∈ E.pre goal w q
  rw [eq, hits]
  exact Set.mem_univ _

/-- The exact budget is the smallest number of vertices of a rooted
subtree meeting every request. The register type need not be finite. -/
theorem supplies_iff_tree (K : Type) :
    E.Supplies goal K ↔ ∃ V, E.Tree goal V ∧ Nonempty (V ↪ K) := by
  constructor
  · intro yes
    obtain ⟨_, works, ⟨code⟩⟩ := (E.supplies_iff _ _).mp yes
    exact E.extract_tree goal works code
  · rintro ⟨_, h, ⟨code⟩⟩
    exact E.install_tree goal h code

variable [Fintype X] [Fintype Y] [DecidableEq Y] (step : X → X) (read : X → Y)
  (target : Q → Y → Y) (fixed : ∀ x a, read (E.move x a) = read x)

include fixed

theorem installed_iff_supplies (K : Type) :
    E.Installed step read target K ↔
    E.Supplies (fun q => ↑(good step read (target q))) K := by
  rw [installed_iff, supplies_iff]
  simp only [E.realizes_iff_good step read _ fixed, Finset.mem_coe]

/-- The same finite graph criterion applies to a menu of entire external
dynamics, by the finite test for agreement of trajectories. -/
theorem installed_iff_tree (K : Type) :
    E.Installed step read target K ↔
      ∃ V, E.Tree (fun q => ↑(good step read (target q))) V ∧ Nonempty (V ↪ K) :=
  (E.installed_iff_supplies step read target fixed K).trans (E.supplies_iff_tree _ _)

end Rati.Physics.EditAction

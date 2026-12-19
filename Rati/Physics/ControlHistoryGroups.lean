/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlHistories

/-!
# Any grouping can be hidden by all the deadline menus

The local register stores one write-or-hold instruction per bit and
two alternating masks per group. Every setting of the register is allowed.
At every positive deadline the external transformations are exactly the
independent writes and holds. One setting for the entire history yields
instead exactly the groups. Even the register transition is independent
of the grouping map, and initialization is complete at every deadline.
-/

@[expose] public section

namespace Rati.Physics.Embedded.HistoryGroups

variable {I Q : Type}

/-- A mask bit complements the writes in its group. Held bits stay held. -/
structure Register (I Q : Type) where
  write : I → Option Bool
  first : Q → Bool
  second : Q → Bool

def swap (m : Register I Q) : Register I Q := ⟨m.write, m.second, m.first⟩

def plain (a : I → Option Bool) : Register I Q := ⟨a, fun _ => false, fun _ => false⟩

def paint (a : I → Option Bool) (s : I → Bool) (i : I) := (a i).getD (s i)

variable (group : I → Q)

def command (m : Register I Q) (i : I) :=
  (m.write i).map fun b => b ^^ m.first (group i)

def machine : ClosedSystem (Register I Q) (I → Bool) :=
  ⟨fun z => (swap z.1, paint (command group z.1) z.2)⟩

theorem same_signal (other : I → Q) : (machine group).signal = (machine other).signal := rfl

@[simp] theorem command_plain (a : I → Option Bool) : command group (plain a) = a := by
  funext i
  simp [command, plain]

private theorem local_state (n : ℕ) (m : Register I Q) (s : I → Bool) :
    (history (machine group).step (m, s) n).1 = swap^[n] m := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [history_succ, Function.iterate_succ_apply']
    exact congrArg swap ih

private theorem write_fixed (n : ℕ) (m : Register I Q) : (swap^[n] m).write = m.write := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih

/-- At each positive time the final command acts on the original bits.
This works because every command holds exactly the same positions. -/
theorem run_succ (n : ℕ) (m : Register I Q) :
    (machine group).run (n + 1) m = paint (command group (swap^[n] m)) := by
  have held (i : I) (h : m.write i = none) (s : I → Bool) (k : ℕ) :
      (machine group).run k m s i = s i := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [ClosedSystem.run, history_succ]
      change paint (command group (history (machine group).step (m, s) k).1)
        ((machine group).run k m s) i = _
      simp [local_state, command, paint, write_fixed, h, ih]
  funext s i
  rw [ClosedSystem.run, history_succ]
  change paint (command group (history (machine group).step (m, s) n).1)
    ((machine group).run n m s) i = _
  rw [local_state]
  cases h : m.write i with
  | none => simp [command, paint, write_fixed, h, held i h]
  | some b => simp [command, paint, write_fixed, h]

theorem run_plain (a : I → Option Bool) (n : ℕ) :
    (machine group).run (n + 1) (plain a) = paint a := by
  have fixed : swap^[n] (plain a : Register I Q) = plain a := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih]; rfl
  rw [run_succ, fixed, command_plain]

/-- The exact deadline menu is independent of grouping, even at the
level of the transformations on all starting states. -/
theorem available_succ (n : ℕ) :
    (machine group).available Set.univ (n + 1) = Set.range (paint (I := I)) := by
  ext f
  constructor
  · rintro ⟨m, _, rfl⟩
    exact ⟨_, (run_succ group n m).symm⟩
  · rintro ⟨a, rfl⟩
    exact ⟨plain a, trivial, run_plain group a n⟩

private theorem paint_paint (a b : I → Option Bool) :
    paint b ∘ paint a = paint (fun i => (b i).or (a i)) := by
  funext s i
  cases h : b i <;> simp [paint, h]

/-- No additional deadline transformations appear even under unrestricted
controller replacement at the induced interface. -/
theorem complete : (machine group).Complete Set.univ := by
  rw [ClosedSystem.complete_iff]
  refine ⟨⟨plain (fun _ => none), trivial⟩, fun n send next _ => ?_⟩
  rw [available_succ]
  change (fun s => (machine group).run n (next swap)
    (paint (command group (send swap)) s)) ∈ _
  cases n with
  | zero => exact ⟨_, rfl⟩
  | succ n =>
    rw [run_succ]
    exact ⟨_, (paint_paint _ _).symm⟩

theorem same_interface (other : I → Q) :
    (machine group).induced.Equivalent (machine other).induced (Equiv.refl _) := by
  intro n f g eq
  have same : f = g := funext eq
  subst g
  cases n with
  | zero =>
    constructor <;> rintro ⟨p, rfl⟩ <;> cases p <;> exact ⟨.done, rfl⟩
  | succ n =>
    have test (u : I → Q) : (machine u).induced.Implements (n + 1) f ↔ f ∈ Set.range paint := by
      rw [← available_succ u n]
      exact ⟨complete u _ _, (machine u).available_implements _⟩
    exact (test group).trans (test other).symm

abbrev traces := (machine group).trajectories Set.univ

/-- The membership of each bit in the left half of any split is fixed
across all pairs of inputs. Keep that bit and clear all others to see this. -/
private theorem chooses {d : (I → Bool) → (I → Bool) → (I → Bool)}
    (h : (traces group).separate.Split d) (i : I) :
    (∀ x y, d x y i = x i) ∨ ∀ x y, d x y i = y i := by
  classical
  obtain ⟨a, rfl⟩ := ((machine group).deadline_split_iff _ (complete group) _).mp h
  let w (j : I) := if j = i then none else some false
  have proj (x) : paint w x i = x i := by simp [w, paint]
  have eq (x y : I → Bool) (same : x i = y i) : paint w x = paint w y := by
    funext j
    by_cases e : j = i <;> simp [w, paint, e, same]
  have keep (x y) : a.pick (paint w x) (paint w y) i = a.pick x y i := by
    have act : (machine group).induced.Implements 1 (paint w) :=
      (machine group).available_implements Set.univ ⟨plain w, trivial, run_plain group w 0⟩
    rw [← a.preserve _ _ act, proj]
  apply a.binary (fun x => x i)
  intro x y z w' l r
  rw [← keep x y, ← keep z w', eq _ _ l, eq _ _ r]

/-- Requiring a common initialization makes this the decisive test.
Both source settings write all zeroes at tick one. At tick two one of
them writes all ones. A splice must vary uniformly within each group. -/
private theorem uniform {d : (I → Bool) → (I → Bool) → (I → Bool)}
    (h : (traces group).Split d) (i j : I) (same : group i = group j) :
    d (fun _ => true) (fun _ => false) i = d (fun _ => true) (fun _ => false) j := by
  let zero : I → Bool := fun _ => false
  let a : Register I Q := ⟨fun _ => some false, fun _ => false, fun _ => true⟩
  let b : Register I Q := plain (fun _ => some false)
  obtain ⟨⟨m, _⟩, pass⟩ := h.merge ⟨a, trivial⟩ ⟨b, trivial⟩
  have first (s) : paint (command group m) s = zero := (pass 1 s).trans (h.diag zero)
  have second : paint (command group (swap m)) zero = d (fun _ => true) zero := by
    have eq := pass 2 zero
    change (machine group).run 2 m zero = _ at eq
    rw [run_succ] at eq
    exact eq
  have value (k) : d (fun _ => true) zero k = (m.first (group k) ^^ m.second (group k)) := by
    have pinned := congrFun (first (fun _ => true)) k
    rw [← second]
    cases w : m.write k with
    | none => simp [command, paint, w, zero] at pinned
    | some bit =>
      simp only [paint, command, w, Option.map_some, Option.getD_some, zero] at pinned
      simp only [paint, command, swap, w, Option.map_some, Option.getD_some]
      rw [(by decide : ∀ a b : Bool, (a ^^ b) = false → a = b) _ _ pinned]
  exact (value i).trans (by rw [same]; exact (value j).symm)

private theorem depends (m : Register I Q) (n : ℕ) (i : I) (x y : I → Bool) (eq : x i = y i) :
    (machine group).run n m x i = (machine group).run n m y i := by
  cases n with
  | zero => exact eq
  | succ n => simp only [run_succ, paint, eq]

private theorem selected {d : (I → Bool) → (I → Bool) → (I → Bool)}
    (h : (traces group).separate.Split d) (x y : I → Bool) (i : I) :
    (d (fun _ => true) (fun _ => false) i = true → d x y i = x i) ∧
    (d (fun _ => true) (fun _ => false) i ≠ true → d x y i = y i) := by
  rcases chooses group h i with l | r
  · exact ⟨fun _ => l x y, fun bad => (bad (l _ _)).elim⟩
  · exact ⟨fun eq => (Bool.false_ne_true ((r _ _).symm.trans eq)).elim, fun _ => r x y⟩

/-- Choosing the setting separately for each deadline yields the
individual bits as the unique factors. -/
theorem deadline_product :
    (traces group).separate.ProductView (V := fun _ => Bool) (fun i s => s i) := by
  refine ⟨fun _ _ eq => eq, fun i => ⟨fun _ => false, fun _ => true, Bool.false_ne_true⟩,
    fun i k n => depends group (k n).val n i, fun f => ⟨fun i => f i i, fun _ => rfl⟩,
    fun f => ?_, fun d h => ?_⟩
  · let cmd (n : ℕ) (i : I) := command group (swap^[n - 1] (f i n).val) i
    refine ⟨fun n => ⟨plain (cmd n), trivial⟩, fun i => funext fun n => funext fun s => ?_⟩
    change (machine group).run n (plain (cmd n)) s i = (machine group).run n (f i n).val s i
    cases n with
    | zero => rfl
    | succ n => rw [run_plain, run_succ]; rfl
  · exact ⟨{i | d (fun _ => true) (fun _ => false) i = true}, fun x y =>
      ⟨fun i => (selected group h x y i).1, fun i => (selected group h x y i).2⟩⟩

/-- Each component reads precisely the bits attached to one mask pair. -/
def part (q : Q) (s : I → Bool) (i : {j // group j = q}) := s i.val

private theorem same_run (m r : Register I Q) (i : I) (w : m.write i = r.write i)
    (first : m.first (group i) = r.first (group i))
    (second : m.second (group i) = r.second (group i)) (n : ℕ) (s : I → Bool) :
    (machine group).run n m s i = (machine group).run n r s i := by
  have masks (k : ℕ) :
      (swap^[k] m).first (group i) = (swap^[k] r).first (group i) ∧
      (swap^[k] m).second (group i) = (swap^[k] r).second (group i) := by
    induction k with
    | zero => exact ⟨first, second⟩
    | succ k ih => simp only [Function.iterate_succ_apply', swap, ih, and_self]
  cases n with
  | zero => rfl
  | succ n => simp only [run_succ, paint, command, write_fixed, w, (masks n).1]

/-- Keeping one initialization across time yields exactly the given
groups as the unique factors. The set of bits need not be finite. -/
theorem wired_product {L : Type} (encode : Q → L) (decode : L → Q)
    (left : Function.LeftInverse decode encode) (onto : Function.Surjective group) :
    (traces (encode ∘ group)).ProductView (part group) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun x y eq => funext fun i => congrFun (congrFun eq (group i)) ⟨i, rfl⟩
  · intro q
    obtain ⟨i, rfl⟩ := onto q
    exact ⟨fun _ => false, fun _ => true, fun h =>
      Bool.false_ne_true (congrFun h ⟨i, rfl⟩)⟩
  · intro q m n x y same
    exact funext fun i => depends (encode ∘ group) m.val n i.val x y (congrFun same i)
  · intro f
    refine ⟨fun i => f (group i) i, fun q => funext fun i => ?_⟩
    exact congrArg (fun z => f z i.val) i.property
  · intro f
    let m : Register I L := ⟨fun i => (f (group i)).val.write i,
      fun l => (f (decode l)).val.first l, fun l => (f (decode l)).val.second l⟩
    refine ⟨⟨m, trivial⟩, fun q => funext fun n => funext fun s => funext fun i => ?_⟩
    rcases i with ⟨i, rfl⟩
    apply same_run (encode ∘ group) m (f (group i)).val i rfl _ _ n s <;>
      simp only [m, Function.comp_apply, left (group i)]
  · intro d h
    let D := {q | ∃ i, group i = q ∧ d (fun _ => true) (fun _ => false) i = true}
    refine ⟨D, fun x y => ⟨?_, ?_⟩⟩
    · rintro q ⟨j, rfl, keep⟩
      exact funext fun i => (selected (encode ∘ group) h.separate x y i.val).1
        ((uniform (encode ∘ group) h _ _ (congrArg encode i.property)).trans keep)
    · intro q out
      exact funext fun i => (selected (encode ∘ group) h.separate x y i.val).2
        fun yes => out ⟨i.val, i.property, yes⟩

theorem trajectory_product (onto : Function.Surjective group) :
    (traces group).ProductView (part group) :=
  wired_product group id id (fun _ => rfl) onto

/-- Use one fixed supply of mask pairs indexed by I. All groups use
one wire apiece. Unused pairs continue to alternate as usual. -/
noncomputable def wiring (r : Setoid I) : I → I := Quotient.out ∘ Quotient.mk r

/-- For *all* equivalence relations on the bits we can keep the very
same register, its autonomous update, every allowed register setting
and the complete timed menus. Only the connection to the writers changes. -/
theorem partition (r : Setoid I) :
    (traces (wiring r)).ProductView (part (Quotient.mk r)) :=
  wired_product _ Quotient.out (Quotient.mk r) Quotient.out_eq Quotient.mk_surjective

end Rati.Physics.Embedded.HistoryGroups

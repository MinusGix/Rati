/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlDescent

/-!
# A maximum-time product which does not split the physical states

One command applies a unary Boolean map to all present bits and optionally
discards the second bit permanently. The two parts of a command form a direct
product. From the start (false, true), two maps can agree after discarding
but disagree when the discarding part is removed.
-/

@[expose] public section

namespace Rati.Physics.Embedded.Discard

inductive Store where
  | two (x y : Bool)
  | one (x : Bool)
  deriving DecidableEq

abbrev Map := Bool → Bool

def change : Store → Map × Bool → Store
  | .two x y, (f, false) => .two (f x) (f y)
  | .two x _, (f, true) => .one (f x)
  | .one x, (f, _) => .one (f x)

def plant : Plant Store Unit (Map × Bool) := ⟨fun _ => (), change⟩

def write (f : Map) (drop : Bool) : plant.Effect :=
  Plant.Effect.ofPlan plant (Plan.finish (f, drop) [])

theorem unit : write id false = 1 := by
  apply Plant.Effect.ext
  rintro (_ | _) <;> rfl

theorem chain (f g : Map) (b c : Bool) : write f b * write g c = write (g ∘ f) (b || c) := by
  apply Plant.Effect.ext
  intro s
  cases b <;> cases c <;> cases s <;> rfl

private theorem complete {n : ℕ} (p : Plan Unit (Map × Bool) n) :
    ∃ f b, Plant.Effect.ofPlan plant p = write f b := by
  induction p with
  | done => exact ⟨id, false, unit.symm⟩
  | step send next ih =>
    obtain ⟨g, c, eq⟩ := ih ()
    let a := send ()
    exact ⟨_, _, (congrArg (write a.1 a.2 * ·) eq).trans (chain _ _ _ _)⟩

theorem all_effects (x : plant.Effect) : ∃ f b, x = write f b := by
  obtain ⟨p, eq⟩ := x.fastest
  obtain ⟨f, b, h⟩ := complete p
  exact ⟨f, b, (Plant.Effect.ext fun s => (congrFun eq s).symm).trans h⟩

theorem distinguish {f g : Map} {b c : Bool} (eq : write f b = write g c) : f = g ∧ b = c := by
  have onState (s : Store) : change s (f, b) = change s (g, c) :=
    congrArg (fun e => e.act s) eq
  constructor
  · funext x
    exact Store.one.inj (onState (.one x))
  · have h := onState (.two false true)
    cases b <;> cases c <;> first | rfl | contradiction

def maps := Set.range fun f => write f false
def drops := Set.range (write id)

private theorem product : EditFactors.Cost.Direct maps drops where
  unitL := ⟨id, unit⟩
  unitR := ⟨false, unit⟩
  mulL := by
    rintro _ ⟨f, rfl⟩ _ ⟨g, rfl⟩
    exact ⟨g ∘ f, (chain f g false false).symm⟩
  mulR := by
    rintro _ ⟨b, rfl⟩ _ ⟨c, rfl⟩
    exact ⟨b || c, (chain id id b c).symm⟩
  commute := by
    rintro _ ⟨f, rfl⟩ _ ⟨b, rfl⟩
    simp [chain]
  onto x := by
    obtain ⟨f, b, rfl⟩ := all_effects x
    exact ⟨_, ⟨f, rfl⟩, _, ⟨b, rfl⟩, by simp [chain]⟩
  unique := by
    rintro _ ⟨f, rfl⟩ _ ⟨b, rfl⟩ _ ⟨g, rfl⟩ _ ⟨c, rfl⟩ eq
    simp only [chain, Bool.false_or, Function.id_comp] at eq
    obtain ⟨rfl, rfl⟩ := distinguish eq
    exact ⟨rfl, rfl⟩

private theorem speed (x : plant.Effect) : plant.cost.price x ≤ 1 := by
  obtain ⟨f, b, rfl⟩ := all_effects x
  exact (write f b).least ⟨Plan.finish (f, b) [], rfl⟩

theorem maxSplit : plant.cost.MaxSplit maps drops where
  toDirect := product
  time x hx y hy := by
    have a := speed x
    have b := speed y
    have c := speed (x * y)
    by_cases unitX : x = 1
    · simp [unitX, (plant.cost.free 1).mpr rfl]
    have pos := mt (plant.cost.free x).mp unitX
    have more : plant.cost.price (x * y) ≠ 0 := by
      intro zero
      have eq := (plant.cost.free _).mp zero
      exact unitX (product.unique _ hx _ hy 1 product.unitL 1 product.unitR
        (by rw [eq, one_mul])).1
    omega

def root := Store.two false true

theorem generating (s : Store) : ∃ x : plant.Effect, x.act root = s := by
  cases s with
  | two x y => exact ⟨write (fun t => if t then y else x) false, rfl⟩
  | one x => exact ⟨write (fun _ => x) true, rfl⟩

theorem wait : plant.Implements 1 id :=
  ⟨Plan.finish (id, false) [], funext fun s => congrArg (fun e => e.act s) unit⟩

theorem sync : Plant.Decomposition.Synchronizing plant := by
  apply Plant.Decomposition.synchronizing_of_reset (s := .one false) wait
  exact ⟨Plan.finish (fun _ => false, true) [], funext (by rintro (_ | _) <;> rfl)⟩

/-- Once the second bit is gone, setting both bits to false and doing
nothing have the same result at the root. Their map parts still disagree. -/
theorem not_separated : ¬ Plant.SeparatesAt maxSplit.toDirect root := by
  let f : Map := fun _ => false
  let x := write f false
  let y := write id false
  let z := write id true
  intro h
  have eq := (h (x * z) (y * z) rfl).1
  rw [(maxSplit.parts (x := x) (y := z) ⟨f, rfl⟩ ⟨true, rfl⟩).1,
    (maxSplit.parts (x := y) (y := z) ⟨id, rfl⟩ ⟨true, rfl⟩).1] at eq
  exact (by decide : Store.two false false ≠ Store.two false true) eq

theorem no_physical_split :
    ¬ ∃ d : plant.Decomposition, d.first = maps ∧ d.flip.first = drops := by
  rintro ⟨d, l, r⟩
  exact not_separated (d.separatesAt maxSplit.toDirect l r root)

end Rati.Physics.Embedded.Discard

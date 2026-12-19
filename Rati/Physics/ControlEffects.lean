/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlBoundary
public import Rati.Physics.EditCost

/-!
# The monoid of locally implementable effects

Keep the entire final plant as a function of the initial plant. Price an
effect by the shortest common deadline for a single feedback circuit to
implement it. This gives the inputs to EditFactors.Cost.canonical without
choosing an edit alphabet or naming output sites.

An atom has a physical interpretation. In *every* fastest implementation,
at *every* interior tick, the circuit register must take at least two values
across the initial states. Otherwise the two parts can run independently.
-/

@[expose] public section

namespace Rati.Physics.Embedded

variable {S O A : Type} {P : Plant S O A} {k n : ℕ}

namespace Plan

theorem run_attach (P : Plant S O A) (p : Plan O A k) (f : List O → Plan O A n) (s : S) :
    (p.attach f).run P s = (f (p.readings P s)).run P (p.run P s) := by
  induction p generalizing f s with
  | done => rfl
  | step send next ih =>
    rw [attach, run, readings]
    exact ih _ (fun r => f (P.sense s :: r)) _

end Plan

namespace Plant

/-- Exact duration. Longer times need not be possible on a plant without
a wait command. The observer sees the final plant, not the register. -/
def Implements (P : Plant S O A) (n : ℕ) (f : S → S) : Prop :=
  ∃ p : Plan O A n, p.run P = f

theorem implements_iff (P : Plant S O A) (n : ℕ) (f : S → S) :
    P.Implements n f ↔ P.Can (fun s x => x = f s) n id Set.univ := by
  rw [can_iff_plan]
  simp only [Implements, id_eq, Set.mem_univ, forall_true_left, funext_iff]

theorem Implements.seq {f g : S → S} (h : P.Implements k f) (j : P.Implements n g) :
    P.Implements (k + n) (g ∘ f) := by
  obtain ⟨p, rfl⟩ := h
  obtain ⟨q, rfl⟩ := j
  rw [Nat.add_comm]
  exact ⟨p.attach (fun _ => q), funext fun s => Plan.run_attach ..⟩

/-- A local intervention, identified by its action at every start. -/
structure Effect (P : Plant S O A) where
  act : S → S
  possible : ∃ n, P.Implements n act

namespace Effect

@[ext] theorem ext {x y : P.Effect} (h : ∀ s, x.act s = y.act s) : x = y := by
  cases x
  cases y
  cases funext h
  rfl

def ofPlan (P : Plant S O A) (p : Plan O A n) : P.Effect :=
  ⟨p.run P, n, p, rfl⟩

instance : One P.Effect := ⟨ofPlan P .done⟩

/-- Multiplication is in execution order. Each part starts its own controller
on the current plant. -/
instance : Mul P.Effect where
  mul x y := ⟨y.act ∘ x.act, by
    obtain ⟨k, p⟩ := x.possible
    obtain ⟨n, q⟩ := y.possible
    exact ⟨k + n, p.seq q⟩⟩

instance : Monoid P.Effect where
  one_mul _ := rfl
  mul_one _ := rfl
  mul_assoc _ _ _ := rfl

@[simp] theorem one_act (s : S) : (1 : P.Effect).act s = s := rfl
@[simp] theorem mul_act (x y : P.Effect) (s : S) : (x * y).act s = y.act (x.act s) := rfl

open scoped Classical in
noncomputable def duration (x : P.Effect) := Nat.find x.possible

theorem fastest (x : P.Effect) : P.Implements x.duration x.act := by
  classical
  exact Nat.find_spec x.possible

theorem least (x : P.Effect) (h : P.Implements n x.act) : x.duration ≤ n := by
  classical
  exact Nat.find_min' x.possible h

theorem duration_zero (x : P.Effect) : x.duration = 0 ↔ x = 1 := by
  constructor
  · intro h
    have ok := x.fastest
    rw [h] at ok
    obtain ⟨p, eq⟩ := ok
    cases p
    exact ext fun s => (congrFun eq s).symm
  · rintro rfl
    exact Nat.eq_zero_of_le_zero (least _ ⟨.done, rfl⟩)

theorem subadd (x y : P.Effect) : (x * y).duration ≤ x.duration + y.duration :=
  (x * y).least (x.fastest.seq y.fastest)

end Effect

/-- Apply the cost-additive factorization theorem to the plant's actual
feedback effects, even without an identity command or finite alphabets. -/
noncomputable def cost (P : Plant S O A) : EditFactors.Cost P.Effect :=
  ⟨Effect.duration, Effect.duration_zero, Effect.subadd⟩

namespace Effect

/-- Only one register value is reached after k ticks. The plant carries
whatever information has been written into it by then. -/
def Reset (x : P.Effect) (k n : ℕ) : Prop :=
  ∃ p : Plan O A k, P.Through p id (fun s y => y = x.act s) Unit n

/-- Exactly the factorizations with the prescribed durations can run
through a singleton internal register at the boundary. -/
theorem reset_iff [Nonempty A] (x : P.Effect) (k n : ℕ) :
    x.Reset k n ↔ ∃ y z : P.Effect, y * z = x ∧ P.Implements k y.act ∧ P.Implements n z.act := by
  constructor
  · rintro ⟨p, through⟩
    obtain ⟨msg, _, viable⟩ := (P.through_iff ..).mp through
    obtain ⟨q, hq⟩ := (P.can_iff_plan ..).mp (viable ())
    exact ⟨ofPlan P p, ofPlan P q, ext fun s => hq s (Subsingleton.elim (msg s) ()),
      ⟨p, rfl⟩, ⟨q, rfl⟩⟩
  · rintro ⟨y, z, rfl, ⟨p, hp⟩, ⟨q, hq⟩⟩
    refine ⟨p, (P.through_iff ..).mpr ⟨fun _ => (), fun _ _ _ => rfl, fun _ =>
      (P.can_iff_plan ..).mpr ⟨q, fun s _ => ?_⟩⟩⟩
    rw [hq, hp]
    rfl

/-- Intrinsic elementary interventions are exactly the nonidentity ones
whose fastest executions must carry information across every interior tick. -/
theorem atom_iff [Nonempty A] (x : P.Effect) :
    P.cost.Atom x ↔ x ≠ 1 ∧
      ∀ k n, 0 < k → 0 < n → x.duration = k + n → ¬ x.Reset k n := by
  constructor
  · rintro ⟨ne, atom⟩
    refine ⟨ne, ?_⟩
    intro k n pos left eq reset
    obtain ⟨y, z, mul, hp, hq⟩ := (x.reset_iff k n).mp reset
    have ly := y.least hp
    have lz := z.least hq
    have sub := y.subadd z
    rw [mul] at sub
    have tight : x.duration = y.duration + z.duration := by omega
    rcases atom y z mul tight with rfl | rfl
    · have := (duration_zero (1 : P.Effect)).mpr rfl
      omega
    · have := (duration_zero (1 : P.Effect)).mpr rfl
      omega
  · rintro ⟨ne, no⟩
    refine ⟨ne, fun y z mul tight => ?_⟩
    by_cases hy : y = 1
    · exact .inl hy
    by_cases hz : z = 1
    · exact .inr hz
    have py := Nat.pos_of_ne_zero (mt y.duration_zero.mp hy)
    have pz := Nat.pos_of_ne_zero (mt z.duration_zero.mp hz)
    exact (no _ _ py pz tight ((x.reset_iff ..).mpr ⟨y, z, mul, y.fastest, z.fastest⟩)).elim

end Effect
end Plant
end Rati.Physics.Embedded

/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlResets
import Mathlib.Data.Fintype.Pi
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Finite controls can yield an intrinsic decomposition on an infinite plant

Assume any two states can be reached from some common start at equal times.
This lets us reconstruct each state selector by mixing pairs of raw commands.
Finite commands then give a finite center. Moreover k central components
require at least 2^k distinct commands.
-/

@[expose] public section

namespace Rati.Physics.Embedded.Plant

variable {S O A : Type} {P : Plant S O A}

/-- Both the start and the time may depend on the pair. -/
def CommonStart (P : Plant S O A) : Prop :=
  ∀ x y, ∃ (s : S) (n : ℕ) (p q : Plan O A n), p.run P s = x ∧ q.run P s = y

theorem Decomposition.Preparable.commonStart (h : Decomposition.Preparable P) : P.CommonStart := by
  intro x y
  obtain ⟨n, ⟨p, hp⟩, ⟨q, hq⟩⟩ := h y
  exact ⟨x, n, p, q, congrFun hp x, congrFun hq x⟩

namespace Decomposition

variable (d : P.Decomposition)

/-- Combine two commands independently of the sensor and current states. -/
def Mixer (f : A → A → A) : Prop :=
  ∀ a b x y, P.advance (d.pick x y) (f a b) = d.pick (P.advance x a) (P.advance y b)

theorem mixer : ∃ f, d.Mixer f := by
  have mixed := (d.on_sides.parallel d.sides_injective).uniform
  choose f ok using mixed
  have step (a : A) (x y : S) :
      P.advance (d.pick x y) a = d.pick (P.advance x a) (P.advance y a) :=
    d.preserve 1 (fun s => P.advance s a) ⟨Plan.finish a [], rfl⟩ x y
  refine ⟨f, fun a b x y => ?_⟩
  obtain ⟨l, r⟩ := ok a b (d.pick x y)
  have e := d.reconstruct (l false rfl) (r true (by simp))
  rwa [step a, step b, d.rect] at e

/-- Agreement at the level of command mixing propagates along two
trajectories, even when the two observations and continuations differ. -/
theorem Mixer.unique {d e : P.Decomposition} {f : A → A → A} (hd : d.Mixer f)
    (he : e.Mixer f) (reach : P.CommonStart) : d = e := by
  have along {n} (p q : Plan O A n) (x y : S) (eq : d.pick x y = e.pick x y) :
      d.pick (p.run P x) (q.run P y) = e.pick (p.run P x) (q.run P y) := by
    induction p generalizing x y with
    | done => cases q; exact eq
    | step a next ih =>
      cases q with
      | step b rest =>
        rw [Plan.run, Plan.run]
        apply ih
        rw [← hd, ← he, eq]
  apply ext
  intro x y
  obtain ⟨s, n, p, q, rfl, rfl⟩ := reach x y
  exact along p q s s ((d.diag s).trans (e.diag s).symm)

end Decomposition

namespace CommonStart

variable (reach : P.CommonStart)

include reach in
theorem finiteDecompositions [Finite A] : Finite P.Decomposition := by
  choose mix law using (fun d : P.Decomposition => d.mixer)
  apply Finite.of_injective mix
  intro d e same
  exact (law d).unique (same.symm ▸ law e) reach

include reach in
theorem finiteCenter [Finite A] : Finite P.Center := by
  let _ := reach.finiteDecompositions
  exact Finite.of_injective Center.split (fun _ _ e => Subtype.ext e)

include reach in
theorem choice (i : P.Factor) : ∃ (a b : A) (s : S),
    P.coordinate i (P.advance s a) ≠ P.coordinate i (P.advance s b) := by
  have some : ∃ x y, ¬ i.val.split.left x y := by
    by_contra! none
    exact i.property.ne_bot (Center.ext fun x y => (i.val.split.left_iff x y).mp (none x y))
  obtain ⟨x, y, diff⟩ := some
  obtain ⟨s, n, p, q, rfl, rfl⟩ := reach x y
  have step := ((P.autonomous_iff _).mp i.val.split.autonomous).1
  obtain ⟨w, a, b, ne⟩ := (step.live_iff s).mpr ⟨n, p, q, diff⟩
  exact ⟨a, b, _, ne⟩

include reach in
/-- Any list of distinct command effects in each component can be selected
independently by one raw command. -/
theorem capacity [Finite A] [Nonempty A] {K : Type} [Finite K]
    (offer : ∀ i : P.Factor, ∃ f : K → A, Function.Injective
      (fun k s => P.coordinate i (P.advance s (f k)))) :
    Nat.card K ^ Nat.card P.Factor ≤ Nat.card A := by
  classical
  let _ := reach.finiteCenter
  let R := P.moves (V := fun _ => S → S) P.coordinate
  have live : R.Nonempty := Set.range_nonempty _
  have single (i : P.Factor) : ControlFactors.Cut R {i} :=
    (P.uniformMix_iff _ _).mp (P.parallel_coordinates _).uniform
  choose f distinct using offer
  have combine (u : P.Factor → K) :
      (fun i t => P.coordinate i (P.advance t (f i (u i)))) ∈ R :=
    (ControlFactors.mem_iff_singletons (ControlFactors.finiteCharacter_of_finite R)
      live single _).mpr fun i => ⟨_, ⟨f i (u i), rfl⟩, rfl⟩
  choose cmd eq using combine
  have inj : Function.Injective cmd := by
    intro u v same
    funext i
    apply distinct i
    refine (congrFun (eq u) i).symm.trans ?_
    rw [same]
    exact congrFun (eq v) i
  simpa only [Nat.card_fun] using Nat.card_le_card_of_injective cmd inj

include reach in
/-- Even when the sensor alphabet and plant are infinite, all binary choices
across the canonical factors must fit into the raw command alphabet. -/
theorem command_bound [Finite A] [Nonempty A] :
    2 ^ Nat.card P.Factor ≤ Nat.card A := by
  rw [show 2 = Nat.card Bool by simp [Nat.card_eq_fintype_card]]
  apply reach.capacity
  intro i
  obtain ⟨a, b, s, diff⟩ := reach.choice i
  refine ⟨fun k => if k then a else b, ?_⟩
  intro u v eq
  cases u <;> cases v <;> try rfl
  · exact (diff (congrFun eq.symm s)).elim
  · exact (diff (congrFun eq s)).elim

end CommonStart

/-- With blind sensing, a raw command commuting locally with all the others
also commutes locally with every closed-loop program. -/
private theorem commute_plan (blind : ∀ s t, P.sense s = P.sense t)
    {r : Setoid S} (locality : P.Autonomous r) (a : A)
    (comm : ∀ b s, r (P.advance (P.advance s a) b) (P.advance (P.advance s b) a))
    {n : ℕ} (p : Plan O A n) (s : S) :
    r (p.run P (P.advance s a)) (P.advance (p.run P s) a) := by
  induction p generalizing s with
  | done => exact r.refl _
  | step send next ih =>
    rw [Plan.run, Plan.run, blind (P.advance s a) s]
    exact r.trans (locality _ (next _) _ _ (comm (send _) s)) (ih _ _)

/-- If arbitrary constant maps are implementable, no nontrivial coordinate
can have just one nonidentity command in addition to waiting. -/
theorem Resettable.noncommuting (h : P.Resettable) (wait : P.Implements 1 id)
    (blind : ∀ s t, P.sense s = P.sense t) (i : P.Factor) :
    ∃ (a b : A) (s : S), ¬ i.val.split.left (P.advance (P.advance s a) b)
      (P.advance (P.advance s b) a) := by
  by_contra! comm
  have rigid (a : A) (s : S) : i.val.split.left s (P.advance s a) := by
    obtain ⟨n, p, eq⟩ := h s
    have e := commute_plan blind i.val.split.autonomous a (comm a) p s
    rwa [eq] at e
  obtain ⟨a, b, s, diff⟩ := (h.preparable wait).commonStart.choice i
  exact diff (i.val.split.left.trans (i.val.split.left.symm (rigid a s)) (rigid b s))

/-- Three local command effects are necessary on every factor of a blind
resettable plant which can wait. The writing plant attains this bound. -/
theorem Resettable.command_bound [Finite A] [Nonempty A] (h : P.Resettable)
    (wait : P.Implements 1 id) (blind : ∀ s t, P.sense s = P.sense t) :
    3 ^ Nat.card P.Factor ≤ Nat.card A := by
  rw [show 3 = Nat.card (Fin 3) by simp]
  apply (h.preparable wait).commonStart.capacity
  intro i
  obtain ⟨a, b, s, diff⟩ := h.noncommuting wait blind i
  have loop := ((P.autonomous_iff _).mp i.val.split.autonomous).1
  let r := i.val.split.left
  have idle : ∃ c, ∀ t, P.advance t c = t := by
    obtain ⟨p, eq⟩ := wait
    cases p with
    | step send next =>
      refine ⟨send (P.sense s), fun t => ?_⟩
      have ok := congrFun eq t
      rw [Plan.run, blind t s] at ok
      cases e : next (P.sense s)
      rw [e] at ok
      exact ok
  obtain ⟨c, skip⟩ := idle
  let out (k : A) (t : S) := P.coordinate i (P.advance t k)
  have ab : out a ≠ out b := by
    intro eq
    exact diff (r.trans (loop _ _ (congrFun eq s) b) (r.symm (congrFun eq _)))
  have ac : out a ≠ out c := by
    intro eq
    have same (t : S) : r (P.advance t a) t := by
      have e := congrFun eq t
      simp only [out, skip] at e
      exact e
    exact diff (r.trans (loop _ _ (same s) b) (r.symm (same _)))
  have bc : out b ≠ out c := by
    intro eq
    have same (t : S) : r (P.advance t b) t := by
      have e := congrFun eq t
      simp only [out, skip] at e
      exact e
    exact diff (r.trans (same _) (r.symm (loop _ _ (same s) a)))
  let f : Fin 3 → A := Fin.cons a (Fin.cons b (fun _ => c))
  refine ⟨f, fun j k eq => ?_⟩
  change out (f j) = out (f k) at eq
  have table : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
  rcases table j with rfl | rfl | rfl <;> rcases table k with rfl | rfl | rfl <;>
    first | rfl | exact (ab eq).elim | exact (ac eq).elim | exact (bc eq).elim |
      exact (ab eq.symm).elim | exact (ac eq.symm).elim | exact (bc eq.symm).elim

end Rati.Physics.Embedded.Plant

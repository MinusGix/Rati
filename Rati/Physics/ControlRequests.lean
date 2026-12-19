/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlBoundary

/-!
# One installed program implementing a menu of requested interventions

Both the request and the context enter through physical states. A fixed prefix
processes the input and leaves the same plant state for a given context,
independently of the request. Only the internal register can carry further
information about the request. Its required size depends on whether the
prefix can also see the context.
-/

@[expose] public section

namespace Rati.Physics.Embedded.Plant

variable {S O A Q E : Type} {V : E → Type} {t : ℕ}
variable (P : Plant S O A) (p : Plan O A t) (load : Q → E → S) (read : (e : E) → S → V e)
  (target : Q → (e : E) → V e) (M : Type) (n : ℕ)

/-- A single program, installed before the request arrives, must handle
every request in every context. M bounds the reached register at tick t. -/
def Serves : Prop :=
  P.Through p (fun i : Q × E => load i.1 i.2)
    (fun i s => read i.2 s = target i.1 i.2) M n

variable [Nonempty A] [Nonempty M] {start : E → S}
  (clean : ∀ q e, p.run P (load q e) = start e)

include clean in
/-- Encode a message from the actual transcript. The suffix associated
with that message must be one available intervention on every context. -/
theorem serves_iff_cover :
    P.Serves p load read target M n ↔
    ∃ (msg : Q × E → M) (out : M → (e : E) → V e),
      Function.FactorsThrough msg (fun i => p.readings P (load i.1 i.2)) ∧
      (∀ m, out m ∈ P.menu n start read) ∧ ∀ q e, out (msg (q, e)) e = target q e := by
  rw [Serves, through_iff]
  constructor
  · rintro ⟨msg, visible, ok⟩
    choose suffix good using fun m => (P.can_iff_plan ..).mp (ok m)
    refine ⟨msg, fun m e => read e ((suffix m).run P (start e)), visible,
      fun m => ⟨suffix m, rfl⟩, fun q e => ?_⟩
    simpa only [Function.comp_apply, clean] using good (msg (q, e)) (q, e) rfl
  · rintro ⟨msg, out, visible, mem, correct⟩
    refine ⟨msg, visible, fun m => ?_⟩
    obtain ⟨suffix, ok⟩ := mem m
    refine (P.can_iff_plan ..).mpr ⟨suffix, ?_⟩
    rintro ⟨q, e⟩ (eq : msg (q, e) = m)
    subst m
    simpa only [Function.comp_apply, clean] using
      (congrFun ok e).trans (correct q e)

include clean in
/-- When the prefix identifies the trial completely, the exact memory
criterion is a cover of the requested entries by attainable responses. -/
theorem serves_iff_injective
    (seen : Function.Injective (fun i : Q × E => p.readings P (load i.1 i.2))) :
    P.Serves p load read target M n ↔
    ∃ out : M → (e : E) → V e, (∀ m, out m ∈ P.menu n start read) ∧
      ∀ q e, ∃ m, out m e = target q e := by
  rw [serves_iff_cover P p load read target M n clean]
  constructor
  · rintro ⟨msg, out, _, mem, ok⟩
    exact ⟨out, mem, fun q e => ⟨msg (q, e), ok q e⟩⟩
  · rintro ⟨out, mem, ok⟩
    choose msg good using ok
    exact ⟨fun i => msg i.1 i.2, out,
      fun _ _ eq => congrArg (fun i : Q × E => msg i.1 i.2) (seen eq), mem, good⟩

private theorem pack {X Y Z : Type} (f : X → Y) (g : X → Z)
    (h : Function.FactorsThrough f g) : Nonempty (Set.range f ↪ Z) := by
  choose rep hit using fun y : Set.range f => y.property
  exact ⟨⟨g ∘ rep, fun a b eq =>
    Subtype.ext ((hit a).symm.trans ((h eq).trans (hit b)))⟩⟩

include clean in
/-- Different results in any one context always need different messages. -/
theorem Serves.value_bound (h : P.Serves p load read target M n) (e : E) :
    Nonempty (Set.range (fun q => target q e) ↪ M) := by
  obtain ⟨msg, out, _, _, ok⟩ := (P.serves_iff_cover p load read target M n clean).mp h
  apply pack _ (fun q => msg (q, e))
  exact fun i j eq => (ok i e).symm.trans
    ((congrArg (fun m => out m e) eq).trans (ok j e))

variable [Nonempty E] {signal : Q → List O}
  (hidden : ∀ q e, p.readings P (load q e) = signal q)

include clean hidden in
/-- If the prefix cannot distinguish contexts for a given request, it must
store the entire requested behavior. Equivalent requests can share a slot. -/
theorem serves_iff :
    P.Serves p load read target M n ↔
      (∀ q, target q ∈ P.menu n start read) ∧ Function.FactorsThrough target signal ∧
      Nonempty (Set.range target ↪ M) := by
  rw [serves_iff_cover P p load read target M n clean]
  constructor
  · rintro ⟨msg, out, visible, mem, ok⟩
    obtain ⟨e₀⟩ := ‹Nonempty E›
    let slot (q : Q) := msg (q, e₀)
    have eq (q) : target q = out (slot q) := by
      funext e
      have same : msg (q, e) = slot q :=
        @visible (q, e) (q, e₀) ((hidden q e).trans (hidden q e₀).symm)
      rw [← ok q e, same]
    have encoded : Function.FactorsThrough target slot :=
      fun i j same => (eq i).trans ((congrArg out same).trans (eq j).symm)
    refine ⟨fun q => by rw [eq]; exact mem _, ?_, pack target slot encoded⟩
    exact fun i j same => encoded (@visible (i, e₀) (j, e₀)
      ((hidden i e₀).trans (same.trans (hidden j e₀).symm)))
  · rintro ⟨mem, visible, ⟨store⟩⟩
    let slot (q : Q) := store ⟨target q, q, rfl⟩
    have fill (m) : ∃ x ∈ P.menu n start read, ∀ q, slot q = m → x = target q := by
      by_cases used : ∃ q, slot q = m
      · obtain ⟨q, rfl⟩ := used
        exact ⟨_, mem q, fun r eq => congrArg Subtype.val (store.injective eq.symm)⟩
      · obtain ⟨x, hx⟩ := P.menu_nonempty n start read
        exact ⟨x, hx, fun q eq => (used ⟨q, eq⟩).elim⟩
    choose out good correct using fill
    refine ⟨fun i => slot i.1, out, ?_, good, fun q e => congrFun (correct _ q rfl) e⟩
    intro i j same
    have eq := @visible i.1 j.1 ((hidden _ _).symm.trans (same.trans (hidden _ _)))
    exact congrArg store (Subtype.ext eq)

include clean hidden in
/-- The load states themselves must have room for both the requested
behavior and the surviving physical context. -/
theorem Serves.state_bound (h : P.Serves p load read target M n) :
    Nonempty ((Set.range target × Set.range start) ↪ S) := by
  have seen := ((P.serves_iff p load read target M n clean hidden).mp h).2.1
  choose request get using fun f : Set.range target => f.property
  choose context recover using fun x : Set.range start => x.property
  refine ⟨⟨fun i => load (request i.1) (context i.2), ?_⟩⟩
  rintro ⟨a, s⟩ ⟨b, t⟩ eq
  change load (request a) (context s) = load (request b) (context t) at eq
  have histories := congrArg (p.readings P) eq
  rw [hidden, hidden] at histories
  have states := congrArg (p.run P) eq
  rw [clean, clean] at states
  exact Prod.ext (Subtype.ext ((get a).symm.trans ((seen histories).trans (get b))))
    (Subtype.ext ((recover s).symm.trans (states.trans (recover t))))

end Rati.Physics.Embedded.Plant

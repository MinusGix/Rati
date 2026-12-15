/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
module

public import Rati.Physics.Experiment

/-!
# Physical traces as communication

An action leaves one of several possible observations. All observations
allowed by that action must be handled, without a probability law. A
response may be an entire adaptive program for future questions.
-/

@[expose] public section

namespace Rati.Physics

/-- A physical channel with at least one possible observation for each action. -/
structure Trace (A O : Type) where
  possible : A → O → Prop
  total : ∀ a, ∃ o, possible a o

namespace Trace

variable {A O P E M D : Type} (T : Trace A O)

def Confusable (a b : A) : Prop := ∃ o, T.possible a o ∧ T.possible b o

def Recoverable : Prop := ∃ read : O → A, ∀ a o, T.possible a o → read o = a

/-- The memory and the trace are the only information passed to the decoder.
The writer and the memory encoder both see the original context. -/
def Supports (write : E → A) (store : E → M) (good : E → D → Prop) : Prop :=
  ∃ read : M → O → D, ∀ e o, T.possible (write e) o → good e (read (store e) o)

/-- Every observation cell must have a common acceptable response. -/
theorem supports_iff (write : E → A) (store : E → M) (good : E → D → Prop) :
    T.Supports write store good ↔
      ∀ m o, ∃ d, ∀ e, store e = m → T.possible (write e) o → good e d := by
  constructor
  · rintro ⟨read, ok⟩ m o
    refine ⟨read m o, ?_⟩
    rintro e rfl h
    exact ok e o h
  · intro h
    exact ⟨fun m o => Classical.choose (h m o),
      fun e o => Classical.choose_spec (h (store e) o) e rfl⟩

/-- With a common possible observation a trace is dispensable. -/
theorem supports_hidden (lost : ∃ o, ∀ a, T.possible a o)
    (write : E → A) (store : E → M) (good : E → D → Prop) :
    T.Supports write store good ↔ ∃ read : M → D, ∀ e, good e (read (store e)) := by
  obtain ⟨o, ho⟩ := lost
  constructor
  · rintro ⟨read, ok⟩
    exact ⟨fun m => read m o, fun e => ok e o (ho _)⟩
  · rintro ⟨read, ok⟩
    exact ⟨fun m _ => read m, fun e _ _ => ok e⟩

theorem supports_visible (intact : T.Recoverable)
    (write : E → A) (store : E → M) (good : E → D → Prop) :
    T.Supports write store good ↔ ∃ read : M → A → D, ∀ e, good e (read (store e) (write e)) := by
  constructor
  · rintro ⟨read, ok⟩
    exact ⟨fun m a => read m (Classical.choose (T.total a)),
      fun e => ok e _ (Classical.choose_spec (T.total _))⟩
  · rintro ⟨read, ok⟩
    obtain ⟨recover, h⟩ := intact
    exact ⟨fun m o => read m (recover o), fun e o ho => by simpa [h _ _ ho] using ok e⟩

/-- A later circuit sees only the intermediate observation and chooses
what to write to the next channel. -/
def relay {B : Type} (f : O → B) (U : Trace B P) : Trace A P where
  possible a p := ∃ o, T.possible a o ∧ U.possible (f o) p
  total a := by
    obtain ⟨o, ho⟩ := T.total a
    obtain ⟨p, hp⟩ := U.total (f o)
    exact ⟨p, o, ho, hp⟩

/-- No circuit downstream of a shared observation can undo that ambiguity. -/
theorem confusable_relay {a b : A} (h : T.Confusable a b) {B : Type} (f : O → B)
    (U : Trace B P) : (T.relay f U).Confusable a b := by
  obtain ⟨o, ha, hb⟩ := h
  obtain ⟨p, hp⟩ := U.total (f o)
  exact ⟨p, ⟨o, ha, hp⟩, o, hb, hp⟩

/-- The same action is observed several times. Here every combination of
locally possible reports is allowed, with no shared constraint on failures. -/
def batch {J : Type} (links : J → Trace A O) : Trace A (J → O) where
  possible a observations := ∀ j, (links j).possible a (observations j)
  total a := ⟨fun j => Classical.choose ((links j).total a),
    fun j => Classical.choose_spec ((links j).total a)⟩

section Binary
variable (C : Trace Bool O)

theorem recoverable_iff : C.Recoverable ↔ ¬ C.Confusable false true := by
  classical
  constructor
  · rintro ⟨read, ok⟩ ⟨o, hf, ht⟩
    exact Bool.false_ne_true ((ok false o hf).symm.trans (ok true o ht))
  · intro h
    refine ⟨fun o => decide (C.possible true o), ?_⟩
    rintro (_ | _) o ho
    · exact decide_eq_false (fun ht => h ⟨o, ho, ht⟩)
    · exact decide_eq_true ho

theorem common_iff : (∃ o, ∀ b, C.possible b o) ↔ ¬ C.Recoverable := by
  rw [recoverable_iff, not_not]
  constructor
  · rintro ⟨o, h⟩
    exact ⟨o, h false, h true⟩
  · rintro ⟨o, hf, ht⟩
    exact ⟨o, by rintro (_ | _) <;> assumption⟩

/-- Pooling individually ambiguous binary channels helps only if some
combinations of their reports are ruled out by the physics. -/
theorem batch_iff {J : Type} (links : J → Trace Bool O) :
    (batch links).Recoverable ↔ ∃ j, (links j).Recoverable := by
  constructor
  · intro h
    by_contra! lost
    apply (batch links).common_iff.mp _ h
    have ambiguous (j) := (links j).common_iff.mpr (lost j)
    exact ⟨fun j => Classical.choose (ambiguous j),
      fun b j => Classical.choose_spec (ambiguous j) b⟩
  · rintro ⟨j, read, h⟩
    exact ⟨fun obs => read (obs j), fun b obs ok => h b (obs j) (ok j)⟩

/-- A relay with a single Boolean output can preserve a bit exactly iff
both links can. The second link sees only the rewritten bit. -/
theorem relay_iff (U : Trace Bool P) :
    (∃ f, (C.relay f U).Recoverable) ↔ C.Recoverable ∧ U.Recoverable := by
  constructor
  · rintro ⟨f, ok⟩
    constructor
    · exact C.recoverable_iff.mpr fun h =>
        (C.relay f U).recoverable_iff.mp ok (C.confusable_relay h f U)
    · by_contra bad
      obtain ⟨p, hp⟩ := U.common_iff.mpr bad
      apply (C.relay f U).common_iff.mp _ ok
      refine ⟨p, fun b => ?_⟩
      obtain ⟨o, ho⟩ := C.total b
      exact ⟨o, ho, hp _⟩
  · rintro ⟨⟨f, hf⟩, g, hg⟩
    refine ⟨f, g, ?_⟩
    rintro b p ⟨o, ho, hp⟩
    exact (hg _ _ hp).trans (hf _ _ ho)

end Binary

end Trace
end Rati.Physics

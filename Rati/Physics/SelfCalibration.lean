/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
module

public import Rati.Physics.Trace

/-!
# Can a reader diagnose a change of convention from the world?

The reader inherits raw bits written using one unknown binary convention.
It can retain a summary of the bits, but has no independent record of the
old setting. A trace specifies the observations allowed by each actual past.
-/

@[expose] public section

namespace Rati.Physics.Calibration

abbrev Pattern (I : Type) := I → Bool

variable {I M O Q V : Type}

/-- The same inversion convention applies to the entire archive. -/
def interpret (key : Bool) (raw : Pattern I) : Pattern I := fun i => raw i ^^ key

@[simp] theorem interpret_false (x : Pattern I) : interpret false x = x := by
  funext i
  simp [interpret]

@[simp] theorem interpret_twice (k : Bool) (x : Pattern I) : interpret k (interpret k x) = x := by
  funext i
  cases k <;> simp [interpret]

/-- What could have happened, given the raw archive, the current setting
and the observation? The proposed answer d says whether the setting changed. -/
def Permits (T : Trace (Pattern I) O) (raw : Pattern I) (now : Bool) (o : O) (d : Bool) : Prop :=
  ∃ old, (old ^^ now) = d ∧ T.possible (interpret old raw) o

theorem permits_iff (T : Trace (Pattern I) O) (raw : Pattern I) (now : Bool) (o : O) (d : Bool) :
    Permits T raw now o d ↔ T.possible (interpret (d ^^ now) raw) o := by
  constructor
  · rintro ⟨old, rfl, h⟩
    simpa using h
  · exact fun h => ⟨d ^^ now, by simp, h⟩

/-- The summary is formed from the physical bits alone. The current
convention and the new evidence are available at diagnosis time. -/
def Calibrates (T : Trace (Pattern I) O) (store : Pattern I → M) : Prop :=
  ∃ read : M → Bool → O → Bool, ∀ raw old now o,
    T.possible (interpret old raw) o → read (store raw) now o = (old ^^ now)

/-- A summary is safe exactly when no two of its possible archives,
read in opposite conventions, can generate the same later evidence. -/
theorem calibrates_iff (T : Trace (Pattern I) O) (store : Pattern I → M) :
    Calibrates T store ↔
      ∀ x y, store x = store y → ¬ T.Confusable x (interpret true y) := by
  classical
  constructor
  · rintro ⟨read, ok⟩ x y eq ⟨o, hx, hy⟩
    have a := ok x false false o (by simpa using hx)
    have b := ok y true false o hy
    rw [eq, b] at a
    contradiction
  · intro sep
    let positive (m : M) (o : O) := ∃ y, store y = m ∧ T.possible (interpret true y) o
    refine ⟨fun m now o => decide (positive m o) ^^ now, ?_⟩
    rintro x (_ | _) now o hx <;> dsimp only
    · have no : ¬positive (store x) o := by
        rintro ⟨y, eq, hy⟩
        exact sep x y eq.symm ⟨o, by simpa using hx, hy⟩
      rw [decide_eq_false no]
    · rw [decide_eq_true (show positive (store x) o from ⟨x, rfl, hx⟩)]

theorem full_iff (T : Trace (Pattern I) O) :
    Calibrates T id ↔ ∀ x, ¬ T.Confusable x (interpret true x) := by
  rw [calibrates_iff]
  exact ⟨fun h x => h x x rfl, fun h x y eq => by change x = y at eq; subst y; exact h x⟩

/-- Reinstating the old response table needs exactly the information for
calibration unless the two conventions already give identical tables. -/
theorem restore_iff (T : Trace (Pattern I) O) (store : Pattern I → M) (table : Bool → V) :
    (∃ restore : M → Bool → O → V, ∀ raw old now o,
      T.possible (interpret old raw) o → restore (store raw) now o = table old) ↔
      table false = table true ∨ Calibrates T store := by
  constructor
  · rintro ⟨restore, ok⟩
    by_cases same : table false = table true
    · exact Or.inl same
    right
    apply (calibrates_iff _ _).mpr
    rintro x y eq ⟨o, hx, hy⟩
    have a := ok x false false o (by simpa using hx)
    exact same (a.symm.trans (by rw [eq]; exact ok y true false o hy))
  · rintro (same | ⟨read, ok⟩)
    · exact ⟨fun _ _ _ => table false, by rintro _ (_ | _) _ _ _ <;> first | rfl | exact same⟩
    · refine ⟨fun m now o => table (read m now o ^^ now), ?_⟩
      intro raw old now o ho
      simp [ok raw old now o ho]

/-- After two histories merge at a complete physical state, any further
test whose responses depend only on that state preserves the ambiguity.
The test can choose later queries in light of earlier replies. -/
theorem after_merge {T : Trace (Pattern I) O} {x : Pattern I}
    (lost : T.Confusable x (interpret true x)) (X : Experiment Q O V)
    (store : Pattern I → M) :
    ¬ ∃ plan : M → Bool → O → Experiment.Test Q V Bool, ∀ raw old now o,
      T.possible (interpret old raw) o →
      X.conduct o (plan (store raw) now o) = (old ^^ now) := by
  rintro ⟨plan, ok⟩
  exact (calibrates_iff T store).mp ⟨fun m k o => X.conduct o (plan m k o), ok⟩ x x rfl lost

/-- Retaining enough to detect drift can be cheaper than reconstructing
the past. With the full record, successful calibration also recovers it. -/
theorem recover_past {T : Trace (Pattern I) O} (ok : Calibrates T id) :
    ∃ read : Pattern I → Bool → O → Pattern I, ∀ raw old now o,
      T.possible (interpret old raw) o → read raw now o = interpret old raw := by
  obtain ⟨detect, h⟩ := ok
  refine ⟨fun raw now o => interpret (detect raw now o ^^ now) raw, ?_⟩
  intro raw old now o ho
  simp only [id_eq] at h
  simp [h raw old now o ho]

end Rati.Physics.Calibration

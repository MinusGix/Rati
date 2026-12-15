/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
module

public import Rati.Physics.CalibrationMemory

/-!
# A change in the world can reveal the meaning of memory

An old switch left a physical connection. A new signal has an arbitrary
baseline. Driving the input through the connection inverts the signal
exactly if the old switch was on. The offset is shared across the run.
-/

@[expose] public section

namespace Rati.Physics.Calibration.Probe

variable {J M : Type}

/-- The input can be controlled, or follow a known schedule. -/
def signal (schedule : J → Bool) (past baseline : Bool) : Pattern J :=
  fun t => if schedule t then baseline ^^ past else baseline

section Schedule

variable [Fintype J] (schedule : J → Bool) (faults : ℕ)

/-- Each run has one unknown baseline and at most faults corrupted readings. -/
def trace : Trace (Pattern Unit) (Pattern J) where
  possible x y := ∃ b, hammingDist (signal schedule (x ()) b) y ≤ faults
  total x := ⟨signal schedule (x ()) false, false, by simp⟩

def count (schedule : J → Bool) (on : Bool) :=
  (Finset.univ.filter fun t => schedule t = on).card

/-- Opposite switch values disagree on all driven ticks if the baselines
match, and on all undriven ticks if the baselines differ. -/
theorem distance (a b c : Bool) :
    hammingDist (signal schedule a b) (signal schedule (!a) c) = count schedule (b == c) := by
  unfold hammingDist count
  congr 1
  ext t
  cases h : schedule t <;> cases a <;> cases b <;> cases c <;> simp [signal, h]

theorem trace_iff :
    Calibrates (trace schedule faults) id ↔ ∀ on, 2 * faults < count schedule on := by
  rw [full_iff]
  constructor
  · intro ok on
    by_contra! small
    let x : Pattern Unit := fun _ => false
    have near : hammingDist (signal schedule false true) (signal schedule (!false) on) ≤
        2 * faults := by
      rw [distance]
      cases on <;> exact small
    obtain ⟨y, ha, hb⟩ := (overlap_iff faults _ _).mpr near
    exact ok x ⟨y, ⟨true, ha⟩, ⟨on, hb⟩⟩
  · rintro enough x ⟨y, ⟨b, ha⟩, ⟨c, hb⟩⟩
    have eq : interpret true x () = !(x ()) := by simp [interpret]
    rw [eq] at hb
    have close := (overlap_iff faults (signal schedule (x ()) b)
      (signal schedule (!(x ())) c)).mp ⟨y, ha, hb⟩
    rw [distance] at close
    exact (enough _).not_ge close

/-- Repeating one setting, even without corruption, cannot identify the past. -/
theorem constant_fails (on : Bool) : ¬ Calibrates (trace (fun _ : J => on) faults) id := by
  rw [trace_iff]
  intro h
  specialize h (!on)
  cases on <;> simp [count] at h

/-- An executable decoder. Take a majority separately for each setting. -/
def level (y : Pattern J) (on : Bool) : Bool :=
  decide (faults < (Finset.univ.filter fun t => schedule t = on ∧ y t = true).card)

private theorem level_correct {y : Pattern J} {a b : Bool}
    (enough : ∀ on, 2 * faults < count schedule on)
    (ok : hammingDist (signal schedule a b) y ≤ faults) (on : Bool) :
    level schedule faults y on = (if on then b ^^ a else b) := by
  let S := Finset.univ.filter fun t => schedule t = on
  let H := Finset.univ.filter fun t => schedule t = on ∧ y t = true
  have large : 2 * faults < S.card := enough on
  change decide (faults < H.card) = _
  cases e : (if on then b ^^ a else b) with
  | false =>
    apply decide_eq_false
    apply not_lt.mpr
    apply le_trans _ ok
    apply Finset.card_le_card
    intro t ht
    obtain ⟨u, h, p⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨u, by simp [signal, h, e, p]⟩
  | true =>
    classical
    have sub : H ⊆ S := fun t ht =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2.1⟩
    have small : (S \ H).card ≤ faults := by
      apply le_trans _ ok
      apply Finset.card_le_card
      intro t ht
      obtain ⟨hs, no⟩ := Finset.mem_sdiff.mp ht
      obtain ⟨u, h⟩ := Finset.mem_filter.mp hs
      refine Finset.mem_filter.mpr ⟨u, fun eq => no ?_⟩
      exact Finset.mem_filter.mpr ⟨u, h, by simpa [signal, h, e] using eq.symm⟩
    rw [Finset.card_sdiff_of_subset sub] at small
    exact decide_eq_true (by omega)

def diagnose (raw now : Bool) (y : Pattern J) : Bool :=
  ((raw ^^ now) ^^ level schedule faults y false) ^^ level schedule faults y true

theorem diagnose_correct (enough : ∀ on, 2 * faults < count schedule on)
    (raw : Pattern Unit) (old now : Bool) (y : Pattern J)
    (ok : (trace schedule faults).possible (interpret old raw) y) :
    diagnose schedule faults (raw ()) now y = (old ^^ now) := by
  obtain ⟨b, hb⟩ := ok
  unfold diagnose
  rw [level_correct schedule faults enough hb, level_correct schedule faults enough hb]
  unfold interpret
  cases raw () <;> cases b <;> cases old <;> cases now <;> rfl

end Schedule

/-- Noiseless two-tick experiment. The first input to store is the archive
read under today's convention. The second is the initial signal. -/
def Works (store : Bool → Bool → M) : Prop :=
  ∃ finish : M → Bool → Bool, ∀ past drift baseline,
    finish (store (past ^^ drift) baseline) (baseline ^^ past) = drift

/-- The reader must preserve the predicted second signal assuming no drift.
This bit alone suffices, even after forgetting both inputs. -/
theorem works_iff (store : Bool → Bool → M) :
    Works store ↔ ∀ x b u c, store x b = store u c → (x ^^ b) = (u ^^ c) := by
  classical
  constructor
  · rintro ⟨finish, ok⟩ x b u c eq
    have recover (x b : Bool) : finish (store x b) false = (x ^^ b) := by
      simpa [Bool.xor_comm, Bool.xor_left_comm, Bool.xor_assoc] using ok b (x ^^ b) b
    rw [← recover x b, ← recover u c, eq]
  · intro sep
    let pred (m : M) := ∃ x b, store x b = m ∧ (x ^^ b) = true
    refine ⟨fun m y => decide (pred m) ^^ y, ?_⟩
    have eq (x b : Bool) : decide (pred (store x b)) = (x ^^ b) := by
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq]
      exact ⟨by rintro ⟨u, c, same, yes⟩; exact (sep _ _ _ _ same).symm.trans yes,
        fun yes => ⟨x, b, rfl, yes⟩⟩
    intro past drift baseline
    dsimp only
    rw [eq]
    cases past <;> cases drift <;> cases baseline <;> rfl

theorem prediction_works : Works (fun x b => x ^^ b) :=
  (works_iff _).mpr fun _ _ _ _ eq => eq

end Rati.Physics.Calibration.Probe

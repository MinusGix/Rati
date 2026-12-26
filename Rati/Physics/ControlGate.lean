/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlEffects

/-!
# Elementary local interventions can be arbitrarily long

A countdown gate erases its datum on each locked tick. Once the counter
reaches zero the circuit can write a datum. Restore the original datum at
the first common deadline, from every initial state. The controller has
full observation throughout.
-/

@[expose] public section

namespace Rati.Physics.Embedded.Gate

variable {D M : Type} {k n t : ℕ}

abbrev Cell (D : Type) (t : ℕ) := Fin (t + 1) × D

variable (blank : D)

def gate (t : ℕ) : Plant (Cell D t) (Cell D t) D where
  sense := id
  advance s a := (⟨s.1.val - 1, by omega⟩, if s.1.val ≤ 1 then a else blank)

def restore (s : Cell D t) : Cell D t := (0, s.2)

private def repeatWrite (d : D) (n : ℕ) : Plan (Cell D t) D n :=
  Plan.fixed (fun _ => d)

theorem remaining (p : Plan (Cell D t) D n) (s : Cell D t) :
    (p.run (gate blank t) s).1.val = s.1.val - n := by
  induction p generalizing s with
  | done => rfl
  | step send next ih =>
    rw [Plan.run, ih]
    simp only [gate, id_eq]
    omega

/-- Every intermediate plant from a maximal countdown looks the same,
whatever the initial datum and the chosen prefix. -/
theorem erased (p : Plan (Cell D t) D k) (d : D) (pos : 0 < k) (locked : k < t) :
    (p.run (gate blank t) (Fin.last t, d)).2 = blank := by
  suffices ∀ j, ∀ q : Plan (Cell D t) D j, ∀ s, 0 < j → j < s.1.val →
      (q.run (gate blank t) s).2 = blank from
    this k p _ pos locked
  intro j q
  induction q with
  | done => intros; omega
  | @step l send next ih =>
    intro s _ h
    rw [Plan.run]
    cases l with
    | zero =>
      cases next ((gate blank t).sense s)
      simp [Plan.run, gate, show ¬s.1.val ≤ 1 by omega]
    | succ l =>
      exact ih _ _ (by omega) (by simp only [gate]; omega)

private theorem written (d : D) (s : Cell D t) (pos : 0 < n) (ready : s.1.val ≤ n) :
    (repeatWrite d n).run (gate blank t) s = (0, d) := by
  induction n generalizing s with
  | zero => omega
  | succ n ih =>
    change (repeatWrite d n).run (gate blank t) ((gate blank t).advance s d) = _
    cases n with
    | zero =>
      apply Prod.ext
      · apply Fin.ext
        change s.1.val - 1 = 0
        omega
      · exact ite_eq_left ready
    | succ n => exact ih _ (by omega) (by simp only [gate]; omega)

theorem achieve (pos : 0 < t) : (gate blank t).Implements t restore := by
  refine ⟨Plan.select (fun s : Cell D t => repeatWrite s.2 t), ?_⟩
  funext s
  rw [Plan.run_select]
  exact written blank _ s pos (by omega)

def operation (t : ℕ) (pos : 0 < t) : (gate blank t).Effect :=
  ⟨restore, t, achieve blank pos⟩

/-- The shortest common deadline is exactly the longest countdown. -/
theorem duration (pos : 0 < t) : (operation blank t pos).duration = t := by
  have lower {n : ℕ} (p : Plan (Cell D t) D n) (h : p.run (gate blank t) = restore) : t ≤ n := by
    have countdown := remaining blank p (Fin.last t, blank)
    rw [h] at countdown
    change 0 = t - n at countdown
    omega
  apply le_antisymm
  · exact Plant.Effect.least _ (achieve blank pos)
  · obtain ⟨p, eq⟩ := (operation blank t pos).fastest
    exact lower p eq

/-- Sharp information requirement at every interior boundary. The number
of distinct reached register values must accommodate the full datum. -/
theorem through_iff [Nonempty M] (early : 0 < k) (late : 0 < n) (total : t = k + n) :
    (∃ p : Plan (Cell D t) D k, (gate blank t).Through p id
      (fun s y => y = restore s) M n) ↔ Nonempty (D ↪ M) := by
  let _ : Nonempty D := ⟨blank⟩
  constructor
  · rintro ⟨p, pass⟩
    obtain ⟨msg, _, can⟩ := ((gate blank t).through_iff ..).mp pass
    let first (d : D) : Cell D t := (Fin.last t, d)
    refine ⟨⟨fun d => msg (first d), fun a b same => ?_⟩⟩
    have collapse : p.run (gate blank t) (first a) = p.run (gate blank t) (first b) := by
      apply Prod.ext
      · apply Fin.ext
        rw [remaining, remaining]
      · exact (erased blank p a early (by omega)).trans (erased blank p b early (by omega)).symm
    obtain ⟨q, hit⟩ := ((gate blank t).can_iff_plan ..).mp (can (msg (first b)))
    have ha := hit (first a) same
    have hb := hit (first b) rfl
    simp only [Function.comp_apply, id_eq, collapse] at ha hb
    exact congrArg Prod.snd (ha.symm.trans hb)
  · rintro ⟨e⟩
    let p : Plan (Cell D t) D k := repeatWrite blank k
    refine ⟨p, ((gate blank t).through_iff ..).mpr ⟨fun s => e s.2, ?_, ?_⟩⟩
    · intro s u eq
      cases k with
      | zero => omega
      | succ k =>
        simp only [p, Function.comp_apply, id_eq, repeatWrite, Plan.fixed, Plan.readings,
          gate, List.cons.injEq] at eq
        rw [eq.1]
    · intro m
      refine ((gate blank t).can_iff_plan ..).mpr
        ⟨repeatWrite (Function.invFun e m) n, fun s hs => ?_⟩
      change e s.2 = m at hs
      rw [← hs, Function.leftInverse_invFun e.injective, Function.comp_apply, id_eq]
      apply written blank s.2 _ late
      rw [remaining]
      omega

/-- The gate gives time atoms of unbounded duration, even on finite fully
observed plants when D is a finite alphabet. -/
theorem atom [Nontrivial D] (pos : 0 < t) :
    (gate blank t).cost.Atom (operation blank t pos) := by
  rw [Plant.Effect.atom_iff]
  refine ⟨mt (Plant.Effect.duration_zero _).mpr (by rw [duration]; omega), ?_⟩
  intro k n early late total pass
  rw [duration] at total
  obtain ⟨e⟩ := (through_iff blank early late total (M := Unit)).mp pass
  obtain ⟨x, y, ne⟩ := exists_pair_ne D
  exact ne (e.injective (Subsingleton.elim _ _))

end Rati.Physics.Embedded.Gate

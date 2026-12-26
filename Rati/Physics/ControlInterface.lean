/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlSimulation
public import Rati.Physics.ControlMemory

/-!
# Which control interface is forced by a closed transition law?

Fix only a proposed division into a local register and its surroundings.
We know one autonomous step on their product, for all input pairs. A
presentation by a controller and a plant must reproduce this law everywhere.

The coarsest possible sensor records the next-register function of the
current register. Take current register values as command names. This
presentation has the least timed control menu among all presentations.
It is a lower bound on the powers available under controller *replacement*.
Whether initializing the actual register can realize them is a separate test.
-/

@[expose] public section

namespace Rati.Physics.Embedded

/-- All local state is in M. In particular there is no unmodeled persistent
state in a hidden actuator or in the controller. -/
structure ClosedSystem (M S : Type) where
  step : M × S → M × S

namespace ClosedSystem

variable {M S O A I : Type} (F : ClosedSystem M S)

/-- Columns of the local update table. -/
def signal (s : S) (m : M) := (F.step (m, s)).1

/-- Rows of the update of the surroundings. -/
def act (s : S) (m : M) := (F.step (m, s)).2

/-- A candidate sensor with the actuator rows supplied by the dynamics. -/
def usingSensor (sense : S → O) : Plant S O M := ⟨sense, F.act⟩

/-- The least presentation. The reading is a mathematical label for a
class of states and need not literally store a function in hardware. -/
def induced : Plant S (M → M) M := F.usingSensor F.signal

/-- This controller simply transmits its own current state. -/
def original (M : Type) : Table M (M → M) M := fun m o => (m, o m)

/-- The diagram must commute at every pair of a register and a plant state.
The register update and the external effect must use the same pre-tick reading. -/
def Realizes (P : Plant S O A) (code : Table M O A) : Prop :=
  ∀ m s, let v := code m (P.sense s)
         (v.2, P.advance s v.1) = F.step (m, s)

def Presents (P : Plant S O A) : Prop := ∃ code, F.Realizes P code

theorem original_realizes : F.Realizes F.induced (original M) := fun _ _ => rfl

theorem presents_induced : F.Presents F.induced := ⟨_, F.original_realizes⟩

variable {F} {P : Plant S O A} {code : Table M O A}

theorem Realizes.update (h : F.Realizes P code) (m : M) (s : S) :
    (code m (P.sense s)).2 = F.signal s m := congrArg Prod.fst (h m s)

theorem Realizes.action (h : F.Realizes P code) (m : M) (s : S) :
    P.advance s (code m (P.sense s)).1 = F.act s m := congrArg Prod.snd (h m s)

theorem Realizes.trajectory (h : F.Realizes P code) (m : M) (s : S) (n : ℕ) :
    let z := atTime P ⟨m, code⟩ s n
    (z.memory, z.plant) = history F.step (m, s) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [history_succ, ← ih]
    simp only [atTime_succ, Embedded.step, code_fixed]
    exact h _ _

/-- The sensor in any presentation determines the induced reading. -/
theorem Presents.observes (h : F.Presents P) : Function.FactorsThrough F.signal P.sense := by
  obtain ⟨c, ok⟩ := h
  intro s t same
  funext m
  rw [← ok.update m, ← ok.update m, same]

theorem Presents.simulates (h : F.Presents P) : P.Simulates F.induced id := by
  obtain ⟨c, ok⟩ := h
  let decode (o : O) (m : M) := (c m o).2
  have obs (s : S) : decode (P.sense s) = F.induced.sense (id s) :=
    funext fun m => ok.update m s
  exact (P.simulates_iff _ _ decode obs).mpr fun m =>
    ⟨_, ⟨.step (fun o => (c m o).1) (fun _ => .done), rfl⟩, ok.action m⟩

variable (F P)

/-- A presentation exists exactly when the proposed interface has enough
information and can implement the induced transformations without delay. -/
theorem presents_iff :
    F.Presents P ↔ Function.FactorsThrough F.signal P.sense ∧ P.Simulates F.induced id := by
  refine ⟨fun h => ⟨h.observes, h.simulates⟩, ?_⟩
  rintro ⟨info, sim⟩
  let _ : Nonempty (M → M) := ⟨id⟩
  obtain ⟨decode, eq⟩ := (Function.factorsThrough_iff _).mp info
  have read (s : S) : decode (P.sense s) = F.induced.sense (id s) := congrFun eq.symm s
  have first (m : M) : ∃ send : O → A, ∀ s, P.advance s (send (P.sense s)) = F.act s m := by
    obtain ⟨_, ⟨p, rfl⟩, works⟩ := (P.simulates_iff _ _ decode read).mp sim m
    cases p with
    | step send next =>
      refine ⟨send, fun s => ?_⟩
      have h := works s
      rw [Plan.run] at h
      cases a : next (P.sense s)
      rw [a] at h
      exact h
  choose send act using first
  refine ⟨fun m o => (send m o, decode o m), fun m s => ?_⟩
  exact Prod.ext (congrFun (read s) m) (act m s)

/-- There is no need to quantify over possible interfaces to test what
is guaranteed across all of them. A single least one attains the intersection. -/
theorem forced_iff (n : ℕ) (f : S → S) :
    F.induced.Implements n f ↔
      ∀ (O A : Type) (P : Plant S O A), F.Presents P → P.Implements n f := by
  refine ⟨fun ok _ _ _ h => ?_, fun all => all _ _ _ F.presents_induced⟩
  obtain ⟨g, hg, eq⟩ := h.simulates n f ok
  exact (show g = f from funext eq) ▸ hg

theorem forced_goal_iff (goal : I → S → Prop) (n : ℕ) (start : I → S) (D : Set I) :
    F.induced.Can goal n start D ↔
      ∀ (O A : Type) (P : Plant S O A), F.Presents P → P.Can goal n start D :=
  ⟨fun ok _ _ _ h => h.simulates.can start goal n D ok,
    fun all => all _ _ _ F.presents_induced⟩

/-- At a specified sensor, there are no extra control effects exactly when
every proposed raw command is represented on each reached reading by some
local register value. The representative may depend on the reading. -/
theorem simulates_back_iff [Nonempty M] :
    (F.usingSensor P.sense).Simulates P id ↔
    ∀ a s, ∃ m, ∀ t, P.sense t = P.sense s → F.act t m = P.advance t a := by
  rw [Plant.simulates_iff (F.usingSensor P.sense) P id id (fun _ => rfl)]
  constructor
  · intro sim a s
    obtain ⟨_, ⟨p, rfl⟩, ok⟩ := sim a
    cases p with
    | step send next =>
      refine ⟨send (P.sense s), fun t same => ?_⟩
      have h := ok t
      simp only [id_eq, Plan.run, usingSensor, same] at h
      cases e : next (P.sense s)
      rw [e] at h
      exact h
  · intro each a
    have available (o : O) : ∃ m, ∀ t, P.sense t = o → F.act t m = P.advance t a := by
      by_cases seen : ∃ s, P.sense s = o
      · obtain ⟨s, rfl⟩ := seen
        exact each a s
      · obtain ⟨m⟩ := ‹Nonempty M›
        exact ⟨m, fun t eq => (seen ⟨t, eq⟩).elim⟩
    choose send ok using available
    exact ⟨_, ⟨.step send (fun _ => .done), rfl⟩, fun s => ok _ s rfl⟩


section Translation

variable {F P} {K : Type}

/-- Read the forced signal using the original table, run the replacement,
and encode the chosen actuator row using the same original table. -/
def translate (code : Table M O A) (replacement : Table K (M → M) M) : Table K O A :=
  fun k o =>
    let r := replacement k (fun m => (code m o).2)
    ((code r.1 o).1, r.2)

/-- One compiler preserves all execution times and every register content.
It needs no extra changing memory. It may increase the size of the table. -/
theorem Realizes.translate_run (h : F.Realizes P code)
    (replacement : Table K (M → M) M) (k : K) (s : S) (n : ℕ) :
    let c := atTime P ⟨k, translate code replacement⟩ s n
    let d := atTime F.induced ⟨k, replacement⟩ s n
    c.memory = d.memory ∧ c.plant = d.plant := by
  have obs (s : S) : (fun m => (code m (P.sense s)).2) = F.induced.sense s :=
    funext fun m => h.update m s
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    obtain ⟨same, plants⟩ := ih
    simp only [atTime_succ, Embedded.step, code_fixed, same, plants, translate, obs,
      h.action, true_and]
    rfl

theorem Presents.withMemory (h : F.Presents P) (boot : I → K)
    (start : I → S) (deadline : I → ℕ) (goal : I → S → Prop) (D : Set I)
    (ok : F.induced.WithMemory boot start deadline goal D) :
    P.WithMemory boot start deadline goal D := by
  obtain ⟨c, run⟩ := h
  obtain ⟨r, good⟩ := ok
  refine ⟨translate c r, fun i hi => ?_⟩
  unfold Plant.result
  rw [(run.translate_run r (boot i) (start i) (deadline i)).2]
  exact good i hi

/-- The intersection theorem also holds at fixed register size, with
case-dependent initial contents and deadlines. -/
theorem forced_memory_iff (F : ClosedSystem M S) (boot : I → K)
    (start : I → S) (deadline : I → ℕ) (goal : I → S → Prop) (D : Set I) :
    F.induced.WithMemory boot start deadline goal D ↔
      ∀ (O A : Type) (P : Plant S O A), F.Presents P →
        P.WithMemory boot start deadline goal D :=
  ⟨fun ok _ _ _ h => h.withMemory boot start deadline goal D ok,
    fun all => all _ _ _ F.presents_induced⟩

end Translation
end ClosedSystem
end Rati.Physics.Embedded

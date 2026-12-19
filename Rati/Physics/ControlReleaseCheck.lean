/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlReleaseLaws
public import Rati.Physics.ControlClosedCompute
public import Rati.Physics.ControlProgram

/-!
# Computing the laws a given finite machine can run

First refine steady memories by their possible one-step continuations.
Then find the first such memory in each actual run. For the identity
readout, each starting register determines at most one candidate law.
It therefore suffices to test one proposal per permitted start.
-/

@[expose] public section

namespace Rati.Physics.Embedded.ClosedSystem

variable {M S Y : Type} (F : ClosedSystem M S) [Fintype M] [Fintype S]

theorem Release.bound {F : ClosedSystem M S} {m : M} {x : S} {t : ℕ}
    (h : F.Release m x t) : t < Fintype.card (M × S) := by
  let tick := fun z (_ : Unit) => F.step z
  have run (w : List Unit) (z) : w.foldl tick z = history F.step z w.length := by
    induction w generalizing z with
    | nil => rfl
    | cons _ w ih => exact ih _
  obtain ⟨v, short, eq⟩ :=
    (EditFactors.stable_fold tick (m, x)).short_word (List.replicate t ())
  simp only [run, List.length_replicate] at eq
  exact lt_of_le_of_lt (h.since.mp (eq.symm ▸ h.1)) short

omit [Fintype S] in
theorem rest_iff_bounded (m : M) :
    F.Rest m ↔ ∀ w : List S, w.length < Fintype.card M →
      F.row (F.after m w) = F.row m := by
  rw [rest_iff]
  refine ⟨fun h w _ => h w, fun h w => ?_⟩
  obtain ⟨v, short, eq⟩ := (EditFactors.stable_fold F.update m).short_word w
  exact (congrArg F.row eq).symm.trans (h v short)

variable [DecidableEq M] [DecidableEq S]

/-- Memories whose action does not change for the next n updates,
under all possible sequences of supplied inputs. -/
def stableFor : ℕ → Finset M
  | 0 => Finset.univ
  | n + 1 =>
    let prev := stableFor n
    Finset.univ.filter fun m => ∀ x,
      F.update m x ∈ prev ∧ ∀ y, F.row (F.update m x) y = F.row m y

theorem stableFor_iff (n : ℕ) (m : M) :
    m ∈ F.stableFor n ↔ ∀ w : List S, w.length ≤ n → F.row (F.after m w) = F.row m := by
  induction n generalizing m with
  | zero =>
    simp only [stableFor, Finset.mem_univ, Nat.le_zero, List.length_eq_zero_iff]
    exact iff_of_true trivial (by rintro _ rfl; rfl)
  | succ n ih =>
    rw [stableFor, Finset.mem_filter, and_iff_right (Finset.mem_univ _)]
    constructor
    · rintro good (_ | ⟨x, w⟩) short
      · rfl
      · exact ((ih _).mp (good x).1 w (Nat.le_of_succ_le_succ short)).trans (funext (good x).2)
    · intro ok x
      have next : F.row (F.update m x) = F.row m := ok [x] (Nat.succ_pos _)
      exact ⟨(ih _).mpr fun w short => (ok (x :: w) (Nat.succ_le_succ short)).trans next.symm,
        congrFun next⟩

def resting : Finset M := F.stableFor (Fintype.card M - 1)

theorem resting_iff (m : M) : m ∈ F.resting ↔ F.Rest m := by
  have pos := Fintype.card_pos_iff.mpr (show Nonempty M from ⟨m⟩)
  rw [resting, stableFor_iff, rest_iff_bounded]
  exact forall_congr' fun _ => imp_congr_left (by omega)

def release? (m : M) (x : S) : Option ℕ :=
  let ready := F.resting
  (List.range (Fintype.card (M × S))).find? fun t => (history F.step (m, x) t).1 ∈ ready

theorem release_some (m : M) (x : S) (t : ℕ) :
    F.release? m x = some t ↔ F.Release m x t := by
  simp only [release?, List.find?_range_eq_some, decide_eq_true_eq, List.mem_range,
    Bool.not_eq_true_eq_eq_false, decide_eq_false_iff_not, resting_iff]
  exact ⟨fun ⟨rest, _, first⟩ => ⟨rest, first⟩, fun h => ⟨h.1, h.bound, h.2⟩⟩

theorem release_none (m : M) (x : S) :
    F.release? m x = none ↔ ¬ ∃ t, F.Release m x t := by
  simp only [← release_some]
  cases F.release? m x <;> simp

variable [Fintype Y] [DecidableEq Y]

/-- A failure to reach rest rejects the start, regardless of the
requested law. Check after release using only the external state bound. -/
def checkLaw (read : S → Y) (m : M) (g : Y → Y) : Bool :=
  decide (∀ x, (match F.release? m x with
    | none => false
    | some t => decide (∀ n : Fin (Fintype.card S + Fintype.card Y - 1),
        read (F.run (t + n.val) m x) = history g (read x) n.val)) = true)

theorem checkLaw_iff (read : S → Y) (m : M) (g : Y → Y) :
    F.checkLaw read m g = true ↔ F.Delivers read m g := by
  rw [checkLaw, decide_eq_true_eq]
  apply forall_congr'
  intro x
  cases eq : F.release? m x with
  | none =>
    simp only [Bool.false_eq_true, false_iff]
    exact fun ⟨_, rel, _⟩ => (F.release_none _ _).mp eq ⟨_, rel⟩
  | some t =>
    have rel := (F.release_some _ _ _).mp eq
    simp only [decide_eq_true_eq]
    constructor
    · intro ok
      refine ⟨t, rel, ?_⟩
      simp only [rel.after]
      rw [EditAction.agrees_iff]
      intro n short
      exact (congrArg read (rel.after n)).symm.trans (ok ⟨n, short⟩)
    · rintro ⟨u, hu, ok⟩ i
      rw [rel.unique hu]
      exact ok i.val

/-- The successor at first release is the only possible law for a
surjective full readout. Values supplied on nontermination are discarded. -/
def proposal (m : M) (x : S) := F.run ((F.release? m x).getD 0 + 1) m x

theorem proposal_eq {m : M} {g : S → S} (ok : F.Delivers id m g) : F.proposal m = g := by
  funext x
  obtain ⟨t, rel, agrees⟩ := ok x
  rw [proposal, (F.release_some _ _ _).mpr rel]
  exact agrees 1

def programs (seeds : Finset M) : Finset M :=
  seeds.filter fun m => F.checkLaw id m (F.proposal m)

/-- Compute the entire menu by following starts. The procedure never
enumerates functions from S to S. -/
theorem delivered_eq (seeds : Finset M) :
    F.delivered ↑seeds id = F.proposal '' ↑(F.programs seeds) := by
  ext g
  simp only [delivered, Set.mem_ofPred_eq, Finset.mem_coe, programs, Set.mem_image,
    Finset.mem_filter, checkLaw_iff]
  constructor
  · rintro ⟨m, hm, ok⟩
    have eq := F.proposal_eq ok
    exact ⟨m, ⟨hm, eq.symm ▸ ok⟩, eq⟩
  · rintro ⟨m, ⟨hm, ok⟩, rfl⟩
    exact ⟨m, hm, ok⟩

/-- Use accepted initial registers as executable names for laws. -/
def candidatesAtRelease (seeds : Finset M) : ControlFamily S (F.programs seeds) Unit :=
  ⟨fun m _ => F.proposal m.val⟩

theorem candidatesAtRelease_iff (seeds : Finset M) (d : S → S → S) :
    (F.candidatesAtRelease seeds).Split d ↔ (F.released id ↑seeds).Split d := by
  rw [released_split_iff]
  let q (m : F.programs seeds) : F.delivered ↑seeds id :=
    ⟨F.proposal m.val, by rw [delivered_eq]; exact ⟨m.val, m.property, rfl⟩⟩
  have onto : Function.Surjective q := by
    rintro ⟨g, hg⟩
    rw [delivered_eq] at hg
    obtain ⟨m, hm, rfl⟩ := hg
    exact ⟨⟨m, hm⟩, rfl⟩
  exact ControlFamily.split_iff_of_surjective q onto (fun _ => rfl) d

/-- The same selector, center and factor searches as for probe inputs
and ordinary timed responses. -/
def releasedTest (seeds : Finset M) : (F.released id ↑seeds).Test :=
  ⟨fun d => (F.candidatesAtRelease seeds).check d,
    fun d => (ControlFamily.check_iff _ _).trans (F.candidatesAtRelease_iff seeds d)⟩

end Rati.Physics.Embedded.ClosedSystem

/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlRelease
public import Rati.Physics.ControlClosedCheck

/-!
# Reconstructing laws from released runs

Memory may reach different steady modes from different starting inputs.
The projected transitions must agree every time a reading recurs,
including recurrences on other inputs. When they agree, the released
runs specify the law on every reading that can occur. The splits of the
whole family of future trajectories can be recovered at one tick.
-/

@[expose] public section

namespace Rati.Physics.Embedded.ClosedSystem

variable {M S Y : Type} (F : ClosedSystem M S) (read : S → Y) (m : M)

/-- Every run reaches rest and still displays its original reading. -/
def Ready : Prop := ∀ x, ∃ t, F.Release m x t ∧ read (F.run t m x) = read x

/-- All consecutive observations at or after first release. -/
def Link (i j : Y) : Prop := ∃ x t n, F.Release m x t ∧
  read (F.run (t + n) m x) = i ∧ read (F.run (t + (n + 1)) m x) = j

theorem delivers_iff (f : Y → Y) :
    F.Delivers read m f ↔ F.Ready read m ∧ ∀ i j, F.Link read m i j → f i = j := by
  constructor
  · intro ok
    constructor
    · intro x
      obtain ⟨t, atRest, run⟩ := ok x
      exact ⟨t, atRest, run 0⟩
    · rintro i j ⟨x, t, n, atRest, rfl, rfl⟩
      rw [ok.at_release atRest, ok.at_release atRest, history_succ]
  · rintro ⟨ready, matchNext⟩ x
    obtain ⟨t, atRest, init⟩ := ready x
    refine ⟨t, atRest, fun n => ?_⟩
    apply congrFun ((history_iff f (read x) (fun u => read (F.run (t + u) m x))).mpr ?_) n
    exact ⟨init, fun u => (matchNext _ _ ⟨x, t, u, atRest, rfl, rfl⟩).symm⟩

/-- A law exists exactly when the projected transition relation is
single-valued and the release condition holds. -/
theorem law_iff :
    (∃ f, F.Delivers read m f) ↔
      F.Ready read m ∧ ∀ i j k, F.Link read m i j → F.Link read m i k → j = k := by
  constructor
  · rintro ⟨f, ok⟩
    obtain ⟨ready, eq⟩ := (F.delivers_iff read m f).mp ok
    exact ⟨ready, fun i j k a b => (eq i j a).symm.trans (eq i k b)⟩
  · rintro ⟨ready, agrees⟩
    classical
    let f (i : Y) := if h : ∃ j, F.Link read m i j then h.choose else i
    refine ⟨f, (F.delivers_iff _ _ _).mpr ⟨ready, ?_⟩⟩
    intro i j link
    have hit : ∃ u, F.Link read m i u := ⟨j, link⟩
    unfold f
    rw [dite_eq_left hit]
    exact agrees i _ _ hit.choose_spec link

variable (seeds : Set M)

/-- One internal start must support all times and all external starts. -/
def released : ControlFamily Y (F.delivered seeds read) ℕ :=
  ⟨fun f t y => history f.val y t⟩

def oneStep : ControlFamily Y (F.delivered seeds read) Unit :=
  ⟨fun f _ => f.val⟩

theorem released_split_iff (d : Y → Y → Y) :
    (F.released read seeds).Split d ↔ (F.oneStep read seeds).Split d := by
  rw [ControlFamily.split_iff_mix, ControlFamily.split_iff_mix]
  refine and_congr_right fun diag => and_congr_right fun _ => ⟨?_, ?_⟩
  · intro mix i j
    obtain ⟨k, eq⟩ := mix i j
    exact ⟨k, fun _ => eq 1⟩
  · intro mix i j
    obtain ⟨k, eq⟩ := mix i j
    refine ⟨k, fun n x y => ?_⟩
    change history k.val (d x y) n = d (history i.val x n) (history j.val y n)
    induction n with
    | zero => rfl
    | succ n ih => rw [history_succ, history_succ, history_succ, ih]; exact eq () _ _

/-- The one-step menu suffices to decide compatibility of all splits of
whole released histories, without a bound on the size of the register. -/
theorem released_product_iff [Finite Y] [Nonempty Y] (live : (F.delivered seeds read).Nonempty) :
    (F.released read seeds).HasProduct ↔ (F.oneStep read seeds).Compatible := by
  let _ : Nonempty (F.delivered seeds read) := live.to_subtype
  rw [ControlFamily.finite_product_iff]
  simp only [ControlFamily.Compatible, released_split_iff]

end Rati.Physics.Embedded.ClosedSystem

/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveTraderProjection

/-!
# Exactly what Boolean trader tests recognize

The order for a finite assignment buys each true claim and sells each
false one. Its highest possible payoff counts the true entries. Every
mismatch costs one unit. Thus a strict win recognizes a realizable pattern,
and a strict floor on the opposite order recognizes an impossible pattern.

Conversely, there are finitely many Boolean patterns on the names in
each order. Testing feasibility suffices to recognize strict wins.
Testing impossibility suffices to rule out every violation of a floor.
Neither direction needs an enumeration of the surviving worlds.
-/

namespace Rati.LogicalInduction.Universal.Effective

open scoped Groups.Program
open Groups.Program (add_prim sub_prim le_prim)

variable {Φ World α β : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}

private abbrev Row (Φ : Type*) := List (Φ × Bool)

private def bet (q : ℚ) (row : Row Φ) : Order Φ :=
  row.map fun e => (e.1, if e.2 then q else -q)

private def peak (row : Row Φ) : ℚ :=
  row.foldr (fun e z => (if e.2 then 1 else 0) + z) 0

private theorem opposite (p : Φ → ℚ) (r : Row Φ) :
    value p (shares (bet (-1) r)) = -value p (shares (bet 1 r)) := by
  induction r with
  | nil => simp [bet]
  | cons e r ih =>
    change value p (shares ((e.1, if e.2 then -1 else - -1) :: bet (-1) r)) =
      -value p (shares ((e.1, if e.2 then 1 else -1) :: bet 1 r))
    rw [shares_cons, shares_cons, value_add, value_add, value_single, value_single, ih]
    cases e.2 <;> simp [add_comm]

private theorem score (p : Φ → ℚ) (binary : ∀ x, p x = 0 ∨ p x = 1) (r : Row Φ) :
    ((∀ e ∈ r, p e.1 = if e.2 then 1 else 0) ∧ value p (shares (bet 1 r)) = peak r) ∨
    (¬ (∀ e ∈ r, p e.1 = if e.2 then 1 else 0) ∧
      value p (shares (bet 1 r)) ≤ peak r - 1) := by
  induction r with
  | nil => simp [bet, peak]
  | cons e r ih =>
    have target : peak (e :: r) = (if e.2 then 1 else 0) + peak r := rfl
    have order : bet 1 (e :: r) = (e.1, if e.2 then 1 else -1) :: bet 1 r := rfl
    rw [target, order, shares_cons, value_add, value_single, List.forall_mem_cons]
    rcases ih with ⟨yes, eq⟩ | ⟨no, low⟩
    · rw [eq_true yes]
      cases e.2 <;> rcases binary e.1 with h | h <;> simp [h, eq]
    · rw [eq_false no]
      cases e.2 <;> rcases binary e.1 with h | h <;> simp [h] <;> linarith

variable [Primcodable Φ]

open Primrec in
private theorem bet_prim (q : ℚ) : Primrec (bet (Φ := Φ) q) :=
  list_map Primrec.id ((fst.comp snd).pair
    (Primrec.ite (Primrec.eq.comp (snd.comp snd) (const true)) (const q) (const (-q)))).to₂

open Primrec in
private theorem peak_prim : Primrec (peak (Φ := Φ)) :=
  list_foldr Primrec.id (const 0)
    (add_prim.comp (Primrec.ite (Primrec.eq.comp (snd.comp (fst.comp snd)) (const true))
      (const 1) (const 0)) (snd.comp snd)).to₂

open Primrec in
theorem Winners.fits (win : Winners W eval)
    (bits : ∀ w ∈ W.atDay 0, ∀ x, eval w x = 0 ∨ eval w x = 1) :
    REPred fun p : ℕ × List (Φ × Bool) => Fits W eval p.1 p.2 := by
  have code : Primrec fun p : ℕ × Row Φ => (p.1, bet 1 p.2, peak p.2 - 1) :=
    fst.pair (((bet_prim 1).comp snd).pair (sub_prim.comp (peak_prim.comp snd) (const 1)))
  refine (re_comp win code.to_comp).of_eq ?_
  rintro ⟨n, r⟩
  apply exists_congr
  intro w
  refine and_congr_right fun hw => ?_
  rcases score (eval w) (bits w (W.anti (Nat.zero_le n) hw)) r with ⟨yes, eq⟩ | ⟨no, low⟩
  · exact iff_of_true (by rw [eq]; exact sub_lt_self _ zero_lt_one) yes
  exact iff_of_false (not_lt_of_ge low) no

open Primrec in
theorem Floors.exclusions (floor : Floors W eval)
    (bits : ∀ w ∈ W.atDay 0, ∀ x, eval w x = 0 ∨ eval w x = 1) :
    REPred fun p : ℕ × List (Φ × Bool) => ¬ Fits W eval p.1 p.2 := by
  have code : Primrec fun p : ℕ × Row Φ => (p.1, bet (-1) p.2, 0 - peak p.2) :=
    fst.pair (((bet_prim (-1)).comp snd).pair (sub_prim.comp (const 0) (peak_prim.comp snd)))
  refine (re_comp floor code.to_comp).of_eq ?_
  rintro ⟨n, r⟩
  change StrictFloor W eval n (bet (-1) r) (0 - peak r) ↔ ¬ Fits W eval n r
  constructor
  · rintro ⟨d, gt, low⟩ ⟨w, hw, fit⟩
    have bound := low w hw
    rw [opposite] at bound
    rcases score (eval w) (bits w (W.anti (Nat.zero_le n) hw)) r with ⟨_, eq⟩ | ⟨no, _⟩
    · linarith
    exact no fit
  intro no
  refine ⟨0 - peak r + 1, lt_add_one _, fun w hw => ?_⟩
  rw [opposite]
  rcases score (eval w) (bits w (W.anti (Nat.zero_le n) hw)) r with ⟨fit, _⟩ | ⟨_, low⟩
  · exact (no ⟨w, hw, fit⟩).elim
  linarith

private abbrev Query (Φ : Type*) := ℕ × Order Φ × ℚ

open Computable in
private theorem gain_re {pay : Order Φ → Row Φ → ℚ} (comp : Computable₂ pay) :
    REPred fun x : Query Φ × Row Φ => x.1.2.2 < pay x.1.2.1 x.2 := by
  have higher : PrimrecRel (fun v b : ℚ => b < v) := le_prim.not.of_eq fun _ _ => not_le
  exact re_comp (p := fun p : ℚ × ℚ => p.2 < p.1)
    (f := fun x : Query Φ × Row Φ => (pay x.1.2.1 x.2, x.1.2.2))
    (PrimrecPred.computablePred higher).to_re
    ((comp.comp (fst.comp (snd.comp fst)) snd).pair (snd.comp (snd.comp fst)))

open Computable in
/-- The possible assignments need only be recognizable to find a winning world. -/
theorem winners_iff_fits
    (bits : ∀ w ∈ W.atDay 0, ∀ x, eval w x = 0 ∨ eval w x = 1) :
    Winners W eval ↔ REPred (fun p : ℕ × List (Φ × Bool) => Fits W eval p.1 p.2) := by
  refine ⟨fun win => win.fits bits, fun fit => ?_⟩
  obtain ⟨rows, pay, cr, cp, spec⟩ := boolean_candidates bits
  have valid : REPred (fun x : Query Φ × Row Φ => Fits W eval x.1.1 x.2) :=
    re_comp (p := fun p : ℕ × Row Φ => Fits W eval p.1 p.2)
      (f := fun x : Query Φ × Row Φ => (x.1.1, x.2)) fit ((fst.comp fst).pair snd)
  unfold Winners
  refine (re_some (p := fun x : Query Φ => fun r =>
    Fits W eval x.1 r ∧ x.2.2 < pay x.2.1 r)
    (rows := fun x : Query Φ => rows x.2.1)
    (cr.comp (fst.comp snd)) (re_and valid (gain_re cp))).of_eq ?_
  rintro ⟨n, o, b⟩
  constructor
  · rintro ⟨r, mem, yes, high⟩
    obtain ⟨w, hw, eq⟩ := (spec n o _).mpr ⟨r, mem, yes, rfl⟩
    exact ⟨w, hw, high.trans_eq eq⟩
  rintro ⟨w, hw, high⟩
  obtain ⟨r, mem, yes, eq⟩ := (spec n o _).mp ⟨w, hw, rfl⟩
  exact ⟨r, mem, yes, high.trans_eq eq⟩

open Computable in
/-- Recognizing forbidden assignments suffices to check all potentially
bad rows in the finite table. -/
theorem floors_iff_exclusions
    (bits : ∀ w ∈ W.atDay 0, ∀ x, eval w x = 0 ∨ eval w x = 1) :
    Floors W eval ↔ REPred (fun p : ℕ × List (Φ × Bool) => ¬ Fits W eval p.1 p.2) := by
  refine ⟨fun floor => floor.exclusions bits, fun reject => ?_⟩
  obtain ⟨rows, pay, cr, cp, spec⟩ := boolean_candidates bits
  have bad : REPred (fun x : Query Φ × Row Φ => ¬ Fits W eval x.1.1 x.2) :=
    re_comp (p := fun p : ℕ × Row Φ => ¬ Fits W eval p.1 p.2)
      (f := fun x : Query Φ × Row Φ => (x.1.1, x.2)) reject ((fst.comp fst).pair snd)
  unfold Floors
  refine (re_all (p := fun x : Query Φ => fun r =>
    ¬ Fits W eval x.1 r ∨ x.2.2 < pay x.2.1 r) []
    (rows := fun x : Query Φ => rows x.2.1)
    (cr.comp (fst.comp snd)) (re_either bad (gain_re cp))).of_eq ?_
  rintro ⟨n, o, b⟩
  have image : ∀ w ∈ W.atDay n, value (eval w) (shares o) ∈ (rows o).map (pay o) := by
    intro w hw
    obtain ⟨r, mem, _, eq⟩ := (spec n o _).mp ⟨w, hw, rfl⟩
    exact List.mem_map.mpr ⟨r, mem, eq.symm⟩
  refine Iff.trans ?_ (strictFloor_iff_of_finite ⟨_, image⟩).symm
  constructor
  · intro all w hw
    obtain ⟨r, mem, yes, eq⟩ := (spec n o _).mp ⟨w, hw, rfl⟩
    exact ((all r mem).resolve_left (not_not.mpr yes)).trans_eq eq.symm
  intro high r mem
  apply or_iff_not_imp_left.mpr
  intro yes
  obtain ⟨w, hw, eq⟩ := (spec n o _).mpr ⟨r, mem, not_not.mp yes, rfl⟩
  exact (high w hw).trans_eq eq.symm

/-- Both recognition procedures together decide finite consistency. -/
theorem tests_iff_boolean
    (bits : ∀ w ∈ W.atDay 0, ∀ x, eval w x = 0 ∨ eval w x = 1) :
    Floors W eval ∧ Winners W eval ↔
      ComputablePred (fun p : ℕ × List (Φ × Bool) => Fits W eval p.1 p.2) := by
  rw [floors_iff_exclusions bits, winners_iff_fits bits, and_comm,
    ComputablePred.computable_iff_re_compl_re']

theorem tests_iff_projections
    (bits : ∀ w ∈ W.atDay 0, ∀ x, eval w x = 0 ∨ eval w x = 1) :
    Floors W eval ∧ Winners W eval ↔ Projections W eval :=
  ⟨fun h => projections_of_boolean bits ((tests_iff_boolean bits).mp h),
    fun proj => ⟨proj.floors, proj.winners⟩⟩

theorem tests_iff_payoffTable
    (bits : ∀ w ∈ W.atDay 0, ∀ x, eval w x = 0 ∨ eval w x = 1) :
    Floors W eval ∧ Winners W eval ↔ PayoffTable W eval :=
  ⟨fun h => ((tests_iff_projections bits).mp h).payoffTable,
    fun tab => ⟨tab.floors, tab.winners⟩⟩

end Rati.LogicalInduction.Universal.Effective

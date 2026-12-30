/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactProfilePrefix
import Rati.LogicalInduction.EffectiveReaderPublish

/-!
# Primitive recursive finite tests with no computable safe prices

The same one-unit trader exploits every market with computable
diagonal quotes. For each horizon a uniformly primitive recursive
binary market incurs no orders at all through that horizon. The
finite approximations can even be taken monotone at every quote.
-/

namespace Rati.LogicalInduction.Compact.Profile

open Finset

open OpenFrontier Universal.Effective
open scoped Universal.Groups.Program

variable {α : Type*} [Primcodable α] {P Q : Path} {u v : Bits} {n : ℕ}

def detector : Strategy := run Separation.fire

theorem detector_early : Past Separation.fire := fun _ _ _ eq => Separation.past eq
theorem detector_reads : Local detector := detector_early.locality
theorem detector_causal : IsCausal detector := detector_early.causal
theorem detector_floor : Funded detector := run_funded _

theorem detector_order (P : Path) (n : ℕ) :
    shares (emit Separation.fire (history P n)) = detector P n :=
  detector_early.emit_eq P n

theorem detector_safe (P : Path) :
    ¬ ExploitsStream bits bitPayoff P (detector P) ↔
      ∀ n, Separation.fire (tape P) n = false := by
  rw [detector, run_safe]
  constructor
  · rintro ⟨N, off⟩ n
    exact Bool.eq_false_iff.mpr fun hit =>
      Bool.eq_false_iff.mp (off _ (le_max_left N n)) (Separation.persists hit (le_max_right ..))
  exact fun off => ⟨0, fun n _ => off n⟩

theorem tape_comp (diag : Computable fun i => P i i) : Computable (tape P) :=
  bit_prim.to_comp.comp diag

theorem detector_wins (diag : Computable fun i => P i i) :
    ExploitsStream bits bitPayoff P (detector P) :=
  (Pulse.wins _ _).mpr (Separation.no_computable (tape_comp diag))

theorem detector_mem (diag : Computable fun i => P i i) :
    detector P ∈ schedules ℕ :=
  Pulse.trade_mem (Separation.fire_computable (tape_comp diag)) diag

def approx (N : ℕ) := quote (Separation.bits N)

theorem approx_prim : Primrec₂ fun N i => approx N i i :=
  Primrec.ite (Primrec.eq.comp Separation.bits_prim (.const true)) (.const 1) (.const 0)

theorem approx_all (N : ℕ) : Primrec₂ (approx N) :=
  approx_prim.comp (.const N) .fst

theorem approx_off (N : ℕ) : ∀ n ≤ N, detector (approx N) n = 0 := by
  intro n le
  unfold detector run
  apply Pulse.off
  rw [approx, tape_quote]
  exact Separation.bits_quiet N n le

theorem approx_unsafe (N : ℕ) :
    ExploitsStream bits bitPayoff (approx N) (detector (approx N)) :=
  detector_wins ((approx_prim.comp (.const N) .id).to_comp)

theorem increasing (j : ℕ) {N M : ℕ} (le : N ≤ M) (hit : Separation.bits N j = true) :
    Separation.bits M j = true := by
  apply decide_eq_true
  exact Option.mem_def.mp (Nat.Partrec.Code.evaln_mono le
    (Option.mem_def.mpr (of_decide_eq_true hit)))

theorem monotone_approx (n j : ℕ) : Monotone (fun N => approx N n j) := by
  intro N M le
  by_cases hit : Separation.bits N n = true
  · simp [approx, quote, hit, increasing n le hit]
  exact (show approx N n j = 0 by simp [approx, quote, hit]).trans_le (unit _ _ _).1

open Classical in
noncomputable def chosen (j : ℕ) : Bool := decide (∃ N, Separation.bits N j = true)

theorem settles (j : ℕ) : ∃ N, ∀ M ≥ N, Separation.bits M j = chosen j := by
  classical
  by_cases ex : ∃ N, Separation.bits N j = true
  · obtain ⟨N, hit⟩ := ex
    exact ⟨N, fun M le => (increasing j le hit).trans
      (decide_eq_true (show ∃ k, Separation.bits k j = true from ⟨N, hit⟩)).symm⟩
  exact ⟨0, fun M _ => (Bool.eq_false_iff.mpr fun hit => ex ⟨M, hit⟩).trans
    (decide_eq_false ex).symm⟩

theorem prefixes (n : ℕ) : ∃ N, ∀ M ≥ N, Same n (Separation.bits M) chosen := by
  choose t ok using settles
  exact ⟨(range n).sup t, fun M le j lt =>
    ok j M ((le_sup (mem_range.mpr lt)).trans le)⟩

theorem chosen_off (n : ℕ) : Separation.fire chosen n = false := by
  obtain ⟨N, ready⟩ := prefixes n
  have same := ready _ (le_max_left N n)
  exact (Separation.past same).symm.trans (Separation.bits_quiet _ _ (le_max_right ..))

theorem safe_limit : Reader.UnitPrices (quote chosen) ∧
    detector (quote chosen) = 0 ∧
    ¬ ExploitsStream bits bitPayoff (quote chosen) (detector (quote chosen)) := by
  refine ⟨unit _, ?_, (detector_safe _).mpr (by rw [tape_quote]; exact chosen_off)⟩
  funext n
  unfold detector run
  exact Pulse.off (by rw [tape_quote]; exact chosen_off n)

theorem no_rate {m : ℕ → ℕ} (alg : Computable m) :
    ∃ j, approx (m j) j j ≠ quote chosen j j := by
  by_contra! eq
  have diag : Computable fun j => quote chosen j j :=
    (approx_prim.to_comp.comp alg .id).of_eq eq
  exact safe_limit.2.2 (detector_wins diag)

end Rati.LogicalInduction.Compact.Profile

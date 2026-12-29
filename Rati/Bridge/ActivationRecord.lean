/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Bridge.Activation

/-!
# What must a record retain to price every activation trigger?

An incidence mask is the set of signals occurring in a block. Fees of
blocks with the same mask can be added. Empty masks never activate, and
a singleton fee cannot be distinguished from a reduction in that signal's
gross gain. These are exactly the ambiguities of the full trigger table.

All results concern a fixed signed gross vector and weighted fee schedule.
A record for choosing a single optimal trigger may require less information.
-/

namespace Rati.Bridge.ActivationRecord

open Finset Activation

variable {S B D : Type} [DecidableEq S] [Fintype S] [Fintype B] [Fintype D]
  (seen : B → Finset S) (p : S → ℚ) (cost : B → ℚ)

/-- A single signed entry per nonempty incidence mask. -/
def coeff (M : Finset S) :=
  (∑ s with ({s} : Finset S) = M, p s) -
    ∑ b with seen b ≠ ∅ ∧ seen b = M, cost b

@[simp] theorem coeff_empty : coeff seen p cost ∅ = 0 := by simp [coeff]

@[simp] theorem coeff_singleton (s : S) :
    coeff seen p cost {s} = p s - ∑ b with seen b = {s}, cost b := by
  have eq (b : B) : (seen b ≠ ∅ ∧ seen b = {s}) ↔ seen b = {s} :=
    ⟨And.right, fun h => ⟨by simp [h], h⟩⟩
  simp [coeff, eq, sum_filter]

theorem coeff_larger {M : Finset S} (h : 1 < M.card) :
    coeff seen p cost M = -∑ b with seen b = M, cost b := by
  have no (s : S) : ({s} : Finset S) ≠ M := by
    rintro rfl
    simp at h
  have live : M ≠ ∅ := by rintro rfl; simp at h
  have eq (b : B) : (seen b ≠ ∅ ∧ seen b = M) ↔ seen b = M :=
    ⟨And.right, fun e => ⟨e.symm ▸ live, e⟩⟩
  simp [coeff, no, eq]

/-- Dropping all signals in T saves setup exactly on the blocks whose
nonempty mask is contained in T. -/
theorem remove_signals (T : Finset S) :
    net seen p cost univ - net seen p cost (univ \ T) =
      (∑ s ∈ T, p s) - ∑ b with seen b ≠ ∅ ∧ seen b ⊆ T, cost b := by
  classical
  have sub : active seen (univ \ T) ⊆ active seen univ := by
    intro b hb
    obtain ⟨s, _, hit⟩ := (mem_active _ _ _).mp hb
    exact (mem_active _ _ _).mpr ⟨s, mem_univ _, hit⟩
  have eq : active seen univ \ active seen (univ \ T) =
      univ.filter (fun b => seen b ≠ ∅ ∧ seen b ⊆ T) := by
    ext b
    simp only [mem_sdiff, mem_active, mem_univ, true_and, mem_filter, ← nonempty_iff_ne_empty]
    constructor
    · rintro ⟨hit, miss⟩
      exact ⟨hit, fun s hs => by_contra fun bad => miss ⟨s, bad, hs⟩⟩
    · rintro ⟨hit, inside⟩
      exact ⟨hit, fun ⟨s, h, hs⟩ => h (inside hs)⟩
  unfold net
  rw [← eq, sum_sdiff_eq_sub sub, sum_sdiff_eq_sub (subset_univ T)]
  ring

/-- Complement differences give the subset sums of the signed entries. -/
theorem transform (T : Finset S) :
    net seen p cost univ - net seen p cost (univ \ T) =
      ∑ M ∈ T.powerset, coeff seen p cost M := by
  rw [remove_signals]
  simp only [coeff, sum_sub_distrib, sum_filter]
  congr 1
  · rw [sum_comm]
    simp [singleton_subset_iff, sum_ite_mem]
  · rw [sum_comm]
    refine sum_congr rfl fun b _ => ?_
    by_cases h : seen b = ∅ <;> simp [h]

/-- Triangular inversion on the subset lattice. This definition is for
identifiability. Computing entries from block receipts directly avoids
repeated evaluation of smaller masks. -/
def recover (F : Finset S → ℚ) (T : Finset S) : ℚ :=
  F univ - F (univ \ T) -
    ∑ U ∈ T.powerset, if _h : U.card < T.card then recover F U else 0
termination_by T.card

theorem recover_spec (F : Finset S → ℚ) (T : Finset S) :
    F univ - F (univ \ T) = ∑ M ∈ T.powerset, recover F M := by
  have mem : T ∈ T.powerset := mem_powerset.mpr Subset.rfl
  rw [← sum_erase_add _ _ mem, recover]
  have eq : ∑ U ∈ T.powerset, (if _h : U.card < T.card then recover F U else 0) =
      ∑ U ∈ T.powerset.erase T, recover F U := by
    rw [← sum_erase_add _ _ mem]
    simp only [lt_self_iff_false, ↓reduceDIte, add_zero]
    refine sum_congr rfl fun U hu => ?_
    obtain ⟨ne, sub⟩ := mem_erase.mp hu
    exact dite_eq_left (card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp sub, ne⟩))
  rw [eq]
  ring

theorem recover_net : recover (net seen p cost) = coeff seen p cost := by
  funext T
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    have mem : T ∈ T.powerset := mem_powerset.mpr Subset.rfl
    have h := (recover_spec (net seen p cost) T).symm.trans (transform seen p cost T)
    rw [← sum_erase_add _ (recover _) mem, ← sum_erase_add _ (coeff _ _ _) mem] at h
    have eq : ∑ U ∈ T.powerset.erase T, recover (net seen p cost) U =
        ∑ U ∈ T.powerset.erase T, coeff seen p cost U := by
      refine sum_congr rfl fun U hu => ?_
      obtain ⟨ne, sub⟩ := mem_erase.mp hu
      exact ih U (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp sub, ne⟩)
    exact add_left_cancel (eq ▸ h)

/-- Evaluate a trigger from the coefficients by dropping the signals
outside that trigger. -/
def rebuild (c : Finset S → ℚ) (T : Finset S) :=
  (∑ U ∈ (univ : Finset S).powerset, c U) - ∑ U ∈ (univ \ T).powerset, c U

theorem rebuild_recover {F : Finset S → ℚ} (h : F ∅ = 0) : rebuild (recover F) = F := by
  funext T
  have eq : (univ : Finset S) \ (univ \ T) = T := by ext; simp
  rw [rebuild, ← recover_spec, ← recover_spec, eq, sdiff_self,
    show (⊥ : Finset S) = ∅ from rfl, h]
  ring

theorem rebuild_coeff : rebuild (coeff seen p cost) = net seen p cost := by
  rw [← recover_net]
  exact rebuild_recover (net_empty _ _ _)

/-- The two block populations need no shared labels, cardinality or weights. -/
theorem same_iff (seen' : D → Finset S) (p' : S → ℚ) (cost' : D → ℚ) :
    (∀ T, net seen p cost T = net seen' p' cost' T) ↔
      ∀ M, coeff seen p cost M = coeff seen' p' cost' M := by
  constructor
  · intro h M
    rw [← recover_net, ← recover_net, funext h]
  · intro h T
    rw [← rebuild_coeff, ← rebuild_coeff, funext h]

/-- A representation of a family of populations answers every trigger
query exactly iff it can recover every signed entry. -/
theorem sufficient_iff {I R : Type} {J : I → Type} [∀ i, Fintype (J i)]
    (record : I → R) (masks : ∀ i, J i → Finset S)
    (gross : I → S → ℚ) (fees : ∀ i, J i → ℚ) :
    (∃ read : R → Finset S → ℚ, ∀ i, read (record i) = net (masks i) (gross i) (fees i)) ↔
    (∃ read : R → Finset S → ℚ, ∀ i, read (record i) = coeff (masks i) (gross i) (fees i)) := by
  constructor
  · rintro ⟨read, ok⟩
    exact ⟨recover ∘ read, fun i => by rw [Function.comp_apply, ok, recover_net]⟩
  · rintro ⟨read, ok⟩
    exact ⟨rebuild ∘ read, fun i => by rw [Function.comp_apply, ok, rebuild_coeff]⟩

/-- Exact shape constraint on trigger values. One representative block
per mask suffices. Singleton fees can all be set to zero. -/
theorem representable_iff (F : Finset S → ℚ) :
    (∃ (A : Type) (_ : Fintype A) (masks : A → Finset S) (gross : S → ℚ) (fees : A → ℚ),
      (∀ a, 0 ≤ fees a) ∧ F = net masks gross fees) ↔
    F ∅ = 0 ∧ ∀ M, 1 < M.card → recover F M ≤ 0 := by
  constructor
  · rintro ⟨A, inst, masks, gross, fees, nonneg, rfl⟩
    refine ⟨net_empty _ _ _, fun M hm => ?_⟩
    rw [recover_net, coeff_larger _ _ _ hm]
    exact neg_nonpos.mpr (sum_nonneg fun a _ => nonneg a)
  · rintro ⟨zero, sign⟩
    let gross (s : S) := recover F {s}
    let fees (M : Finset S) := if 1 < M.card then -recover F M else 0
    refine ⟨Finset S, inferInstance, id, gross, fees, fun M => ?_, ?_⟩
    · unfold fees
      split
      · exact neg_nonneg.mpr (sign M ‹_›)
      · exact le_rfl
    have eq : coeff id gross fees = recover F := by
      funext M
      rcases lt_trichotomy M.card 1 with small | single | large
      · have empty : M = ∅ := card_eq_zero.mp (by omega)
        rw [empty, coeff_empty]
        simpa using recover_spec F ∅
      · obtain ⟨s, rfl⟩ := card_eq_one.mp single
        simp [gross, sum_filter, fees]
      · rw [coeff_larger _ _ _ large]
        simp [sum_filter, fees, large]
    rw [← rebuild_coeff, eq, rebuild_recover zero]

end Rati.Bridge.ActivationRecord

/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Counterfactual.Protection
import Rati.Physics.LocalRecovery

/-!
# When the installed layout carries information

Count all visible states, including the layout. We bound what adaptive
observations can recover and give matching parity groups for fixed layouts.
-/

namespace Rati.Counterfactual.SharedPremise.Menu

open Physics Experiment

variable {I L M : Type} [Fintype I] (menu : Menu I L)

section
variable [DecidableEq I]

/-- The decoder sees a record that determines the installed layout.
The budget here counts readings alone. -/
def Recovers (d : ℕ) (layout : M → L) (record : Finset I → M)
    (read : M → I → I → Test I Bool Bool) : Prop :=
  ∀ S i q, (repaired I).conduct S (read (record S) i q) = (repaired I).run q S ∧
    (repaired I).spent (menu.price (layout (record S)) i) S (read (record S) i q) ≤ d

/-- One visible bit can account for at most d+1 exposed wires on average
across the bits of a record, in at least one realized layout. -/
theorem visible_lower [Fintype M] {b d : ℕ} (affordable : d ≤ Fintype.card I)
    (cap : Fintype.card M ≤ 2 ^ b) {layout : M → L} {record : Finset I → M}
    {read : M → I → I → Test I Bool Bool} (h : menu.Recovers d layout record read) :
    ∃ S, (menu.protect (layout (record S)))ᶜ.card ≤ b * (d + 1) := by
  obtain ⟨S, size⟩ := (repaired I).local_recovery_bound repaired_injective
    Fintype.card_finset record cap (fun m => menu.protect (layout m)) spike
    (fun i j => by unfold spike; split <;> omega)
    (d := d) (fun _ i _ => by simpa [spike] using Nat.lt_succ_of_le affordable)
    (fun m i => read m i i) (fun S i hi => by
      have eq : menu.price (layout (record S)) i = spike i := by funext j; simp [price, hi]
      simpa only [eq] using h S i i)
  exact ⟨S, by rw [Finset.card_compl]; omega⟩

theorem Recovers.meets {menu : Menu I L} {d : ℕ} {layout : M → L}
    {record : Finset I → M} {read : M → I → I → Test I Bool Bool}
    (h : menu.Recovers d layout record read) (w budget : ℕ)
    (cost : ∀ S, menu.cost (layout (record S)) + w * d ≤ budget) :
    menu.Meets w budget (layout ∘ record) record read := by
  intro S i q
  obtain ⟨ok, paid⟩ := h S i q
  exact ⟨ok, (Nat.add_le_add_left (Nat.mul_le_mul_left w paid) _).trans (cost S)⟩

end

section
variable [LinearOrder I]

/-- For a fixed layout and a positive budget below the spike price, this
inequality is both necessary and sufficient, including zero stored bits. -/
theorem fixed_capacity_iff (l : L) (b d : ℕ) (positive : 1 ≤ d) (cheap : d ≤ Fintype.card I) :
    (∃ record : Finset I → (Fin b → Bool), ∃ read, menu.Recovers d (fun _ => l) record read) ↔
      (menu.protect l)ᶜ.card ≤ b * (d + 1) := by
  constructor
  · rintro ⟨_, _, h⟩
    obtain ⟨_, size⟩ := menu.visible_lower (b := b) cheap (by simp) h
    exact size
  intro size
  -- Give each exposed wire a distinct (group, position) pair.
  let J := (menu.protect l)ᶜ
  obtain ⟨slot⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ↥J ≤ Fintype.card (Fin b × Fin (d + 1)) by
      rw [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      exact size)
  let group (g : Fin b) := (Finset.univ.filter fun x : ↥J => (slot x).1 = g).map
    (Function.Embedding.subtype _)
  have small (g : Fin b) : (group g).card ≤ d + 1 := by
    unfold group
    rw [Finset.card_map]
    apply le_trans _ (show (Finset.univ : Finset (Fin (d + 1))).card ≤ d + 1 by simp)
    apply Finset.card_le_card_of_injOn (fun x => (slot x).2) (fun _ _ => Finset.mem_univ _)
    intro x hx y hy same
    apply slot.injective
    exact Prod.ext ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm) same
  let record := fun S g => parityOn (group g) S
  let read := fun (m : Fin b → Bool) (i q : I) =>
    if hi : i ∈ J then
      let g := (slot ⟨i, hi⟩).1
      menu.blockRead l (group g) (m g) i q
    else menu.blockRead l ∅ false i q
  refine ⟨record, read, fun S i q => ?_⟩
  by_cases hi : i ∈ J
  · rw [show read (record S) i q = _ from dite_eq_left hi]
    apply menu.block_correct positive
    intro _
    let x : ↥J := ⟨i, hi⟩
    have bound := small (slot x).1
    refine ⟨?_, Nat.sub_le_iff_le_add.mpr bound, rfl⟩
    exact Finset.mem_map.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
  · rw [show read (record S) i q = _ from dite_eq_right hi]
    exact menu.block_correct positive l S i q ∅ false
      (fun h => False.elim (hi (Finset.mem_compl.mpr h)))

end

end Rati.Counterfactual.SharedPremise.Menu

/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Counterfactual.Parity

/-!
# Investing in future observations

A layout can protect any bundle of sensors against a later price increase.
Installation can depend on the surviving set. We account separately for
what the decoder learns about the installation.
-/

namespace Rati.Counterfactual.SharedPremise

open Physics Experiment

/-- An installation menu. One layout can protect several sensors at once. -/
structure Menu (I L : Type) where
  protect : L → Finset I
  cost : L → ℕ

namespace Menu

variable {I L M : Type} [Fintype I] (menu : Menu I L)

section
variable [DecidableEq I]

/-- A protected sensor stays at unit price even if selected for a price increase. -/
def price (l : L) (i j : I) : ℕ := if i ∈ menu.protect l then 1 else spike i j

/-- The minimum worst reading bill for a fixed layout on at least two wires. -/
def readings (l : L) : ℕ := max 1 ((menu.protect l)ᶜ.card - 1)

/-- Total cost with weight w on the reading bill. -/
def bill (w : ℕ) (l : L) : ℕ := menu.cost l + w * menu.readings l

/-- The decoder receives a record, the wire selected for a price increase and
the requested wire. The record includes everything it sees about the layout.
Installation and reading costs are charged on the same context. -/
def Meets (w budget : ℕ) (install : Finset I → L) (record : Finset I → M)
    (read : M → I → I → Test I Bool Bool) : Prop :=
  ∀ S i q, (repaired I).conduct S (read (record S) i q) = (repaired I).run q S ∧
    menu.cost (install S) +
      w * (repaired I).spent (menu.price (install S) i) S (read (record S) i q) ≤ budget

/-- Two distinct contexts sharing a record force a positive reading charge.
This applies even when the record includes the entire installed layout. -/
theorem paid_of_collision {S T : Finset I} (ne : S ≠ T)
    (l : L) (decode : I → I → Test I Bool Bool)
    (okS : ∀ i q, (repaired I).conduct S (decode i q) = (repaired I).run q S)
    (okT : ∀ i q, (repaired I).conduct T (decode i q) = (repaired I).run q T) :
    ∃ i, 1 ≤ (repaired I).spent (menu.price l i) S (decode i i) := by
  obtain ⟨i, diff⟩ := Function.ne_iff.mp (mt (@repaired_injective I _ _ S T) ne)
  obtain ⟨j, _, paid⟩ := (repaired I).different_cost (menu.price l i)
    (x := S) (y := T) (decode i i) (by rw [okS, okT]; exact diff)
  refine ⟨i, le_trans ?_ paid⟩
  unfold price spike
  split_ifs <;> omega

/-- If the entire visible record has fewer states than the world, some
installation must pay for at least one reading. -/
theorem record_lower [Fintype M] (small : Fintype.card M < 2 ^ Fintype.card I)
    {w budget : ℕ} {install : Finset I → L} {record : Finset I → M}
    {read : M → I → I → Test I Bool Bool} (h : menu.Meets w budget install record read) :
    ∃ S, menu.cost (install S) + w ≤ budget := by
  have bad : ¬ Function.Injective record := fun inj =>
    small.not_ge (repaired_lower (fun _ _ he => congrArg _ (inj he)))
  unfold Function.Injective at bad
  push Not at bad
  obtain ⟨S, T, same, ne⟩ := bad
  obtain ⟨i, paid⟩ := menu.paid_of_collision ne (install S) (read (record S))
    (fun i q => (h S i q).1) (by rw [same]; exact fun i q => (h T i q).1)
  refine ⟨S, le_trans ?_ (h S i i).2⟩
  exact Nat.add_le_add_left (by simpa using Nat.mul_le_mul_left w paid) _

/-- Among contexts that share their bit with another context, take one with
the fewest sensitive directions. Toggling any sensitive wire preserves that
lower bound, even if the new context has a unique message. -/
private theorem least_sensitive (two : 2 ≤ Fintype.card I) (store : Finset I → Bool) :
    ∃ S T, store S = store T ∧ S ≠ T ∧
      ∀ U, (sensitive store S).card ≤ (sensitive store U).card := by
  classical
  let shared (S : Finset I) := ∃ T, store S = store T ∧ S ≠ T
  have someShared : (Finset.univ.filter shared).Nonempty := by
    have bad : ¬ Function.Injective store := by
      intro inj
      have size := Fintype.card_le_of_injective store inj
      rw [Fintype.card_finset, Fintype.card_bool] at size
      have := Nat.pow_le_pow_right (n := 2) (by decide) two
      omega
    unfold Function.Injective at bad
    push Not at bad
    obtain ⟨S, T, he, ne⟩ := bad
    exact ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, T, he, ne⟩⟩
  obtain ⟨S, hs, least⟩ := Finset.exists_min_image _ (fun S => (sensitive store S).card) someShared
  obtain ⟨T, same, ne⟩ := (Finset.mem_filter.mp hs).2
  refine ⟨S, T, same, ne, fun U => ?_⟩
  by_cases hu : shared U
  · exact least U (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)
  · apply Finset.card_le_card
    intro i _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun he =>
      hu ⟨toggle i U, he.symm, fun eq => by
        have bad := congrArg (fun V => i ∈ V) eq
        by_cases hi : i ∈ U <;> simp [toggle, hi] at bad⟩⟩

/-- A single context witnesses the fixed-layout bound for its own installation.
The decoder has access to one bit. Layouts may depend arbitrarily on S. -/
theorem hidden_lower (two : 2 ≤ Fintype.card I)
    {w budget : ℕ} {install : Finset I → L} {store : Finset I → Bool}
    {read : Bool → I → I → Test I Bool Bool} (h : menu.Meets w budget install store read) :
    ∃ S, menu.bill w (install S) ≤ budget := by
  obtain ⟨S, T, same, ne, least⟩ := least_sensitive two store
  let J := (menu.protect (install S))ᶜ
  let paid := fun i => (repaired I).spent (menu.price (install S) i) S (read (store S) i i)
  suffices ∃ i, menu.readings (install S) ≤ paid i by
    obtain ⟨i, hi⟩ := this
    exact ⟨S, (Nat.add_le_add_left (Nat.mul_le_mul_left w hi) _).trans (h S i i).2⟩
  by_cases few : J.card ≤ 2
  · obtain ⟨i, hi⟩ := menu.paid_of_collision ne (install S) (read (store S))
      (fun i q => (h S i q).1) (by rw [same]; exact fun i q => (h T i q).1)
    exact ⟨i, le_trans (show max 1 (J.card - 1) ≤ 1 by omega) hi⟩
  have at_risk (i) (hi : i ∈ J) : menu.price (install S) i = spike i := by
    funext j
    simp [price, Finset.mem_compl.mp hi]
  by_contra! low
  have bound (i) (hi : i ∈ J) :
      (repaired I).spent (spike i) S (read (store S) i i) < J.card - 1 := by
    have below : paid i < max 1 (J.card - 1) := low i
    unfold paid at below
    rw [at_risk i hi] at below
    omega
  have sub : J ⊆ sensitive store S := by
    intro i hi
    exact sensitive_of_cheap (fun m => read m i i) (fun U => (h U i i).1)
      ((bound i hi).le.trans ((Nat.sub_le _ _).trans (Finset.card_le_univ _)))
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 < J.card by omega)
  have change : i ∈ sensitive store (toggle i S) := by
    have he := (Finset.mem_filter.mp (sub hi)).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [toggle_toggle]; exact he.symm⟩
  have cost := sensitive_cost change (fun m => read m i i) (fun U => (h U i i).1)
  rw [toggle_toggle] at cost
  have size := (Finset.card_le_card sub).trans (least (toggle i S))
  exact (bound i hi).not_ge ((Nat.sub_le_sub_right size 1).trans cost)

end

section
variable [LinearOrder I]

/-- Read a protected or cheap target directly. For an expensive target
use a supplied parity bit for a group containing it. -/
def blockRead (l : L) (group : Finset I) (m : Bool) (i q : I) : Test I Bool Bool :=
  if i ∈ menu.protect l then .ask q Test.done else answer group false m i q

theorem block_correct {d : ℕ} (one : 1 ≤ d) (l : L) (S : Finset I) (i q : I)
    (group : Finset I) (m : Bool)
    (covers : i ∉ menu.protect l → i ∈ group ∧ group.card - 1 ≤ d ∧ m = parityOn group S) :
    (repaired I).conduct S (menu.blockRead l group m i q) = (repaired I).run q S ∧
      (repaired I).spent (menu.price l i) S (menu.blockRead l group m i q) ≤ d := by
  by_cases hi : i ∈ menu.protect l
  · simp [blockRead, hi, conduct, spent, price, one]
  by_cases hq : q = i
  · subst q
    obtain ⟨mem, size, rfl⟩ := covers hi
    obtain ⟨ok, paid⟩ := spike_attained group false S i mem
    have eq : menu.price l i = spike i := by funext j; simp [price, hi]
    rw [eq]
    simpa [blockRead, hi, answer] using And.intro ok (paid.trans size)
  · simp [blockRead, hi, answer, hq, conduct, spent, price, spike, one]

/-- Use the single bit for parity over all exposed wires. -/
def decode (l : L) (m : Bool) (i q : I) : Test I Bool Bool :=
  menu.blockRead l (menu.protect l)ᶜ m i q

theorem fixed_attained (w : ℕ) (l : L) :
    menu.Meets w (menu.bill w l) (fun _ => l) (parityOn (menu.protect l)ᶜ) (menu.decode l) := by
  intro S i q
  obtain ⟨ok, paid⟩ := menu.block_correct (d := menu.readings l) (le_max_left _ _) l S i q
    (menu.protect l)ᶜ (parityOn (menu.protect l)ᶜ S)
    (fun hi => ⟨Finset.mem_compl.mpr hi, le_max_right _ _, rfl⟩)
  exact ⟨ok, Nat.add_le_add_left (Nat.mul_le_mul_left w paid) _⟩

/-- Joint optimization over hidden installations, one-bit codes and adaptive
readers reduces exactly to choosing a single layout from the menu. -/
theorem hidden_iff (two : 2 ≤ Fintype.card I) (w budget : ℕ) :
    (∃ install : Finset I → L, ∃ store : Finset I → Bool, ∃ read,
      menu.Meets w budget install store read) ↔ ∃ l, menu.bill w l ≤ budget := by
  constructor
  · rintro ⟨_, _, _, h⟩
    obtain ⟨_, cost⟩ := menu.hidden_lower two h
    exact ⟨_, cost⟩
  · rintro ⟨l, cost⟩
    refine ⟨fun _ => l, parityOn (menu.protect l)ᶜ, menu.decode l, fun S i q => ?_⟩
    obtain ⟨ok, paid⟩ := menu.fixed_attained w l S i q
    exact ⟨ok, paid.trans cost⟩

end

section
variable [DecidableEq I]

/-- At a fixed layout's optimum, the exposed set determines the partition
of contexts whenever at least two wires remain exposed. -/
theorem fixed_unique {l : L} (two : 2 ≤ (menu.protect l)ᶜ.card)
    {w : ℕ} (positive : 0 < w) {store : Finset I → Bool}
    {read : Bool → I → I → Test I Bool Bool}
    (h : menu.Meets w (menu.bill w l) (fun _ => l) store read) (S : Finset I) :
    store S = (store ∅ != parityOn (menu.protect l)ᶜ S) := by
  have exactTarget : Handles (menu.protect l)ᶜ store (fun m i => read m i i)
      ((menu.protect l)ᶜ.card - 1) := by
    intro T i hi
    obtain ⟨ok, paid⟩ := h T i i
    have eq : menu.price l i = spike i := by funext j; simp [price, Finset.mem_compl.mp hi]
    rw [eq, bill] at paid
    have bound := Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_left paid) positive
    rw [readings, max_eq_right (by omega)] at bound
    exact ⟨ok, bound⟩
  exact spike_unique (Finset.card_pos.mp (by omega)) exactTarget S

/-- An optimal encoder reveals exactly which sensors were protected.
Compare its message on the empty world and on each singleton. -/
theorem protected_iff {l : L} (two : 2 ≤ (menu.protect l)ᶜ.card)
    {w : ℕ} (positive : 0 < w) {store : Finset I → Bool}
    {read : Bool → I → I → Test I Bool Bool}
    (h : menu.Meets w (menu.bill w l) (fun _ => l) store read) (i : I) :
    i ∈ menu.protect l ↔ store {i} = store ∅ := by
  rw [menu.fixed_unique two positive h {i}]
  by_cases hi : i ∈ menu.protect l
  · have eq : {i} ∩ (menu.protect l)ᶜ = ∅ := by
      ext j
      by_cases hj : j = i <;> simp [hj, hi]
    rw [parityOn, eq]
    simp [hi]
  · have eq : {i} ∩ (menu.protect l)ᶜ = ({i} : Finset I) := by
      ext j
      by_cases hj : j = i <;> simp [hj, hi]
    rw [parityOn, eq]
    simp [hi]

end

end Menu

end Rati.Counterfactual.SharedPremise

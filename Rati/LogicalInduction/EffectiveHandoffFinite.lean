/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveHandoffCriterion
import Rati.LogicalInduction.EffectiveRelayCriterion

/-!
# A designated calendar with finitely many other readers

Taking the largest of finitely many personal horizons adds at most
that many dates to the overlap of the designated calendar. Conversely,
the attack for unbounded overlap already gives the current-price reader
horizon zero. Thus a single additional reader tests the finite criterion.
-/

namespace Rati.LogicalInduction.Universal.Effective.Corner

open Reader Finset

namespace Calendar

/-- Only dates in the preceding `H` slots can still have open copies. -/
theorem bounded_horizon (H : ℕ) : Bounded (fun n => n + H) H := by
  intro n
  have sub : prior (fun i => i + H) n n ⊆ Ico (n - H) n := by
    intro i hi
    obtain ⟨earlier, openNow⟩ := mem_filter.mp hi
    exact mem_Ico.mpr ⟨Nat.sub_le_iff_le_add.mpr openNow, mem_range.mp earlier⟩
  exact (card_le_card sub).trans (by rw [Nat.card_Ico]; omega)

theorem overlap_horizon (H : ℕ) : Overlap (fun n => n + H) :=
  ⟨H, bounded_horizon H⟩

theorem Overlap.max {h g : ℕ → ℕ} (left : Overlap h) (right : Overlap g) :
    Overlap (fun n => max (h n) (g n)) := by
  obtain ⟨A, ha⟩ := left
  obtain ⟨B, hb⟩ := right
  refine ⟨A + B, fun n => ?_⟩
  have sub : prior (fun i => Max.max (h i) (g i)) n n ⊆ prior h n n ∪ prior g n n := by
    intro i hi
    obtain ⟨early, openNow⟩ := mem_filter.mp hi
    exact mem_union.mpr ((le_max_iff.mp openNow).imp
      (fun le => mem_filter.mpr ⟨early, le⟩) (fun le => mem_filter.mpr ⟨early, le⟩))
  exact (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add (ha n) (hb n)))

end Calendar

namespace Handoff

variable {h : ℕ → ℕ}

/-- A designated reference reader and two finite families of other
readers, each of whom has its own fixed horizon. -/
def FiniteProtects (h : ℕ → ℕ) : Prop :=
  ∀ (d : Calendar.Menu h) (L R : Set Personal.Menu), L.Finite → R.Finite →
    ∃ P : Prices, UnitPrices P ∧
      ¬ ExploitsStream stream payout P (d.run false P) ∧
      IsLogicalInductorStream stream payout ((fun m => m.reader.run false P) '' L) P ∧
      IsLogicalInductorStream stream payout ((fun m => m.reader.run true P) '' R) P

private def enlarge {g : ℕ → ℕ} (le : ∀ n, h n ≤ g n) (d : Calendar.Menu h) :
    Calendar.Menu g where
  choose := d.choose
  finite := d.finite
  listed x n hist j late := d.listed x n hist j ((le n).trans_lt late)

theorem finite_of_overlap (cap : Calendar.Overlap h) : FiniteProtects h := by
  intro d L R left right
  have finite := left.union right
  obtain ⟨H, bound⟩ := (finite.image Personal.Menu.horizon).bddAbove
  let g n := max (h n) (n + H)
  have now (n : ℕ) : n ≤ g n := (Nat.le_add_right n H).trans (le_max_right ..)
  have overlap : Calendar.Overlap g := cap.max (Calendar.overlap_horizon H)
  let lead : Calendar.Menu g := enlarge (fun _ => le_max_left ..) d
  let lift (m : ↥(L ∪ R)) : Calendar.Menu g := enlarge (fun n =>
    (Nat.add_le_add_left (bound ⟨m.val, m.property, rfl⟩) n).trans (le_max_right ..)) m.val.reader
  let : Countable ↥(L ∪ R) := finite.countable.to_subtype
  have count := Set.countable_range lift
  obtain ⟨P, prices, ls, rs⟩ := Calendar.Menu.protects now overlap (count.insert lead) count
  refine ⟨P, prices, ls _ ⟨lead, .inl rfl, rfl⟩, ?_, ?_⟩
  · rintro _ ⟨m, hm, rfl⟩
    exact ls _ ⟨lift ⟨m, .inl hm⟩, .inr (Set.mem_range_self _), rfl⟩
  rintro _ ⟨m, hm, rfl⟩
  exact rs _ ⟨lift ⟨m, .inr hm⟩, Set.mem_range_self _, rfl⟩

/-- Unbounded overlap defeats the designated reader's protection even
with no additional reference readers and one current-copy reader. -/
theorem finite_iff (today : ∀ n, n ≤ h n) : FiniteProtects h ↔ Calendar.Overlap h := by
  refine ⟨fun safe => ?_, finite_of_overlap⟩
  by_contra wide
  obtain ⟨d, win, _⟩ := Relay.attack wide
  let lead := d.menu id id false today
  let current := d.menu id id true today
  let other : Personal.Menu := ⟨0, {
    choose := current.choose
    finite := current.finite
    listed := by
      intro x n hist j late mem
      have eq : j = n := d.narrow true (digit n x) n hist j mem
      exact late.not_ge eq.le }⟩
  obtain ⟨P, prices, l, _, r⟩ := safe lead ∅ {other} Set.finite_empty (Set.finite_singleton _)
  obtain ⟨s, gain⟩ := (win P prices).2
  cases s
  · exact l gain
  exact r _ ⟨other, rfl, rfl⟩ gain

end Handoff
end Rati.LogicalInduction.Universal.Effective.Corner

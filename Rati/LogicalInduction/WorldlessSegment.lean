/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.WorldlessWealth
import Rati.LogicalInduction.WorldlessSymmetry

/-!
# Why testing nonempty scalar profiles separately does not suffice

Use the segment between the origin and a formal point `(1, α)`, where
`α` is a missing cut. The origin is compatible and the formal midpoint
pays every demand at factor two. But any scalar profile pricing the
first coordinate strictly positively would supply the missing scalar.
A single bet on that coordinate violates the residual test at every
finite factor.
-/

namespace Rati.LogicalInduction.Worldless.Segment

open Universal

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  (w : CutWorld Unit R)

/-- The common lower bounds at the origin and the formal endpoint. -/
def evidence : QuoteCone Bool R :=
  {z | z.2 ≤ 0 ∧ (Finsupp.single () (z.1 true), z.2 - z.1 false) ∈ w.cone}

theorem regular : Regular (evidence w) := by
  let ok := w.regular.ok
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro b
    simp [evidence, ok.cash]
  · intro q r a b h k
    refine ⟨add_nonpos h.1 k.1, ?_⟩
    simp only [Finsupp.add_apply, Finsupp.single_add, add_sub_add_comm]
    exact ok.add h.2 k.2
  · intro q b h c hc
    refine ⟨mul_nonpos_of_nonneg_of_nonpos hc h.1, ?_⟩
    simpa only [Finsupp.smul_apply, Finsupp.smul_single, smul_eq_mul, mul_sub] using
      ok.scale h.2 c hc
  · intro q b h
    refine ⟨le_of_forall_lt_imp_le_of_dense (fun a ha => (h a ha).1),
      w.regular.closed _ _ fun a ha => ?_⟩
    simpa only [add_sub_cancel_right] using (h (a + q false) (lt_sub_iff_add_lt.mp ha)).2
  intro q
  obtain ⟨b, hb⟩ := w.regular.unit (Finsupp.single () (q true))
  exact ⟨min 0 (b + q false), min_le_left ..,
    ok.weaken hb (sub_le_iff_le_add.mpr (min_le_right _ _))⟩

theorem live : (profiles (evidence w)).Nonempty :=
  ⟨fun _ => 0, fun q b h => by simpa [value] using h.1⟩

private theorem midpoint {m : ℕ} (t : Bet (fun _ => evidence w) m) :
    (Finsupp.single () (t.shares true), 2 * t.demand 2 - t.shares false) ∈ w.cone := by
  have low := t.low
  unfold Bet.demand
  rcases le_total t.threshold 0 with h | h
  · exact w.regular.ok.weaken low.2 (by linarith)
  have high := w.decides (Finsupp.single () (t.shares true)) (t.threshold - t.shares false)
  rcases high with yes | no
  · exact w.regular.ok.weaken yes (by linarith [low.1])
  apply (t.possible _).elim
  refine ⟨neg_nonpos.mpr h, ?_⟩
  simpa only [Finsupp.neg_apply, Finsupp.single_neg, neg_sub_neg, neg_sub] using no

theorem packs (m : ℕ) : Packs (fun _ => evidence w) m 2 := by
  intro ts cancel
  have total : (Finsupp.single () ((ts.map Bet.shares).sum true),
      2 * (ts.map (Bet.demand 2)).sum - (ts.map Bet.shares).sum false) ∈ w.cone := by
    clear cancel
    induction ts with
    | nil => simp [w.regular.ok.cash]
    | cons t ts ih =>
      simp only [List.map_cons, List.sum_cons, Finsupp.add_apply, Finsupp.single_add,
        mul_add, add_sub_add_comm]
      exact w.regular.ok.add (midpoint w t) ih
  rw [cancel, Finsupp.zero_apply, Finsupp.zero_apply, Finsupp.single_zero,
    w.regular.ok.cash] at total
  linarith

variable [Archimedean R]

private theorem zero_cap (gap : ¬ (profiles w.cone).Nonempty)
    (p : Bool → R) (hp : p ∈ profiles (evidence w)) : p false ≤ 0 := by
  have valid : p ∈ profiles (Symmetry.mirror w) := by
    intro q b h
    have nonpos := w.regular.ok.add h.1 h.2
    rw [add_neg_cancel, w.regular.ok.cash] at nonpos
    exact hp q b ⟨by linarith, h.1⟩
  exact le_of_not_gt fun ht => gap ⟨_, Symmetry.project w valid ht⟩

/-- Every cancellation test passes and a scalar reading exists. The
single residual share in this test still rules out every safe market. -/
theorem fails (gap : ¬ (profiles w.cone).Nonempty) (m : ℕ) {D : R} (pos : 0 < D) :
    ¬ Checks (fun _ => evidence w) m D := by
  intro h
  let t : Bet (fun _ => evidence w) m :=
    ⟨m, le_rfl, Finsupp.single false 1, 0, by simp [evidence, w.regular.ok.cash],
     1/2, by norm_num [evidence, w.regular.ok.cash]⟩
  have cap := h [t] m 0 (by
    intro p hp
    simpa [t, value_single] using zero_cap w gap p hp)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    t, Bet.demand, zero_add, sub_zero] at cap
  exact (not_le_of_gt (by positivity)) cap

theorem no_market (gap : ¬ (profiles w.cone).Nonempty) :
    ¬ ∃ P, Safe (fun _ => evidence w) P Set.univ := by
  rw [exists_iff_checks monotone_const (fun _ => (regular w).ok)]
  rintro ⟨_, m, _, one, test⟩
  exact fails w gap m (zero_lt_one.trans_le one) test

end Rati.LogicalInduction.Worldless.Segment

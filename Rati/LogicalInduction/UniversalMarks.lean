/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalAffine
import Rati.LogicalInduction.UniversalCut
import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# When a system of cuts has exact quotes

Portfolios whose lower and upper cuts meet at a price in the field form
a subspace. The prices are linear there and extend to the full space.
Over a conditionally complete ordered field every two-sided finite cut is
of this form. Unbounded directions need no quote constraint.
-/

namespace Rati.LogicalInduction.Universal

variable {Φ World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {W : WorldStream World} {eval : World → Φ → R} {P : Market Φ R}

variable {C : QuoteCone Φ R} {q r : Portfolio Φ R} {a b : R}

/-- The strict comparisons for a quote, leaving open what happens at equality. -/
structure Mark (C : QuoteCone Φ R) (q : Portfolio Φ R) (a : R) : Prop where
  lower : ∀ t < a, (q, t) ∈ C
  upper : ∀ t > a, (-q, -t) ∈ C

theorem Mark.le (h : Mark C q a) (ok : Coherent C) (mem : (q, b) ∈ C) : b ≤ a := by
  by_contra! lt
  obtain ⟨t, ha, hb⟩ := exists_between lt
  exact hb.not_ge (ok.compare mem (h.upper t ha))

theorem Mark.unique (h : Mark C q a) (ok : Coherent C) (k : Mark C q b) : a = b := by
  rcases lt_trichotomy a b with lt | eq | gt
  · obtain ⟨t, ht, lt'⟩ := exists_between lt
    exact (ht.not_ge (h.le ok (k.lower t lt'))).elim
  · exact eq
  obtain ⟨t, ht, gt'⟩ := exists_between gt
  exact (ht.not_ge (k.le ok (h.lower t gt'))).elim

theorem Mark.neg (h : Mark C q a) : Mark C (-q) (-a) where
  lower t ht := by simpa using h.upper (-t) (by linarith)
  upper t ht := by simpa using h.lower (-t) (by linarith)

theorem Mark.zero (ok : Coherent C) : Mark C 0 0 where
  lower t ht := (ok.cash _).mpr ht.le
  upper t ht := by rw [neg_zero, ok.cash]; exact neg_nonpos.mpr ht.le

theorem Mark.add (ok : Coherent C) (h : Mark C q a) (k : Mark C r b) :
    Mark C (q+r) (a+b) where
  lower t ht := by
    let u := (t+a-b)/2
    have m := ok.add (h.lower u (by unfold u; linarith))
      (k.lower (t-u) (by unfold u; linarith))
    rwa [add_sub_cancel] at m
  upper t ht := by
    let u := (t+a-b)/2
    have m := ok.add (h.upper u (by unfold u; linarith))
      (k.upper (t-u) (by unfold u; linarith))
    rwa [← neg_add, ← neg_add, add_sub_cancel] at m

private theorem Mark.scale (ok : Coherent C) (h : Mark C q a) {c : R} (hc : 0 < c) :
    Mark C (c • q) (c*a) where
  lower t ht := by
    have m := ok.scale (h.lower (t/c) ((div_lt_iff₀' hc).mpr ht)) c hc.le
    rwa [mul_div_cancel₀ _ hc.ne'] at m
  upper t ht := by
    have m := ok.scale (h.upper (t/c) ((lt_div_iff₀' hc).mpr ht)) c hc.le
    rwa [smul_neg, mul_neg, mul_div_cancel₀ _ hc.ne'] at m

theorem Mark.smul (ok : Coherent C) (h : Mark C q a) (c : R) :
    Mark C (c • q) (c*a) := by
  rcases lt_trichotomy c 0 with neg | rfl | pos
  · simpa using h.neg.scale ok (neg_pos.mpr neg)
  · simpa using (Mark.zero ok)
  exact h.scale ok pos

/-- Every marked direction has a uniquely specified value. -/
private def marked (C : QuoteCone Φ R) (ok : Coherent C) : Submodule R (Portfolio Φ R) where
  carrier := {q | ∃ a, Mark C q a}
  zero_mem' := ⟨0, Mark.zero ok⟩
  add_mem' := by
    rintro q r ⟨a, h⟩ ⟨b, k⟩
    exact ⟨_, h.add ok k⟩
  smul_mem' := by
    rintro c q ⟨a, h⟩
    exact ⟨_, h.smul ok c⟩

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem value_linear (f : Portfolio Φ R →ₗ[R] R) (q : Portfolio Φ R) :
    value (fun x => f (Finsupp.single x 1)) q = f q := by
  classical
  have eq : (∑ i ∈ q.support, q i • Finsupp.single i (1 : R)) = q := by
    simp only [Finsupp.smul_single, smul_eq_mul, mul_one]
    exact Finsupp.sum_single q
  conv => rhs; rw [← eq]
  simp only [map_sum, map_smul, smul_eq_mul, value, Finsupp.sum]

theorem Coherent.price (ok : Coherent C) :
    ∃ p : Φ → R, ∀ q b, Mark C q b → value p q = b := by
  let V := marked C ok
  have marks (q : V) : ∃ b, Mark C q.val b := q.property
  choose f fit using marks
  let F : V →ₗ[R] R :=
    { toFun := f
      map_add' := fun q r => (fit (q+r)).unique ok ((fit q).add ok (fit r))
      map_smul' := fun a q => (fit (a • q)).unique ok ((fit q).smul ok a) }
  obtain ⟨g, hg⟩ := F.exists_extend
  refine ⟨fun x => g (Finsupp.single x 1), fun q b h => ?_⟩
  let v : V := ⟨q, b, h⟩
  rw [value_linear]
  exact (show g q = f v from DFunLike.congr_fun hg v).trans ((fit v).unique ok h)

/-- The least-upper-bound principle stated without choosing a supremum
operation. This also makes sense as a test on an incomplete field. -/
def HasSuprema (R : Type*) [LinearOrder R] : Prop :=
  ∀ S : Set R, S.Nonempty → BddAbove S → ∃ x, IsLUB S x

/-- A lower bound and an upper bound suffice for realization of a decided cut. -/
theorem Coherent.has_mark (ok : Coherent C) (complete : Decides C)
    (lub : HasSuprema R) (low : (q, a) ∈ C) (high : (-q, b) ∈ C) :
    ∃ x, Mark C q x := by
  let S := {x | (q, x) ∈ C}
  have live : S.Nonempty := ⟨a, low⟩
  have cap : BddAbove S := ⟨-b, fun _ h => ok.compare h (by rwa [neg_neg])⟩
  obtain ⟨x, top⟩ := lub S live cap
  refine ⟨x, ⟨?_, ?_⟩⟩
  · intro t ht
    by_contra missing
    exact ht.not_ge (top.2 fun _ h => le_of_not_gt fun gt => missing (ok.weaken h gt.le))
  · intro t ht
    exact (complete q t).resolve_left fun h => ht.not_ge (top.1 h)

theorem hasSuprema_of_complete (K : Type*) [ConditionallyCompleteLinearOrder K] :
    HasSuprema K := fun _ h b => ⟨_, isLUB_csSup h b⟩

end Rati.LogicalInduction.Universal

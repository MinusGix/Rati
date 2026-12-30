/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalChanges
import Rati.LogicalInduction.UniversalFixedTests

/-!
# Persistence freezes the values of binary tests

A portfolio paying either of two amounts can be oriented to test either
outcome. Losing one amount makes the other an exact bound at the later
date. Persistence carries that bound back to the earlier date. A single
cutoff works for every two-valued portfolio, with no common choice of
amounts and no assumption that the language contains Boolean operations.
-/

namespace Rati.LogicalInduction.Universal

variable {Φ World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {W : WorldStream World} {eval : World → Φ → R}
  {s t : Set World} {q : Portfolio Φ R} {v w : World}

/-- The two amounts can be arbitrary and need not both occur. -/
def TwoValued (s : Set World) (eval : World → Φ → R) (q : Portfolio Φ R) : Prop :=
  ∃ a b : R, ∀ w ∈ s, value (eval w) q = a ∨ value (eval w) q = b

/-- Two-valued portfolios distinguish any two different payoff profiles. -/
def BinaryTests (s : Set World) (eval : World → Φ → R) : Prop :=
  ∀ w ∈ s, ∀ v ∈ s, eval w ≠ eval v →
    ∃ q, TwoValued s eval q ∧ value (eval w) q ≠ value (eval v) q

section Algebra
omit [LinearOrder R] [IsStrictOrderedRing R]

theorem TwoValued.mono (two : TwoValued s eval q) (sub : t ⊆ s) : TwoValued t eval q := by
  obtain ⟨a, b, h⟩ := two
  exact ⟨a, b, fun w hw => h w (sub hw)⟩

theorem TwoValued.exhaust (two : TwoValued s eval q) (hw : w ∈ s) (hv : v ∈ s)
    (ne : value (eval w) q ≠ value (eval v) q) :
    ∀ z ∈ s, value (eval z) q = value (eval w) q ∨ value (eval z) q = value (eval v) q := by
  obtain ⟨a, b, h⟩ := two
  intro z hz
  rcases h w hw with e | e <;> rcases h v hv with f | f
  · exact (ne (e.trans f.symm)).elim
  · rw [e, f]; exact h z hz
  · rw [e, f]; exact (h z hz).symm
  exact (ne (e.trans f.symm)).elim

theorem BinaryTests.mono (tests : BinaryTests s eval) (sub : t ⊆ s) : BinaryTests t eval := by
  intro w hw v hv ne
  obtain ⟨q, two, diff⟩ := tests _ (sub hw) _ (sub hv) ne
  exact ⟨q, two.mono sub, diff⟩

theorem BinaryTests.of_claims
    (claims : ∀ x, ∃ a b : R, ∀ w ∈ s, eval w x = a ∨ eval w x = b) : BinaryTests s eval := by
  intro w _ v _ diff
  obtain ⟨x, ne⟩ := Function.ne_iff.mp diff
  obtain ⟨a, b, h⟩ := claims x
  refine ⟨Finsupp.single x 1, ⟨a, b, ?_⟩, by simpa using ne⟩
  simpa using h

theorem BinaryTests.of_bits (bit : ∀ w ∈ s, ∀ x, eval w x = 0 ∨ eval w x = 1) :
    BinaryTests s eval :=
  of_claims fun x => ⟨0, 1, fun w hw => bit w hw x⟩

end Algebra

/-- After a single common date, every still available value of every
two-valued portfolio remains available. The later witness can depend on
the portfolio and the date. -/
theorem Persists.two_values (keep : Persists W eval) :
    ∃ m, ∀ i ≥ m, ∀ n ≥ i, ∀ q, TwoValued (W.atDay i) eval q →
      ∀ w ∈ W.atDay i, ∃ v ∈ W.atDay n, value (eval v) q = value (eval w) q := by
  obtain ⟨m, D, one, retain⟩ := keep
  refine ⟨m, fun i hi n hn q two w hw => ?_⟩
  have back := retain i hi n hn
  obtain ⟨v, hv⟩ : (W.atDay n).Nonempty := by
    by_contra empty
    have bad := back 0 0 (-1) (by simp) (fun z hz => (empty ⟨z, hz⟩).elim) w hw
    rw [value_zero] at bad
    linarith
  by_contra! gone
  let a := value (eval v) q
  have options := two.exhaust hw (W.anti hn hv) (gone v hv).symm
  have fixed (z) (hz : z ∈ W.atDay n) : value (eval z) q = a :=
    (options z (W.anti hn hz)).resolve_left (gone z hz)
  rcases lt_or_gt_of_ne (gone v hv) with lt | gt
  · have low (z) (hz : z ∈ W.atDay i) : a ≤ value (eval z) q :=
      (options z hz).elim (fun e => lt.le.trans_eq e.symm) (fun e => e.ge)
    have bad := back q a a low (fun z hz => (fixed z hz).le) w hw
    rw [sub_self, mul_zero, sub_nonpos] at bad
    exact lt.not_ge bad
  have high (z) (hz : z ∈ W.atDay i) : value (eval z) q ≤ a :=
    (options z hz).elim (fun e => e.trans_le gt.le) (fun e => e.le)
  have bad := back (-q) (-a) (-a)
    (fun z hz => by rw [value_neg]; exact neg_le_neg (high z hz))
    (fun z hz => by rw [value_neg, fixed z hz]) w hw
  rw [value_neg, sub_self, mul_zero, sub_nonpos, neg_le_neg_iff] at bad
  exact gt.not_ge bad

/-- The date is uniform in the claim, even for infinitely many claims. -/
theorem Persists.binary_values (keep : Persists W eval)
    (bit : ∀ w ∈ W.atDay 0, ∀ x, eval w x = 0 ∨ eval w x = 1) :
    ∃ m, ∀ i ≥ m, ∀ n ≥ i, ∀ x, ∀ w ∈ W.atDay i, ∃ v ∈ W.atDay n, eval v x = eval w x := by
  obtain ⟨m, retain⟩ := keep.two_values
  refine ⟨m, fun i hi n hn x => ?_⟩
  have two : TwoValued (W.atDay i) eval (Finsupp.single x 1) :=
    ⟨0, 1, fun w hw => by simpa using bit w (W.anti (Nat.zero_le i) hw) x⟩
  simpa using retain i hi n hn _ two

/-- A unit rescaling of a two-valued test has range exactly one as
long as both of its original values are still available. -/
theorem TwoValued.unit (two : TwoValued s eval q) (hw : w ∈ s) (hv : v ∈ s)
    (ne : value (eval w) q ≠ value (eval v) q) :
    ∃ r, Spread s eval r 1 ∧ ∀ t : Set World,
      (∃ z ∈ t, value (eval z) q = value (eval w) q) →
      (∃ z ∈ t, value (eval z) q = value (eval v) q) → ¬ Spread t eval r (1 / 2) := by
  let d := |value (eval w) q - value (eval v) q|
  have pos : 0 < d := abs_pos.mpr (sub_ne_zero.mpr ne)
  have width : Spread s eval q d := by
    intro x hx y hy
    have side := two.exhaust hw hv ne
    rcases side x hx with e | e <;> rcases side y hy with f | f <;> rw [e, f]
    · rw [sub_self]; exact pos.le
    · exact le_abs_self _
    · rw [show d = |value (eval v) q - value (eval w) q| from abs_sub_comm ..]
      exact le_abs_self _
    rw [sub_self]; exact pos.le
  refine ⟨_, width.normalize pos, ?_⟩
  rintro t ⟨x, hx, ex⟩ ⟨y, hy, ey⟩ small
  have bound : |value (eval x) (d⁻¹ • q) - value (eval y) (d⁻¹ • q)| ≤ 1 / 2 :=
    abs_le.mpr ⟨by linarith [small y hy x hx], small x hx y hy⟩
  rw [value_smul, value_smul, ex, ey, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr pos)] at bound
  change d⁻¹ * d ≤ 1 / 2 at bound
  rw [inv_mul_cancel₀ pos.ne'] at bound
  norm_num at bound

end Rati.LogicalInduction.Universal

/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalPacking
import Rati.LogicalInduction.UniversalAffine

/-!
# Extending approximate prices over an incomplete field

A quote is required to meet every lower cut up to `ε` *times the payoff
spread*. This forces exact agreement on all affine identities, even those
involving many claims. Coordinatewise rounding need not preserve them.

When one more claim is introduced there are two possibilities. An exact
hedge pins its price. Otherwise `hedge_or_gap` supplies uniform room between
all the lower and upper constraints, however many of them there are. An
arbitrarily small increase in tolerance then lets us work over the original
field, keeping all previously assigned prices fixed.
-/

namespace Rati.LogicalInduction.Universal

variable {Φ World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {W : WorldStream World} {eval : World → Φ → R} {P : Market Φ R}

variable {s : Set World} {C : QuoteCone Φ R} {t : Finset Φ} {p : Φ → R} {α β : R}

/-- An approximate maximum only uses the Archimedean property. -/
theorem near_max [Archimedean R] {S : Set R} (live : S.Nonempty)
    (cap : BddAbove S) {ε : R} (pos : 0 < ε) :
    ∃ a ∈ S, ∀ b ∈ S, b ≤ a + ε := by
  obtain ⟨x, hx⟩ := live
  obtain ⟨B, bound⟩ := cap
  by_contra! improve
  have many (k : ℕ) : ∃ y ∈ S, x + k * ε ≤ y := by
    induction k with
    | zero => exact ⟨x, hx, by simp⟩
    | succ k ih =>
      obtain ⟨y, hy, more⟩ := ih
      obtain ⟨z, hz, step⟩ := improve y hy
      exact ⟨z, hz, by rw [Nat.cast_succ, add_mul, one_mul]; linarith⟩
  obtain ⟨k, hk⟩ := Archimedean.arch (B - x + 1) pos
  rw [nsmul_eq_mul] at hk
  obtain ⟨y, hy, large⟩ := many k
  linarith [bound hy]

theorem Spread.add {q r : Portfolio Φ R} {d e : R} (h : Spread s eval q d)
    (k : Spread s eval r e) : Spread s eval (q+r) (d+e) := by
  intro w hw v hv
  rw [value_add, value_add]
  linarith [h w hw v hv, k w hw v hv]

theorem Spread.smul {q : Portfolio Φ R} {d : R} (h : Spread s eval q d)
    (c : R) (hc : 0 ≤ c) : Spread s eval (c • q) (c*d) := by
  intro w hw v hv
  rw [value_smul, value_smul, ← mul_sub]
  exact mul_le_mul_of_nonneg_left (h w hw v hv) hc

/-- Approximate all portfolio price constraints on a finite set of claims. -/
def FitsOn (C : QuoteCone Φ R) (s : Set World) (eval : World → Φ → R)
    (t : Finset Φ) (α : R) (p : Φ → R) : Prop :=
  ∀ (q : Portfolio Φ R), q.support ⊆ t → ∀ b, (q, b) ∈ C →
    ∀ d ≥ 0, Spread s eval q d → b ≤ value p q + α*d

variable [DecidableEq Φ] {x : Φ}

/-- Adjusting the price of `x` upwards by `u` must meet the constraints with
`q x = 1`. The constraints for `q x = -1` bound `-u` from below. -/
private def shifts (C : QuoteCone Φ R) (s : Set World) (eval : World → Φ → R)
    (t : Finset Φ) (x : Φ) (β : R) (p : Φ → R) (a : R) : Set R :=
  {u | ∃ q : Portfolio Φ R, q.support ⊆ insert x t ∧ q x = a ∧
    ∃ b, (q, b) ∈ C ∧ ∃ d ≥ 0, Spread s eval q d ∧ u = b - value p q - β*d}

omit [LinearOrder R] [IsStrictOrderedRing R] in
private theorem drop_zero {q : Portfolio Φ R}
    (small : q.support ⊆ insert x t) (zero : q x = 0) : q.support ⊆ t := by
  intro i hi
  rcases Finset.mem_insert.mp (small hi) with rfl | h
  · exact (Finsupp.mem_support_iff.mp hi zero).elim
  exact h

private theorem shifts_compatible (ok : Coherent C) (fit : FitsOn C s eval t α p)
    {q r : Portfolio Φ R} {b c d e : R}
    (hq : q.support ⊆ insert x t) (qx : q x = 1)
    (bq : (q, b) ∈ C) (hd : 0 ≤ d) (width : Spread s eval q d)
    (hr : r.support ⊆ insert x t) (rx : r x = -1)
    (cr : (r, c) ∈ C) (he : 0 ≤ e) (width' : Spread s eval r e) (β : R) :
    b - value p q - β*d + (c - value p r - β*e) ≤ -(β-α)*(d+e) := by
  have small : (q+r).support ⊆ t :=
    drop_zero (Finsupp.support_add.trans (Finset.union_subset hq hr)) (by simp [qx, rx])
  have bound := fit _ small _ (ok.add bq cr) _ (add_nonneg hd he) (width.add width')
  rw [value_add] at bound
  linarith

/-- Even when the new claim itself has unbounded payoff, any finite-range
position in it supplies a finite-range position on the opposite side. -/
private theorem opposite_shift (valid : Valid C s eval) (live : s.Nonempty) {a : R}
    (haveSide : (shifts C s eval t x β p a).Nonempty) :
    (shifts C s eval t x β p (-a)).Nonempty := by
  obtain ⟨_, q, small, eq, _, _, d, hd, width, _⟩ := haveSide
  obtain ⟨w, hw⟩ := live
  have low (v) (hv : v ∈ s) : value (eval w) (-q) - d ≤ value (eval v) (-q) := by
    linarith [width.neg w hw v hv]
  exact ⟨_, -q, by simpa using small, by simpa using congrArg Neg.neg eq,
    _, valid _ _ low, d, hd, width.neg, rfl⟩

private theorem find_shift [Archimedean R] (ok : Coherent C) (valid : Valid C s eval)
    (live : s.Nonempty)
    (fit : FitsOn C s eval t α p) (slack : α < β) :
    ∃ u : R, (∀ v ∈ shifts C s eval t x β p 1, v ≤ u) ∧
      (∀ v ∈ shifts C s eval t x β p (-1), v ≤ -u) := by
  let L := shifts C s eval t x β p 1
  let U := shifts C s eval t x β p (-1)
  have pair (a) (ha : a ∈ L) (b) (hb : b ∈ U) : a+b ≤ 0 := by
    obtain ⟨q, hq, qx, c, cq, d, hd, width, rfl⟩ := ha
    obtain ⟨r, hr, rx, c', cr, e, he, width', rfl⟩ := hb
    exact (shifts_compatible ok fit hq qx cq hd width hr rx cr he width' β).trans
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sub_nonneg.mpr slack.le))
        (add_nonneg hd he))
  rcases hedge_or_gap s eval (Finset.mem_insert_self x t) with
      ⟨q, small, qx, width⟩ | ⟨δ, hd, gap⟩
  · obtain ⟨w, hw⟩ := live
    let b := value (eval w) q
    have lower : (q, b) ∈ C := valid _ _ fun v hv => sub_nonpos.mp (width w hw v hv)
    have upper : (-q, -b) ∈ C := valid _ _ fun v hv => by
      rw [value_neg]
      exact neg_le_neg (sub_nonpos.mp (width v hv w hw))
    have l : b - value p q ∈ L :=
      ⟨q, small, qx, b, lower, 0, le_rfl, width, by simp⟩
    have u : -(b - value p q) ∈ U :=
      ⟨-q, by simpa using small, by simp [qx], -b, upper, 0, le_rfl, width.neg, by
        rw [value_neg]; ring⟩
    refine ⟨b - value p q, fun a ha => ?_, fun a ha => ?_⟩
    · linarith [pair _ ha _ u]
    · linarith [pair _ l _ ha]
  · by_cases lo : L.Nonempty
    · obtain ⟨b, hb⟩ := opposite_shift valid live lo
      have cap : BddAbove L := ⟨-b, fun a ha => by linarith [pair _ ha _ hb]⟩
      obtain ⟨a, ha, lim⟩ := near_max lo cap (mul_pos (sub_pos.mpr slack) hd)
      refine ⟨a + (β-α)*δ, lim, ?_⟩
      obtain ⟨q, hq, qx, c, cq, d, wd, width, rfl⟩ := ha
      rintro _ ⟨r, hr, rx, c', cr, e, he, width', rfl⟩
      have le := (gap q hq qx d wd width).trans (le_add_of_nonneg_right he)
      have small := mul_le_mul_of_nonneg_left le (sub_nonneg.mpr slack.le)
      linarith [shifts_compatible ok fit hq qx cq wd width hr rx cr he width' β]
    · refine ⟨0, fun v hv => (lo ⟨v, hv⟩).elim, fun v hv => ?_⟩
      have nonempty := opposite_shift valid live (Set.nonempty_of_mem hv)
      rw [neg_neg] at nonempty
      exact (lo nonempty).elim

/-- Assign one more price, without changing old ones. The tolerance can
be chosen arbitrarily close to its old value. -/
theorem FitsOn.extend [Archimedean R] (ok : Coherent C) (valid : Valid C s eval)
    (live : s.Nonempty)
    (fit : FitsOn C s eval t α p) (slack : α < β) :
    ∃ p', FitsOn C s eval (insert x t) β p' ∧ ∀ y ∈ t, p' y = p y := by
  have old (q : Portfolio Φ R) (small : q.support ⊆ t) (b) (mem : (q,b) ∈ C)
      (d) (hd : 0 ≤ d) (width : Spread s eval q d) : b ≤ value p q + β*d :=
    (fit _ small _ mem d hd width).trans
      (add_le_add_right (mul_le_mul_of_nonneg_right slack.le hd) _)
  by_cases hx : x ∈ t
  · rw [Finset.insert_eq_of_mem hx]
    exact ⟨p, old, by simp⟩
  obtain ⟨u, L, U⟩ := find_shift (x := x) ok valid live fit slack
  let p' := p + Pi.single x u
  have adj (q) : value p' q = value p q + q x * u := by
    rw [value_add_left, value_single_left]
  have unit (q : Portfolio Φ R) (small : q.support ⊆ insert x t) (a : |q x| = 1)
      (b) (mem : (q,b) ∈ C) (d) (hd : 0 ≤ d) (width : Spread s eval q d) :
      b ≤ value p' q + β*d := by
    rw [adj]
    rcases (abs_eq (by norm_num : (0 : R) ≤ 1)).mp a with eq | eq
    · rw [eq, one_mul]
      linarith [L _ ⟨q, small, eq, b, mem, d, hd, width, rfl⟩]
    · rw [eq, neg_one_mul]
      linarith [U _ ⟨q, small, eq, b, mem, d, hd, width, rfl⟩]
  refine ⟨p', ?_, fun y hy => by
    simp [p', Pi.single_eq_of_ne (show y ≠ x from fun eq => hx (eq ▸ hy))]⟩
  intro q small b mem d hd width
  by_cases zero : q x = 0
  · rw [adj, zero, zero_mul, add_zero]
    exact old _ (drop_zero small zero) _ mem d hd width
  have pos := inv_pos.mpr (abs_pos.mpr zero)
  have unit' : |(|q x|⁻¹ • q) x| = 1 := by
    rw [Finsupp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos pos,
      inv_mul_cancel₀ (abs_pos.mpr zero).ne']
  have lim := unit _ (Finsupp.support_smul.trans small) unit' _
    (ok.scale mem _ pos.le) _ (mul_nonneg pos.le hd) (width.smul _ pos.le)
  rw [value_smul, mul_left_comm β, ← mul_add] at lim
  exact le_of_mul_le_mul_left lim pos

end Rati.LogicalInduction.Universal

/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalRadius

/-!
# Testing one fixed bet at a time

A trader may change portfolios daily. Can one check only a fixed
portfolio and a fixed payoff floor at arbitrarily late dates? This
works under two other conditions. Total overnight movement must be
bounded and a uniform fraction of every opportunity above a certified
floor must remain possible. The latter condition is independent of
the price path and follows if even one safe market exists.
-/

namespace Rati.LogicalInduction.Universal

variable {Φ World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {W : WorldStream World} {eval : World → Φ → R} {P Q : Market Φ R}
  {s : Set World} {p p' p'' : Φ → R} {q : Portfolio Φ R}
  {K L d e ε B V : R} {i m n : ℕ} {g : ℕ → R}

/-- After some date, a payoff above any certified floor remains
possible at a uniform fraction of its original size. Stating this via
all upper bounds avoids assuming that a maximum is achieved. -/
def PersistsAt (W : WorldStream World) (eval : World → Φ → R) (t : ℕ) (D : R) : Prop :=
  ∀ i ≥ t, ∀ n ≥ i, ∀ (q : Portfolio Φ R) (b B : R),
    (∀ w ∈ W.atDay i, b ≤ value (eval w) q) →
    (∀ w ∈ W.atDay n, value (eval w) q ≤ B) →
    ∀ w ∈ W.atDay i, value (eval w) q - b ≤ D * (B - b)

/-- A single time and a single finite factor work across all later tests. -/
def Persists (W : WorldStream World) (eval : World → Φ → R) : Prop :=
  ∃ t : ℕ, ∃ D : R, 1 ≤ D ∧ PersistsAt W eval t D

/-- One common gross factor, but each individual test need only pass
on an unbounded set of dates particular to that test. -/
def FixedTests (W : WorldStream World) (eval : World → Φ → R) (P : Market Φ R) : Prop :=
  ∃ A : R, 1 ≤ A ∧ ∀ (q : Portfolio Φ R) (b : R) (m : ℕ), ∃ n ≥ m,
    (∀ w ∈ W.atDay n, b ≤ value (eval w) q) →
      ∀ w ∈ W.atDay n, value (eval w) q - b ≤ A * (value (P n) q - b)

theorem Depth.fixedTests (h : Depth W eval P) : FixedTests W eval P := by
  obtain ⟨a, K, one, deep⟩ := h
  exact ⟨K+1, by linarith, fun q b m =>
    ⟨max a m, le_max_right .., centered_floor_iff.mp (deep _ (le_max_left ..)) q b⟩⟩

/-- The distance estimate also controls exact identities when the
price path is not known to respect any one-day lower bound. -/
theorem VariationAt.distance_nonneg (var : VariationAt W eval P m V)
    (hn : m ≤ n) (live : (W.atDay n).Nonempty) (nn : 0 ≤ d)
    (width : Spread (W.atDay m) eval q d) :
    |value (P n) q - value (P m) q| ≤ d * V := by
  rcases nn.eq_or_lt with eq | pos
  · subst d
    rw [zero_mul]
    by_contra! bad
    let a := |value (P n) q - value (P m) q| / (|V|+1)
    have pos : 0 < a := by unfold a; positivity
    have le := var.distance hn live pos (fun _ h _ g => (width _ h _ g).trans pos.le)
    have eq : a*(|V|+1) = |value (P n) q - value (P m) q| :=
      div_mul_cancel₀ _ (by positivity)
    linarith [mul_le_mul_of_nonneg_left (le_abs_self V) pos.le]
  exact var.distance hn live pos width

variable [Archimedean R]

theorem persists_of_safe (safe : IsLogicalInductorStream W eval Set.univ P) :
    Persists W eval := by
  by_cases live : ∀ n, (W.atDay n).Nonempty
  · obtain ⟨m, K, one, c⟩ := depth_of_li safe
    have nn := zero_le_one.trans one
    obtain ⟨a, ha, simultaneous⟩ := simultaneous_depth (variation_of_li safe) c nn zero_lt_one
    refine ⟨a, K+1+1, by linarith, fun i hi n hn q b B low high w hw => ?_⟩
    have center := simultaneous n (hi.trans hn) (live n) i hi hn
    have cap := (c n (ha.trans (hi.trans hn))).respects nn (Within.refl _ _ _ (by positivity))
      (-q) (-B) (fun v hv => by rw [value_neg]; exact neg_le_neg (high v hv)) (live n)
    rw [value_neg, neg_le_neg_iff] at cap
    exact (centered_floor_iff.mp center q b low w hw).trans
      (mul_le_mul_of_nonneg_left (by linarith : value (P n) q - b ≤ B - b) (by positivity))
  obtain ⟨n, none⟩ := not_forall.mp live
  exact ⟨n, 1, le_rfl, fun _ hi _ _ _ _ _ _ _ w hw => (none ⟨w, W.anti hi hw⟩).elim⟩

/-- Recover a simultaneous bound for all portfolios and all late dates
from separate, asynchronously passing tests. -/
theorem FixedTests.depth (h : FixedTests W eval P) (keep : Persists W eval)
    (finite : FiniteVariation W eval P) : Depth W eval P := by
  obtain ⟨t, D, d, retain⟩ := keep
  obtain ⟨A, a, pass⟩ := h
  let L := D*A
  have one : 1 ≤ L := one_le_mul_of_one_le_of_one_le d a
  have pos := zero_lt_one.trans_le one
  obtain ⟨m, mt, var⟩ := finite.small t (by positivity : 0 < 1/(2*L))
  refine ⟨m, 2*L-1, by linarith, fun i hi => ?_⟩
  rw [centered_floor_iff, sub_add_cancel]
  intro q b low w hw
  obtain ⟨n, hn, check⟩ := pass q b i
  have live : (W.atDay n).Nonempty := by
    by_contra none
    have lim := retain i (mt.trans hi) n hn q b (b-1) low
      (fun v hv => (none ⟨v, hv⟩).elim) w hw
    linarith [low w hw]
  have high := check (fun v hv => low v (W.anti hn hv))
  have back (v) (hv : v ∈ W.atDay i) :
      value (eval v) q - b ≤ L * (value (P n) q - b) := by
    have next := retain i (mt.trans hi) n hn q b (A * (value (P n) q - b) + b) low
      (fun z hz => sub_le_iff_le_add.mp (high z hz)) v hv
    rwa [add_sub_cancel_right, ← mul_assoc] at next
  have nn := (sub_nonneg.mpr (low w hw)).trans (back w hw)
  have width : Spread (W.atDay i) eval q (L * (value (P n) q - b)) :=
    fun v hv z hz => (sub_le_sub_left (low z hz) _).trans (back v hv)
  have shift := (var.later hi).distance_nonneg hn live nn width
  rw [show L * (value (P n) q - b) * (1/(2*L)) = (value (P n) q - b)/2 by
    field_simp] at shift
  have room : value (P n) q - b ≤ 2 * (value (P i) q - b) := by
    linarith [(abs_le.mp shift).2]
  exact (back w hw).trans ((mul_le_mul_of_nonneg_left room pos.le).trans_eq (by ring))

/-- Only fixed tests and a scalar comparison between two dates replace
the uniform depth requirement. The local and overnight tests are unchanged. -/
theorem fixed_tests_iff :
    IsLogicalInductorStream W eval Set.univ P ↔
      (∀ n, FiniteUpside (W.atDay n) eval Set.univ) ∧ Persists W eval ∧
        FixedTests W eval P ∧ FiniteVariation W eval P := by
  constructor
  · intro safe
    obtain ⟨cap, deep, var⟩ := unrestricted_iff.mp safe
    exact ⟨cap, persists_of_safe safe, deep.fixedTests, var⟩
  exact fun ⟨cap, keep, tests, var⟩ => unrestricted_iff.mpr ⟨cap, tests.depth keep var, var⟩

/-- If the evidence supports some safe market, only the price-dependent
tests remain to be performed. -/
theorem fixed_tests_of_reference (safe : IsLogicalInductorStream W eval Set.univ P)
    (Q : Market Φ R) :
    IsLogicalInductorStream W eval Set.univ Q ↔ FixedTests W eval Q ∧ FiniteVariation W eval Q := by
  obtain ⟨cap, keep, _⟩ := fixed_tests_iff.mp safe
  rw [fixed_tests_iff, and_iff_right cap, and_iff_right keep]

end Rati.LogicalInduction.Universal

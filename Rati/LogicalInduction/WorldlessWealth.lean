/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.WorldlessExistence

/-!
# The sharp capital threshold with abstract portfolio bounds

Compare all finite trading records, with an arbitrary common starting
date, to lists of bets and residual upper bounds. Their optimal capital
constants agree as cuts, including in incomplete fields.
-/

namespace Rati.LogicalInduction.Worldless

open Universal

variable {Φ R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {C : QuoteCone Φ R} {A : ℕ → QuoteCone Φ R} {P : Market Φ R}
  {q : Portfolio Φ R} {p : Φ → R} {K b c δ : R} {m n : ℕ}
  {T : Trader Φ R} {D : R}

/-- One unit of downside through the horizon, and no trading before `m`.
The upper bound is on profit alone. -/
def CapitalAt (A : ℕ → QuoteCone Φ R) (P : Market Φ R) (m : ℕ) (K : R) : Prop :=
  ∀ T : Trader Φ R, (∀ j < m, T j = 0) → ∀ n : ℕ,
    (∀ j ≤ n, Lower A P T j (-1)) → Upper A P T n K

theorem capitalAt_iff {World : Type*} {W : WorldStream World} {eval : World → Φ → R} :
    CapitalAt (cuts W eval) P m K ↔ WealthAt W eval P m K := by
  simp only [CapitalAt, WealthAt, lower_iff, upper_iff]

omit [LinearOrder R] [IsStrictOrderedRing R] in
private theorem waiting (P : Market Φ R) (wait : ∀ j < m, T j = 0) (hn : n < m) :
    holdings T n = 0 ∧ outlay P T n = 0 := by
  have h (i) (hi : i ∈ Finset.range (n+1)) :=
    wait i (lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hn)
  exact ⟨Finset.sum_eq_zero h, Finset.sum_eq_zero fun i hi => by rw [h i hi, value_zero]⟩

theorem CapitalAt.center (ok : ∀ n, Coherent (A n))
    (cap : CapitalAt A P m K) (hn : m ≤ n) : Center (A n) (P n) K := by
  intro q low
  let T : Trader Φ R := fun i => if i = n then q else 0
  have wait (i) (hi : i < n) : T i = 0 := ite_eq_right hi.ne
  have stock : holdings T n = q := by
    rw [holdings, Finset.sum_range_succ, Finset.sum_eq_zero
      (fun i hi => wait i (Finset.mem_range.mp hi))]
    simp [T]
  have price : outlay P T n = value (P n) q := by
    rw [outlay, Finset.sum_range_succ, Finset.sum_eq_zero
      (fun i hi => by rw [wait i (Finset.mem_range.mp hi), value_zero])]
    simp [T]
  suffices upper : Upper A P T n K by rwa [Upper, stock, price] at upper
  refine cap T (fun i hi => wait _ (hi.trans_le hn)) n fun i hi => ?_
  rcases hi.eq_or_lt with rfl | lt
  · rwa [Lower, stock, price]
  obtain ⟨zero, free⟩ := waiting P wait lt
  simp [Lower, zero, free, (ok i).cash]

theorem CapitalAt.controlled [Archimedean R] (mono : Monotone A) (ok : ∀ n, Coherent (A n))
    (cap : CapitalAt A P m K) : Controlled A P :=
  controlled_of_bounded mono ok (m := m)
    (fun i hi => (cap.center ok hi).valid (ok i))
    (fun T wait risk => ⟨K, fun i => cap T wait i (fun j _ => risk j)⟩)

/-- A uniform finite-horizon bound gives safety even for traders that
started early or risk more than one unit, absent one-sided unbounded bets. -/
theorem CapitalAt.protects [Archimedean R] (mono : Monotone A)
    (ok : ∀ n, Coherent (A n)) (both : ∀ n, TwoSided (A n)) (cap : CapitalAt A P m K) :
    Safe A P Set.univ := by
  refine (safe_iff_controlled mono ok).mpr
    ⟨both, ⟨m, max 1 K, le_max_left .., ?_⟩, cap.controlled mono ok⟩
  exact fun n hn q low => (ok n).weaken (cap.center ok hn q low)
    (neg_le_neg (add_le_add (le_max_right ..) le_rfl))

/-- Preserve the date while allowing arbitrarily small slack. -/
theorem Checks.capital [Archimedean R] [Countable Φ] (mono : Monotone A)
    (ok : ∀ n, Coherent (A n)) (both : ∀ n ≥ m, TwoSided (A n))
    (test : Checks A m D) (one : 1 ≤ D) (slack : 0 < δ) :
    ∃ P : Market Φ R, CapitalAt A P m (D-1+δ) := by
  let K := D-1+δ/2
  have hk : 0 ≤ K := by unfold K; linarith
  let B := (δ/2)/(K+1)
  have hb : 0 < B := by unfold B; positivity
  let τ := B / ((1+B)*(K+1))
  have hτ : 0 < τ := by unfold τ; positivity
  obtain ⟨P, g, center, nn, lim, cost⟩ := test.approximate mono ok both
    (zero_lt_one.trans_le one) (half_pos slack) hτ
  have eq : (1+B)*(K+1) - 1 = D-1+δ := by
    have mul : B*(K+1) = δ/2 := div_mul_cancel₀ _ (by positivity : K+1 ≠ 0)
    rw [add_mul, mul, one_mul]
    unfold K
    ring
  refine ⟨P, fun T wait n risk => ?_⟩
  rcases lt_or_ge n m with early | late
  · obtain ⟨zero, free⟩ := waiting P wait early
    rw [Upper, zero, free, neg_zero, (ok n).cash]
    linarith
  rw [← eq]
  refine upper_by_budget (m := m) (e := g) ok (by positivity) late risk center
    (fun i _ => cost i) ?_
  intro i hi _
  have total : ∑ j ∈ Finset.Ico m i, g j ≤ τ := (Finset.sum_le_sum_of_subset_of_nonneg
    (fun j hj => Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2)
    (fun j _ _ => nn j)).trans (lim i)
  have le := mul_le_mul_of_nonneg_right total (by positivity : 0 ≤ (1+B)*(K+1))
  rw [show τ*((1+B)*(K+1)) = B from div_mul_cancel₀ _ (by positivity)] at le
  rw [Finset.sum_eq_zero (s := Finset.range m) (fun j hj => by
    rw [(waiting P wait (Finset.mem_range.mp hj)).1, tick_zero])]
  linarith

/-- Strict upper thresholds agree without a least bound in the field.
The necessity direction may have to move the starting date. -/
theorem capital_threshold_iff [Archimedean R] [Countable Φ]
    (mono : Monotone A) (ok : ∀ n, Coherent (A n)) (both : ∀ n, TwoSided (A n)) (B : R) :
    (∃ P m K, 0 ≤ K ∧ K < B ∧ CapitalAt A P m K) ↔
      ∃ m D, 1 ≤ D ∧ D-1 < B ∧ Checks A m D := by
  constructor
  · rintro ⟨P, m, K, nn, lt, cap⟩
    have pos := half_pos (sub_pos.mpr lt)
    obtain ⟨a, _, fit⟩ := simultaneous_center mono ok (cap.controlled mono ok)
      (m := m) (fun _ hi => cap.center ok hi) nn pos
    have win : Windows A a (K+(B-K)/2) := fun n hn => ⟨P n, fit n hn⟩
    exact ⟨a, _, by linarith, by linarith, win.checks mono ok (by linarith)⟩
  rintro ⟨m, D, one, lt, test⟩
  obtain ⟨P, cap⟩ := test.capital mono ok (fun i _ => both i) one (half_pos (sub_pos.mpr lt))
  exact ⟨P, m, _, by linarith, by linarith, cap⟩

end Rati.LogicalInduction.Worldless

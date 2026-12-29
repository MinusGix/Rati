/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.WorldlessCompleteness

/-!
# An obstruction without scalar worlds

A quote violating even one known lower bound can be turned into a unit
sure gain with a finite, possibly large, trade. For unrestricted schedules
only finitely many days can have such quotes. Consequently, a decided cut
that cannot be read in the field prevents safety even with moving prices.

When the evidence decides all comparisons on a tail, eventual consistency
of prices is also sufficient. All residual exposure then comes from a
bounded finite prefix.
-/

namespace Rati.LogicalInduction.Worldless

open Universal

variable {Φ World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

variable {C : QuoteCone Φ R} {p : Φ → R}

theorem unit_gain (ok : Coherent C) (bad : p ∉ profiles C) :
    ∃ q, (q, 1 + value p q) ∈ C := by
  change ¬ ∀ q b, (q, b) ∈ C → b ≤ value p q at bad
  push Not at bad
  obtain ⟨q, b, h, gap⟩ := bad
  let d := b - value p q
  have pos : 0 < d := sub_pos.mpr gap
  have diff : d⁻¹ * b = 1 + value p (d⁻¹ • q) := by
    rw [value_smul, ← sub_eq_iff_eq_add, ← mul_sub]
    exact inv_mul_cancel₀ pos.ne'
  exact ⟨_, diff ▸ ok.scale h d⁻¹ (inv_nonneg.mpr pos.le)⟩

variable {A : ℕ → QuoteCone Φ R} {P : Market Φ R} {T : Trader Φ R}

omit [IsStrictOrderedRing R] in
theorem cumulative (mono : Monotone A) (ok : ∀ n, Coherent (A n)) {g : ℕ → R}
    (day : ∀ i, (T i, g i) ∈ A i) (n : ℕ) :
    (holdings T n, ∑ i ∈ Finset.range (n+1), g i) ∈ A n := by
  induction n with
  | zero => simpa [holdings] using day 0
  | succ n ih =>
    rw [holdings, Finset.sum_range_succ _ (n+1), Finset.sum_range_succ _ (n+1)]
    exact (ok _).add (mono (Nat.le_succ n) ih) (day _)

private theorem unbounded [Archimedean R] {g : ℕ → R} (nn : ∀ n, 0 ≤ g n)
    (often : ∀ N, ∃ n ≥ N, g n = 1) (M : R) :
    ∃ n, M < ∑ i ∈ Finset.range (n+1), g i := by
  have big (k : ℕ) : ∃ n, (k : R) ≤ ∑ i ∈ Finset.range (n+1), g i := by
    induction k with
    | zero => exact ⟨0, by simpa using nn 0⟩
    | succ k ih =>
      obtain ⟨n, hn⟩ := ih
      obtain ⟨i, hi, hit⟩ := often (n+1)
      refine ⟨i, ?_⟩
      rw [Finset.sum_range_succ, hit, Nat.cast_succ]
      exact add_le_add (hn.trans (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono hi) (fun j _ _ => nn j))) le_rfl
  obtain ⟨k, hk⟩ := exists_nat_gt M
  obtain ⟨n, hn⟩ := big k
  exact ⟨n, hk.trans_le hn⟩

/-- With unrestricted schedules, eventually the quoted profile itself
must be an admissible scalar world. This requires no representation theorem,
order unit, or closure assumption. -/
theorem eventually_valid [Archimedean R] (mono : Monotone A) (ok : ∀ n, Coherent (A n))
    (safe : Safe A P Set.univ) :
    ∃ m, ∀ n ≥ m, P n ∈ profiles (A n) := by
  classical
  by_contra! often
  let g := fun n => if P n ∈ profiles (A n) then (0 : R) else 1
  have nn (n : ℕ) : 0 ≤ g n := by unfold g; split <;> simp
  have hits (N : ℕ) : ∃ n ≥ N, g n = 1 := by
    obtain ⟨n, hn, miss⟩ := often N
    exact ⟨n, hn, ite_eq_right miss⟩
  have gain (n) : ∃ q, (q, g n + value (P n) q) ∈ A n := by
    unfold g
    split
    · exact ⟨0, by simp [(ok n).cash]⟩
    · next bad => exact unit_gain (ok n) bad
  choose T day using gain
  have all (n) : Lower A P T n (∑ i ∈ Finset.range (n+1), g i) := by
    rw [Lower, outlay, ← Finset.sum_add_distrib]
    exact cumulative mono ok day n
  refine safe T (Set.mem_univ _) ⟨⟨0, fun n => ?_⟩, fun M => ?_⟩
  · exact (ok n).weaken (all n) (add_le_add (by
      rw [neg_zero]
      exact Finset.sum_nonneg fun i _ => nn i) le_rfl)
  obtain ⟨n, big⟩ := unbounded nn hits M
  exact ⟨n, fun cap => big.not_ge (le_of_add_le_add_right ((ok n).compare (all n) cap))⟩


/-- If every late trade has a quoted upper bound on its payoff,
only the initial finite prefix can contribute positive profit. -/
theorem safe_of_late_caps (mono : Monotone A) (ok : ∀ n, Coherent (A n))
    (unit : OrderUnit (A 0)) {m : ℕ} (late : ∀ n ≥ m, ∀ q, (-q, -value (P n) q) ∈ A n) :
    Safe A P Set.univ := by
  intro T _ bad
  have each (n : ℕ) : ∃ b, 0 ≤ b ∧ (-T n, -(b + value (P n) (T n))) ∈ A n ∧
      (m ≤ n → b = 0) := by
    by_cases hn : m ≤ n
    · exact ⟨0, le_rfl, by rw [zero_add]; exact late n hn _, fun _ => rfl⟩
    obtain ⟨t, ht⟩ := unit (-T n)
    let b := max 0 (-t - value (P n) (T n))
    refine ⟨b, le_max_left _ _, (ok n).weaken (mono (Nat.zero_le n) ht) ?_,
      fun h => (hn h).elim⟩
    exact neg_le.mpr (sub_le_iff_le_add.mp (le_max_right _ _))
  choose g hg using each
  obtain ⟨n, fail⟩ := bad.2 (∑ i ∈ Finset.range m, g i)
  apply fail
  have cap := cumulative mono ok (T := fun i => -T i)
    (g := fun i => -(g i + value (P i) (T i))) (fun i => (hg i).2.1) n
  simp only [holdings, Finset.sum_neg_distrib, Finset.sum_add_distrib] at cap
  have le : (∑ i ∈ Finset.range (n+1), g i) ≤ ∑ i ∈ Finset.range m, g i := by
    rcases le_total (n+1) m with before | after
    · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono before)
        (fun i _ _ => (hg i).1)
    exact (Finset.sum_subset (Finset.range_mono after)
      (fun i _ hi => (hg i).2.2 (le_of_not_gt fun h => hi (Finset.mem_range.mpr h)))).ge
  exact (ok n).weaken cap (neg_le_neg (add_le_add le le_rfl))

/-- On decided evidence, eventual scalar validity is the exact criterion.
Completeness is unnecessary for this equivalence. -/
theorem decided_iff [Archimedean R] (mono : Monotone A) (reg : ∀ n, Regular (A n))
    (full : ∀ n, Decides (A n)) :
    Safe A P Set.univ ↔ ∃ m, ∀ n ≥ m, P n ∈ profiles (A n) := by
  have ok := fun n => (reg n).ok
  refine ⟨eventually_valid mono ok, ?_⟩
  rintro ⟨m, h⟩
  refine safe_of_late_caps mono ok (reg 0).unit (m := m) fun n hn q => ?_
  exact (exact_of_decided (reg n).closed (full n) (h n hn) _ _).mpr (by simp)

/-- A single decided world allows a protected market exactly when it has
a scalar reading. Moving prices cannot repair a missing cut. -/
theorem singleton_iff [Archimedean R] (w : CutWorld Φ R) :
    (∃ P, Safe (fun _ => w.cone) P Set.univ) ↔ (profiles w.cone).Nonempty := by
  have h (P : Market Φ R) := decided_iff (A := fun _ => w.cone) (P := P) monotone_const
    (fun _ => w.regular) (fun _ => w.decides)
  constructor
  · rintro ⟨P, safe⟩
    obtain ⟨n, hn⟩ := (h P).mp safe
    exact ⟨P n, hn n le_rfl⟩
  rintro ⟨p, hp⟩
  exact ⟨fun _ => p, (h _).mpr ⟨0, fun _ _ => hp⟩⟩

theorem safety_iff_complete [Archimedean R] :
    (∀ w : CutWorld Unit R, ∃ P, Safe (fun _ => w.cone) P Set.univ) ↔ HasSuprema R := by
  simp only [singleton_iff, complete_iff]

end Rati.LogicalInduction.Worldless

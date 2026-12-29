/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.WorldlessMovement

/-!
# The path criterion without scalar worlds

The depth and variation criterion survives with portfolio bounds as the
only evidence. This also gives a necessary simultaneous centering test.
A later quote must work for every earlier date on a tail, with arbitrarily
little slack in the daily wealth bound.
-/

namespace Rati.LogicalInduction.Worldless

open Universal

variable {Φ R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {C : QuoteCone Φ R} {A : ℕ → QuoteCone Φ R} {P : Market Φ R}
  {q : Portfolio Φ R} {p : Φ → R} {K b c δ : R} {m n : ℕ}

/-- Control cash on a finite window. If capital never exceeds `D`, every
position in the window has certified range at most `D * (K+1)`. The
budget ensures this upper bound on capital perpetuates itself. -/
theorem upper_by_budget (ok : ∀ n, Coherent (A n))
    {T : Trader Φ R} {B D : R} {e : ℕ → R} (pos : 0 < D) (hn : m ≤ n)
    (risk : ∀ i ≤ n, Lower A P T i (-B))
    (center : ∀ i ≥ m, Center (A i) (P i) K)
    (cost : ∀ i ≥ m, Cost A P i (e i))
    (budget : ∀ i ≥ m, i ≤ n → B + (∑ j ∈ Finset.range m, tick P j (holdings T j)) +
      (∑ j ∈ Finset.Ico m i, e j) * (D * (K + 1)) ≤ D) :
    Upper A P T n (D*(K+1) - B) := by
  let H := holdings T
  let cash (i) := ∑ j ∈ Finset.range i, tick P j (H j)
  have before (i) (le : i ≤ n) (bound : B + cash i ≤ D) :
      (H i, -D + value (P i) (H i)) ∈ A i := by
    have h := risk i le
    rw [Lower, outlay_eq] at h
    refine (ok i).weaken h ?_
    change -D + value (P i) (H i) ≤ -B + (value (P i) (H i) - cash i)
    linarith
  have after (i) (hi : m ≤ i) (le : i ≤ n) (bound : B + cash i ≤ D) :
      (-H i, -(D*K + value (P i) (H i))) ∈ A i :=
    (center i hi).cap (ok i) pos (before i le bound)
  have bounded (k : ℕ) (hk : m ≤ k) (le : k ≤ n) : B + cash k ≤ D := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      have sum : ∑ i ∈ Finset.Ico m k, tick P i (H i) ≤
          (∑ i ∈ Finset.Ico m k, e i) * (D * (K + 1)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun i hi => ?_
        obtain ⟨lo, lt⟩ := Finset.mem_Ico.mp hi
        have hi' := lt.le.trans le
        have money := ih i lt lo hi'
        have h := cost i lo _ _ _ (before i hi' money) (after i lo hi' money)
        exact (le_abs_self _).trans (h.trans_eq (by ring))
      have eq : cash m + ∑ i ∈ Finset.Ico m k, tick P i (H i) = cash k :=
        Finset.sum_range_add_sum_Ico _ hk
      have h := budget k hk le
      change B + cash m + _ ≤ D at h
      linarith
  have final := bounded n hn le_rfl
  rw [Upper, outlay_eq]
  refine (ok n).weaken (after n hn le_rfl final) ?_
  change -(D*(K+1) - B + (value (P n) (H n) - cash n)) ≤ _
  linarith

private theorem eventual_upper [Archimedean R] (ok : ∀ n, Coherent (A n))
    (deep : Deep A P) (movement : Controlled A P)
    {T : Trader Φ R} {B : R} (risk : ∀ i, Lower A P T i (-B)) :
    ∃ (a : ℕ) (b : R), ∀ i ≥ a, Upper A P T i b := by
  obtain ⟨m, K, one, center⟩ := deep
  obtain ⟨s, e, _, nn, cap, cost⟩ := movement
  have pos : 0 < K := zero_lt_one.trans_le one
  obtain ⟨a, ha, small⟩ := quiet_tail nn cap (max m s)
    (by positivity : (0 : R) < 1/(2*(K+1)))
  let H := holdings T
  let cash (i) := ∑ j ∈ Finset.range i, tick P j (H j)
  let D := |B + cash a| + 1
  have hd : 0 < D := by unfold D; positivity
  refine ⟨a, 2*D*(K+1) - B, fun i hi => upper_by_budget (K := K) (D := 2*D)
    (e := e) ok (by positivity) hi (fun j _ => risk j)
    (fun j hj => center j ((le_max_left ..).trans (ha.trans hj)))
    (fun j hj => cost j ((le_max_right ..).trans (ha.trans hj))) ?_⟩
  intro j hj _
  have le := mul_le_mul_of_nonneg_right (small a le_rfl j hj)
    (by positivity : 0 ≤ 2*D*(K+1))
  rw [show (1/(2*(K+1)))*(2*D*(K+1)) = D from by field_simp] at le
  have start : B + cash a ≤ D := (le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)
  change B + cash a + _ ≤ 2*D
  linarith

/-- Only positions that have a certified floor must also have a ceiling.
No bound is needed on a claim that can lose arbitrarily much either way. -/
def TwoSided (C : QuoteCone Φ R) : Prop :=
  ∀ q b, (q, b) ∈ C → ∃ c, (-q, -c) ∈ C

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem twoSided_of_unit (unit : OrderUnit C) : TwoSided C := by
  intro q _ _
  obtain ⟨c, h⟩ := unit (-q)
  exact ⟨-c, by rwa [neg_neg]⟩

/-- A single order witnesses the failure of this condition, even on day zero. -/
theorem twoSided_of_safe (mono : Monotone A) (ok : ∀ n, Coherent (A n))
    (safe : Safe A P Set.univ) (n : ℕ) : TwoSided (A n) := by
  intro q b low
  by_contra! bad
  let T : Trader Φ R := fun j => if n = j then q else 0
  have stock (i) : holdings T i = if n ≤ i then q else 0 := by
    simp only [holdings, T, Finset.sum_ite_eq, Finset.mem_range, Nat.lt_succ_iff]
  have spent (i) : outlay P T i = if n ≤ i then value (P n) q else 0 := by
    have order (j) : value (P j) (T j) = if n = j then value (P n) q else 0 := by
      by_cases e : n = j
      · subst j; simp [T]
      simp [T, e]
    simp only [outlay, order, Finset.sum_ite_eq, Finset.mem_range, Nat.lt_succ_iff]
  apply safe T trivial
  refine ⟨⟨|value (P n) q - b|, fun i => ?_⟩, fun d => ⟨n, ?_⟩⟩
  · rw [Lower, spent, stock]
    split
    · exact (ok i).weaken (mono ‹n ≤ i› low) (by linarith [le_abs_self (value (P n) q - b)])
    rw [(ok i).cash, add_zero]
    exact neg_nonpos.mpr (abs_nonneg _)
  rw [Upper, stock, ite_eq_left le_rfl]
  exact bad _

/-- The whole criterion needs neither scalar representation nor closure
under weak limits. -/
theorem safe_iff_controlled [Archimedean R] (mono : Monotone A)
    (ok : ∀ n, Coherent (A n)) :
    Safe A P Set.univ ↔ (∀ n, TwoSided (A n)) ∧ Deep A P ∧ Controlled A P := by
  refine ⟨fun h => ⟨twoSided_of_safe mono ok h, depth_of_safe mono ok h,
    controlled_of_safe mono ok h⟩, ?_⟩
  rintro ⟨both, deep, move⟩ T _ ⟨⟨B, risk⟩, big⟩
  obtain ⟨a, b, late⟩ := eventual_upper ok deep move risk
  have early (i : Fin a) : ∃ t, Upper A P T i t := by
    obtain ⟨t, ht⟩ := both i _ _ (risk i)
    exact ⟨t - outlay P T i, by rwa [Upper, sub_add_cancel]⟩
  choose g hg using early
  obtain ⟨d, hd⟩ := Finite.bddAbove_range g
  obtain ⟨n, no⟩ := big (max d b)
  apply no
  rcases lt_or_ge n a with lt | ge
  · have le := (hd (Set.mem_range_self (⟨n, lt⟩ : Fin a))).trans (le_max_left d b)
    exact (ok n).weaken (hg ⟨n, lt⟩) (neg_le_neg (add_le_add le le_rfl))
  exact (ok n).weaken (late n ge) (neg_le_neg (add_le_add (le_max_right d b) le_rfl))

/-- One scalar quote works throughout each finite window. It may depend
on the end of the window, but the capital bound is uniform. -/
def Windows (A : ℕ → QuoteCone Φ R) (m : ℕ) (K : R) : Prop :=
  ∀ N ≥ m, ∃ p, ∀ i ≥ m, i ≤ N → Center (A i) p K

/-- A bound on movement transfers the capital guarantee backwards. -/
theorem simultaneous_center [Archimedean R] (mono : Monotone A)
    (ok : ∀ n, Coherent (A n)) (move : Controlled A P)
    (center : ∀ i ≥ m, Center (A i) (P i) K)
    (hk : 0 ≤ K) (pos : 0 < δ) :
    ∃ a ≥ m, ∀ n ≥ a, ∀ i ≥ a, i ≤ n → Center (A i) (P n) (K + δ) := by
  let d := K+1
  let D := K+δ+1
  have hd : 0 < d := by unfold d; positivity
  have hD : 0 < D := by unfold D; positivity
  let η := δ / (d*D)
  obtain ⟨s, e, B, nn, bound, cost⟩ := move
  obtain ⟨a, ha, small⟩ := quiet_tail nn bound (max m s)
    (by unfold η; positivity : 0 < η)
  have ma := (le_max_left m s).trans ha
  refine ⟨a, ma, fun n _ i hi hin q low => ?_⟩
  have h := center i (ma.trans hi)
  let x := -1 + value (P n) q
  let y := value (P i) q - x
  rcases le_or_gt (value (P i) q) (value (P n) q) with le | lt
  · exact (ok i).weaken (h q ((ok i).weaken low (by linarith))) (by linarith)
  have hp : 0 < y := by unfold y x; linarith
  have high := h.cap (ok i) hp (q := q) (by
    rw [show -y + value (P i) q = -1 + value (P n) q from by unfold y x; ring]
    exact low)
  have away := cost_distance mono (e := e) (P := P)
    (fun j hj => cost j ((le_max_right ..).trans (ha.trans (hi.trans hj)))) hin low high
  have up : y - 1 ≤ η * (d*y) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (small i hi n hin)
      (mul_pos hd hp).le)
    rw [show d*y = y*K + value (P i) q - (-1 + value (P n) q) from by
      unfold d y x; ring]
    unfold y x at *
    linarith [(abs_le.mp away).1]
  have scaled := mul_le_mul_of_nonneg_left up hD.le
  rw [show D * (η * (d*y)) = δ*y from by unfold η; field_simp] at scaled
  refine (ok i).weaken high ?_
  unfold D y x at *
  linarith

theorem windows_of_safe [Archimedean R] (mono : Monotone A)
    (ok : ∀ n, Coherent (A n)) (safe : Safe A P Set.univ) :
    ∃ m K, 1 ≤ K ∧ Windows A m K := by
  obtain ⟨m, K, one, center⟩ := depth_of_safe mono ok safe
  obtain ⟨a, _, fit⟩ := simultaneous_center mono ok (controlled_of_safe mono ok safe)
    center (zero_le_one.trans one) zero_lt_one
  exact ⟨a, K+1, by linarith, fun n hn => ⟨P n, fit n hn⟩⟩

end Rati.LogicalInduction.Worldless

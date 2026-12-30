/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.ExposureCarry

/-!
# The price criterion with two-sided carry

For a settling chain, a price protects against every admissible schedule iff
its premium tends to zero and its carry-adjusted increments have finite total
variation. This criterion is invariant under arbitrary changes to the daily
order limits so long as a uniform interval about zero remains tradable.

The proof uses bounded partial sums and finite windows. No completeness of the
ordered field is required.
-/

namespace Rati.LogicalInduction.Exposure.Carry

variable {Φ World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {W : WorldStream World} {v : World → Φ → R} {K : Rules Φ R} {A P : Market Φ R}
    {X : Trader Φ R} {a p q : ℕ → R} {s N : ℕ} {w : World}

/-- Total variation through the first `N` overnight transitions. -/
def variation (a p : ℕ → R) (N : ℕ) : R :=
  ∑ n ∈ Finset.range N, |step a p n|

/-- Both conditions matter when prices are allowed to be unbounded. -/
def Regular (a p : ℕ → R) : Prop :=
  (∃ B, ∀ n, variation a p n ≤ B) ∧
  (∀ ε : R, 0 < ε → ∃ s, ∀ n ≥ s, |p n| ≤ ε)

private def Small (a p : ℕ → R) : Prop :=
  ∀ ε : R, 0 < ε → ∃ s, ∀ N ≥ s,
    (∑ i ∈ Finset.Ico s N, |step a p i|) + |p N| ≤ ε

theorem variation_mono (a p : ℕ → R) : Monotone (variation a p) := by
  intro i j h
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) (fun _ _ _ => abs_nonneg _)

private theorem regular_of_small (h : Small a p) : Regular a p := by
  constructor
  · obtain ⟨s, hs⟩ := h 1 zero_lt_one
    refine ⟨variation a p s + 1, fun n => ?_⟩
    rcases le_total n s with hn | hn
    · exact (variation_mono a p hn).trans (le_add_of_nonneg_right zero_le_one)
    have hu := hs n hn
    rw [Finset.sum_Ico_eq_sub _ hn] at hu
    unfold variation
    linarith [abs_nonneg (p n)]
  · intro ε pos
    obtain ⟨s, hs⟩ := h ε pos
    exact ⟨s, fun n hn => (le_add_of_nonneg_left
      (Finset.sum_nonneg (fun _ _ => abs_nonneg _))).trans (hs n hn)⟩

/-- A bounded sequence comes arbitrarily close to its upper envelope,
even over an incomplete Archimedean field. -/
private theorem near_top [Archimedean R] {f : ℕ → R} {B ε : R}
    (bound : ∀ n, f n ≤ B) (pos : 0 < ε) :
    ∃ s, ∀ n, f n ≤ f s + ε := by
  by_contra! far
  have reach (i : ℕ) : ∃ n, f 0 + i * ε ≤ f n := by
    induction i with
    | zero => exact ⟨0, by simp⟩
    | succ i ih =>
      obtain ⟨n, hn⟩ := ih
      obtain ⟨m, hm⟩ := far n
      exact ⟨m, by push_cast; linarith⟩
  obtain ⟨i, hi⟩ := exists_nat_gt ((B - f 0) / ε)
  obtain ⟨n, hn⟩ := reach i
  linarith [(div_lt_iff₀ pos).mp hi, bound n]

private theorem small_of_regular [Archimedean R] (h : Regular a p) : Small a p := by
  obtain ⟨⟨B, hb⟩, small⟩ := h
  intro ε pos
  obtain ⟨i, hi⟩ := near_top hb (half_pos pos)
  obtain ⟨j, hj⟩ := small _ (half_pos pos)
  refine ⟨max i j, fun n hn => ?_⟩
  rw [Finset.sum_Ico_eq_sub _ hn]
  change variation a p n - variation a p (max i j) + |p n| ≤ ε
  linarith [hi n, hj n ((le_max_right _ _).trans hn),
    variation_mono a p (le_max_left i j)]

omit [LinearOrder R] [IsStrictOrderedRing R] in
private theorem window (X : Trader Φ R) (A P : Market Φ R) (a q : ℕ → R)
    (idle : ∀ i < s, position a q i = 0) (hn : s ≤ N) :
    difference A P (fun n => q n • X n) N =
      (∑ i ∈ Finset.Ico s N, position a q i * step a (premium X A P) i) +
      position a q N * premium X A P N := by
  rw [accounting X A P a, ← Finset.sum_range_add_sum_Ico _ hn]
  rw [Finset.sum_eq_zero (s := Finset.range s) (fun i hi => by
    rw [idle i (Finset.mem_range.mp hi), zero_mul]), zero_add]

private theorem stable_of_small (c : Chain W v A X a) (k : Trades K X)
    (h : Small a (premium X A P)) : Stable W v K A P := by
  intro ε pos
  obtain ⟨s, hs⟩ := h ε pos
  suffices Close W v K A A P s ε from ⟨s, this.symm⟩
  intro T ht quiet N _ bounded
  obtain ⟨q, rfl⟩ := k.decompose ht
  have idle (i : ℕ) (hi : i < s) : position a q i = 0 := by
    obtain ⟨u, _, hu⟩ := c.position_eq q i
    exact hu.trans (Universal.quiet quiet hi A v u)
  have one (i : ℕ) (hi : i ≤ N) (z : R) : |position a q i * z| ≤ |z| := by
    obtain ⟨u, hu, eq⟩ := c.position_eq q i
    rw [abs_mul, eq]
    exact mul_le_of_le_one_left (abs_nonneg _) (bounded i hi u hu)
  rcases lt_or_ge N s with hn | hn
  · rw [difference_eq P N, Universal.quiet quiet hn, Universal.quiet quiet hn, sub_self,
      abs_zero]
    exact pos.le
  rw [window X A P a q idle hn]
  apply (abs_add_le _ _).trans
  apply le_trans _ (hs N hn)
  exact add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i hi => one i (Finset.mem_Ico.mp hi).2.le _)) (one N le_rfl _)

private theorem rebalance_allowed (c : Chain W v A X a) {r : R}
    (allows : ∀ i (z : R), |z| ≤ r → z • X i ∈ K.orders i)
    {h : ℕ → R} (size : ∀ i, |h i| ≤ r / 2) :
    (fun n => rebalance a h n • X n) ∈ K.traders := by
  intro i
  apply allows
  cases i with
  | zero =>
    rw [rebalance]
    linarith [size 0, abs_nonneg (h 0)]
  | succ i =>
    rw [rebalance]
    apply (abs_sub _ _).trans
    rw [abs_mul]
    exact (add_le_add (size (i+1))
      ((mul_le_of_le_one_left (abs_nonneg _) (c.contracts i)).trans (size i))).trans
      (add_halves r).le

private theorem small_of_stable (c : Chain W v A X a) (k : Trades K X)
    (h : Stable W v K A P) : Small a (premium X A P) := by
  intro ε pos
  obtain ⟨r, hr, ok⟩ := k.small
  let d := min (r / 2) 1
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨s, hs⟩ := h (d * ε) (mul_pos hd pos)
  refine ⟨s, fun N hn => ?_⟩
  let p := premium X A P
  let f (i : ℕ) := if i < N then step a p i else p i
  let b (i : ℕ) := if i < s then 0 else if 0 ≤ f i then d else -d
  have size (i : ℕ) : |b i| ≤ d := by
    unfold b
    split
    · rw [abs_zero]; exact hd.le
    split <;> simp [abs_of_pos hd]
  have idle (i : ℕ) (hi : i < s) : b i = 0 := ite_eq_left hi
  have score (i : ℕ) (hi : s ≤ i) : b i * f i = d * |f i| := by
    unfold b
    rw [ite_eq_right hi.not_gt]
    split
    · rw [abs_of_nonneg (by assumption)]
    · rw [abs_of_neg (by exact lt_of_not_ge (by assumption)), neg_mul, mul_neg]
  let T : Trader Φ R := fun i => rebalance a b i • X i
  have ht : T ∈ K.traders :=
    rebalance_allowed c ok (fun i => (size i).trans (min_le_left _ _))
  have quiet (i : ℕ) (hi : i < s) : T i = 0 := by
    cases i with
    | zero => simp [T, rebalance, idle 0 hi]
    | succ i => simp [T, rebalance, idle _ hi, idle i (by omega)]
  have one (i : ℕ) (_ : i ≤ N) (u : World) (hu : u ∈ W.atDay i) :
      |worldProfit A v T u i| ≤ 1 := by
    unfold T
    rw [c.profit _ hu, position_rebalance, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (c.within _ _ hu)).trans
      ((size i).trans (min_le_right _ _))
  obtain ⟨u, hu, _⟩ := c.high N
  have test := (le_abs_self _).trans (hs.symm T ht quiet N ⟨u, hu⟩ one)
  unfold T at test
  rw [window X A P a _ (by rw [position_rebalance]; exact idle) hn,
    position_rebalance] at test
  apply le_of_mul_le_mul_left _ hd
  apply le_trans _ test
  rw [mul_add, Finset.mul_sum]
  apply add_le_add
  · apply Finset.sum_le_sum
    intro i hi
    obtain ⟨lo, lt⟩ := Finset.mem_Ico.mp hi
    simpa only [f, ite_eq_left lt] using (score i lo).symm.le
  · simpa only [f, ite_eq_right (lt_irrefl N)] using (score N hn).symm.le

/-- A finite total of carry-adjusted increments together with a vanishing
terminal price deviation exactly captures stability on the admissible trades. -/
theorem Chain.stable_iff [Archimedean R] (c : Chain W v A X a) (k : Trades K X) :
    Stable W v K A P ↔ Regular a (premium X A P) :=
  ⟨fun h => regular_of_small (small_of_stable c k h),
    fun h => stable_of_small c k (small_of_regular h)⟩

/-- Exact price criterion. `Trades` allows one fixed cap, varying caps bounded
away from zero, or unlimited trade in the same direction. -/
theorem Chain.price_iff [Archimedean R] (c : Chain W v A X a) (k : Trades K X)
    (st : Settles W v K A) :
    IsLogicalInductorStream W v K.traders P ↔ Regular a (premium X A P) := by
  rw [Exposure.protects_iff st, and_iff_right (c.protects k), c.stable_iff k]

private theorem Chain.backward (c : Chain W v A X a) (p : ℕ → R)
    (hw : w ∈ W.atDay N) (top : portfolioProfit A v (X N) w N = 1) (i : ℕ) (hi : i ≤ N) :
    |p i| + variation a p i ≤
      |portfolioProfit A v (X i) w i| * |p N| + variation a p N := by
  induction hi using Nat.decreasingInduction with
  | self => simp [top]
  | of_succ i hi ih =>
    have price : |p i| ≤ |step a p i| + |a i| * |p (i+1)| := by
      rw [← abs_mul]
      simpa only [step, sub_add_cancel] using
        abs_add_le (step a p i) (a i * p (i+1))
    have left := mul_le_mul_of_nonneg_left ih (abs_nonneg (a i))
    have right := mul_le_of_le_one_left
      (sub_nonneg.mpr (variation_mono a p hi)) (c.contracts i)
    rw [c.carry i w (W.anti hi hw), abs_mul]
    have next : variation a p (i+1) = variation a p i + |step a p i| :=
      Finset.sum_range_succ _ _
    linarith only [price, left, right, next]

/-- A bounded price cannot sustain a terminal premium for free. Applying the
carry equation backwards from a later extreme charges the whole premium
to future variation, with an arbitrarily small remainder. -/
theorem Chain.terminal (c : Chain W v A X a) (k : Trades K X) (st : Settles W v K A)
    {B D : R} (bounded : ∀ n, |p n| ≤ D) (bound : ∀ n, variation a p n ≤ B) (i : ℕ) :
    |p i| + variation a p i ≤ B := by
  by_contra! gt
  let δ := (|p i| + variation a p i - B) / 2
  have hδ : 0 < δ := half_pos (sub_pos.mpr gt)
  have hD : 0 ≤ D := (abs_nonneg _).trans (bounded 0)
  obtain ⟨d, hd, ok⟩ := k.small
  obtain ⟨m, hm⟩ := st i _ (ok i d (abs_of_pos hd).le)
    (d * (δ / (D + 1))) (by positivity)
  obtain ⟨w, hw, top⟩ := c.high (max i m)
  have tiny := hm w (W.anti (le_max_right _ _) hw)
  rw [portfolioProfit_smul, abs_mul, abs_of_pos hd] at tiny
  have last := (le_div_iff₀ (by positivity : 0 < D + 1)).mp
    (le_of_mul_le_mul_left tiny hd)
  have back := c.backward p hw top i (le_max_left _ _)
  have endCost := mul_le_mul_of_nonneg_left ((bounded (max i m)).trans
    (le_add_of_nonneg_right zero_le_one)) (abs_nonneg (portfolioProfit A v (X i) w i))
  unfold δ at last
  linarith only [gt, last, back, endCost, bound (max i m)]

/-- With uniformly bounded premiums the variation bound alone is necessary and
sufficient. The uniform price bound need only hold on the traded portfolios. -/
theorem Chain.bounded_iff [Archimedean R] (c : Chain W v A X a) (k : Trades K X)
    (st : Settles W v K A) {D : R} (bounded : ∀ n, |premium X A P n| ≤ D) :
    IsLogicalInductorStream W v K.traders P ↔
      ∃ B, ∀ n, variation a (premium X A P) n ≤ B := by
  rw [c.price_iff k st]
  refine ⟨And.left, fun h => ⟨h, ?_⟩⟩
  obtain ⟨B, hb⟩ := h
  intro ε pos
  obtain ⟨s, hs⟩ := near_top hb pos
  refine ⟨s, fun i hi => ?_⟩
  have upper (n : ℕ) := (hs n).trans
    (add_le_add_left (variation_mono a (premium X A P) hi) ε)
  exact le_of_add_le_add_right (by
    simpa only [add_comm (variation a (premium X A P) i) ε] using
      c.terminal k st bounded upper i)

end Rati.LogicalInduction.Exposure.Carry

/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.WorldlessPacking
import Rati.LogicalInduction.UniversalSums

/-!
# Price movement measured by available lower and upper cuts

Even when ordinary scalar profiles cannot represent all the evidence,
we can still measure the cost of an overnight position in units of the
width certified for its payoff. Choose one nearly best position each day.
If these costs are unbounded in total, rebalancing gives an exploit.
-/

namespace Rati.LogicalInduction.Worldless

open Universal

variable {Φ R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {C : QuoteCone Φ R} {A : ℕ → QuoteCone Φ R} {P : Market Φ R}
  {q : Portfolio Φ R} {p : Φ → R} {K b c δ : R} {m n : ℕ}

/-- A center satisfies every demand in the evidence. -/
theorem Center.valid (h : Center C p K) (ok : Coherent C) : p ∈ profiles C := by
  by_contra bad
  obtain ⟨r, gain⟩ := unit_gain ok bad
  let a := |K|+1
  have pos : 0 < a := by unfold a; positivity
  have paid := ok.scale gain a pos.le
  have risk : (a • r, -1 + value p (a • r)) ∈ C := by
    refine ok.weaken paid ?_
    rw [value_smul]
    linarith
  have bound := ok.compare paid (h _ risk)
  rw [value_smul] at bound
  unfold a at bound
  linarith [le_abs_self K]

omit [LinearOrder R] [IsStrictOrderedRing R] in
/-- Rebalancing implements any desired path of holdings. -/
@[simp] theorem holdings_rebalance (H : Trader Φ R) : holdings (rebalance H) = H := by
  funext i
  induction i with
  | zero => simp [holdings, rebalance]
  | succ i ih =>
    rw [holdings, Finset.sum_range_succ]
    exact (congrArg (· + rebalance H (i+1)) ih).trans (by simp [rebalance])

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem outlay_eq (P : Market Φ R) (T : Trader Φ R) (n : ℕ) :
    outlay P T n = value (P n) (holdings T n) -
      ∑ i ∈ Finset.range n, tick P i (holdings T i) := by
  let v : Unit → Φ → R := fun _ => P n
  have eq := accounting P v (holdings T) () n
  rw [rebalance_holdings, profit, profit_value] at eq
  unfold v at eq
  rw [sub_self, add_zero] at eq
  rw [← eq, sub_sub_cancel]

/-- A local upper bound on all overnight movements. -/
def Cost (A : ℕ → QuoteCone Φ R) (P : Market Φ R) (i : ℕ) (g : R) : Prop :=
  ∀ q b c, (q, b) ∈ A i → (-q, -c) ∈ A i → |tick P i q| ≤ g * (c-b)

/-- The cost bounds are summable after discarding finitely many nights. -/
def Controlled (A : ℕ → QuoteCone Φ R) (P : Market Φ R) : Prop :=
  ∃ (m : ℕ) (e : ℕ → R) (B : R), (∀ i, 0 ≤ e i) ∧
    (∀ n, ∑ i ∈ Finset.range n, e i ≤ B) ∧ ∀ i ≥ m, Cost A P i (e i)

private theorem in_interval (hp : p ∈ profiles C) (lo : (q, b) ∈ C) (hi : (-q, -c) ∈ C) :
    b ≤ value p q ∧ value p q ≤ c := by
  have cap := hp _ _ hi
  rw [value_neg, neg_le_neg_iff] at cap
  exact ⟨hp _ _ lo, cap⟩

private theorem unit_cost {e : R} (ok : Coherent (A n)) (now : P n ∈ profiles (A n))
    (later : P (n + 1) ∈ profiles (A n))
    (bound : ∀ r t, (r, t) ∈ A n → (-r, -(t + 1)) ∈ A n → tick P n r ≤ e) :
    Cost A P n e := by
  intro r a d low high
  have cur := in_interval now low high
  have future := in_interval later low high
  rcases (cur.1.trans cur.2).eq_or_lt with eq | lt
  · unfold tick
    rw [show value (P (n + 1)) r = value (P n) r from by
      linarith [cur.1, cur.2, future.1, future.2], eq, sub_self, sub_self, abs_zero, mul_zero]
  have pos := sub_pos.mpr lt
  let x := (d-a)⁻¹
  have xp : 0 < x := inv_pos.mpr pos
  have norm := ok.scale low x xp.le
  have inv := ok.scale high x xp.le
  rw [smul_neg, mul_neg] at inv
  have eq : x*d = x*a + 1 := by
    rw [← sub_eq_iff_eq_add', ← mul_sub]
    exact inv_mul_cancel₀ pos.ne'
  have up := bound _ _ norm (by rw [← eq]; exact inv)
  have down := bound _ _ inv (by rw [neg_neg, eq]; ring_nf; exact norm)
  rw [tick_neg] at down
  have le := abs_le.mpr (show -e ≤ tick P n (x • r) ∧ _ from ⟨by linarith, up⟩)
  rw [tick_smul, abs_mul, abs_of_pos xp] at le
  exact (div_le_iff₀ pos).mp (by rwa [div_eq_inv_mul])

/-- One choice of nearly maximal positions suffices to price every other direction. -/
private theorem near_best [Archimedean R] (ok : Coherent (A n)) (now : P n ∈ profiles (A n))
    (later : P (n + 1) ∈ profiles (A n)) (pos : 0 < δ) :
    ∃ q, (q, -1 + value (P n) q) ∈ A n ∧ 0 ≤ tick P n q ∧ Cost A P n (tick P n q + δ) := by
  let S := {z : R | 0 ≤ z ∧ ∃ r t, (r,t) ∈ A n ∧ (-r, -(t + 1)) ∈ A n ∧ tick P n r = z}
  have live : S.Nonempty := ⟨0, le_rfl, 0, 0, (ok.cash _).mpr le_rfl, by
    simp [ok.cash], tick_zero ..⟩
  have cap : BddAbove S := by
    refine ⟨1, ?_⟩
    rintro _ ⟨_, r, t, lo, hi, rfl⟩
    unfold tick
    linarith [(in_interval now lo hi).1, (in_interval later lo hi).2]
  obtain ⟨_, ⟨nn, r, t, lo, hi, rfl⟩, best⟩ := near_max live cap pos
  refine ⟨r, ok.weaken lo (by linarith [(in_interval now lo hi).2]), nn,
    unit_cost ok now later ?_⟩
  intro u a hu hv
  rcases le_total 0 (tick P n u) with yes | no
  · exact best _ ⟨yes, u, a, hu, hv, rfl⟩
  exact no.trans (add_nonneg nn pos.le)

/-- It suffices to exclude unbounded profit for traders who wait for a
fixed date and risk only one unit, provided later prices are valid. -/
theorem controlled_of_bounded [Archimedean R] (mono : Monotone A) (ok : ∀ n, Coherent (A n))
    (valid : ∀ i ≥ m, P i ∈ profiles (A i))
    (bounded : ∀ T : Trader Φ R, (∀ i < m, T i = 0) → (∀ i, Lower A P T i (-1)) →
      ∃ B, ∀ i, Upper A P T i B) : Controlled A P := by
  let e (i : ℕ) := (1/2 : R)^(i+1)
  have pick (i : ℕ) : ∃ q, (q, -1 + value (P i) q) ∈ A i ∧ 0 ≤ tick P i q ∧
      (m ≤ i → Cost A P i (tick P i q + e i)) ∧ (i < m → q = 0) := by
    rcases lt_or_ge i m with early | hi
    · exact ⟨0, by simp [(ok i).cash], by simp, fun h => (early.not_ge h).elim, fun _ => rfl⟩
    have later : P (i+1) ∈ profiles (A i) :=
      fun q b h => valid (i+1) (by omega) q b (mono (Nat.le_succ i) h)
    obtain ⟨q, hq, nn, bound⟩ :=
      near_best (ok i) (valid i hi) later (by unfold e; positivity : 0 < e i)
    exact ⟨q, hq, nn, fun _ => bound, fun h => (h.not_ge hi).elim⟩
  choose H risk nn cost early using pick
  have low (i) : Lower A P (rebalance H) i (-1) := by
    rw [Lower, outlay_eq, holdings_rebalance]
    refine (ok i).weaken (risk i) (add_le_add_right ?_ _)
    exact sub_le_self _ (Finset.sum_nonneg (fun j _ => nn j))
  have wait (i) (hi : i < m) : rebalance H i = 0 := by
    cases i with
    | zero => exact early 0 hi
    | succ i => rw [rebalance, early (i+1) hi, early i (Nat.lt_of_succ_lt hi), sub_zero]
  obtain ⟨B, cap⟩ := bounded _ wait low
  have total (n) : ∑ i ∈ Finset.range n, tick P i (H i) ≤ B+1 := by
    have hi := cap n
    rw [Upper, outlay_eq, holdings_rebalance] at hi
    linarith [(ok n).compare (risk n) hi]
  refine ⟨m, fun i => tick P i (H i) + e i, B+1+1,
    fun i => add_nonneg (nn i) (by unfold e; positivity), fun n => ?_, cost⟩
  rw [Finset.sum_add_distrib]
  apply add_le_add (total n)
  cases n with
  | zero => simp
  | succ n => unfold e; rw [Rati.Math.sum_half_pow_succ]; exact sub_le_self _ (by positivity)

theorem controlled_of_safe [Archimedean R] (mono : Monotone A) (ok : ∀ n, Coherent (A n))
    (safe : Safe A P Set.univ) : Controlled A P := by
  obtain ⟨m, valid⟩ := eventually_valid mono ok safe
  refine controlled_of_bounded mono ok valid fun T _ risk => ?_
  by_contra! bad
  exact safe T trivial ⟨⟨1, risk⟩, bad⟩

variable {e : ℕ → R} {B : R}

/-- Consequence for the price move across an arbitrary interval. -/
theorem cost_distance (mono : Monotone A)
    (cost : ∀ i ≥ m, Cost A P i (e i)) (hn : m ≤ n)
    (low : (q, b) ∈ A m) (high : (-q, -c) ∈ A m) :
    |value (P n) q - value (P m) q| ≤ (∑ i ∈ Finset.Ico m n, e i) * (c-b) := by
  rw [← Finset.sum_Ico_sub (fun i => value (P i) q) hn, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum ?_)
  intro i hi
  have h := (Finset.mem_Ico.mp hi).1
  exact cost i h _ _ _ (mono h low) (mono h high)

end Rati.LogicalInduction.Worldless

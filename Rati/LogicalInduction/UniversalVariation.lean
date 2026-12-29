/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalDepth

/-!
# Variation in units of remaining disagreement

An overnight position is a finite gamble. A unit position has payoff range
at most one over today's plausible worlds, regardless of share count. Every
choice of positions can be implemented by trading successive differences.

If all schedules are protected, the cumulative absolute change in the value
of *any* sequence of unit positions is uniformly bounded on some tail.
The positions can change every night. The proof uses the sign of tomorrow's
price movement, permissible because protection quantifies over all schedules
after the market has been fixed. There is no algorithmic assumption.
-/

namespace Rati.LogicalInduction.Universal

variable {Φ World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {W : WorldStream World} {eval : World → Φ → R} {P : Market Φ R}

section Accounting
omit [LinearOrder R] [IsStrictOrderedRing R]

/-- Price change over the night following date `n`. -/
def tick (P : Market Φ R) (n : ℕ) (q : Portfolio Φ R) : R :=
  value (P (n+1)) q - value (P n) q

@[simp] theorem tick_zero (P : Market Φ R) (i : ℕ) : tick P i 0 = 0 := by simp [tick]

@[simp] theorem tick_neg (P : Market Φ R) (i : ℕ) (q : Portfolio Φ R) :
    tick P i (-q) = -tick P i q := by simp only [tick, value_neg]; ring

theorem tick_smul (P : Market Φ R) (i : ℕ) (c : R) (q : Portfolio Φ R) :
    tick P i (c • q) = c * tick P i q := by simp only [tick, value_smul, mul_sub]

/-- Realize a given path of holdings, trading only the overnight change. -/
noncomputable def rebalance (H : Trader Φ R) : Trader Φ R
  | 0 => H 0
  | n+1 => H (n+1) - H n

/-- Marking the holdings at today's price isolates the sum of overnight gains. -/
theorem accounting (P : Market Φ R) (eval : World → Φ → R) (H : Trader Φ R)
    (w : World) (n : ℕ) :
    worldProfit P eval (rebalance H) w n =
      (∑ i ∈ Finset.range n, tick P i (H i)) + portfolioProfit P eval (H n) w n := by
  induction n with
  | zero => simp [worldProfit_zero, dayProfit, rebalance]
  | succ n ih =>
    rw [worldProfit_succ, ih, dayProfit, rebalance, sub_eq_add_neg,
      portfolioProfit_add, portfolioProfit_neg, Finset.sum_range_succ]
    simp only [profit_value, tick]
    ring

/-- Cumulative holdings after trading on date `n`. -/
noncomputable def holdings (T : Trader Φ R) : Trader Φ R := fun n => ∑ i ∈ Finset.range (n+1), T i

@[simp] theorem rebalance_holdings (T : Trader Φ R) : rebalance (holdings T) = T := by
  funext n
  cases n with
  | zero => simp [holdings, rebalance]
  | succ n =>
    rw [rebalance, holdings, Finset.sum_range_succ]
    exact add_sub_cancel_left ..

theorem rebalance_quiet {H : Trader Φ R} {s : ℕ} (late : ∀ i < s, H i = 0) :
    ∀ i < s, rebalance H i = 0 := by
  rintro (_ | i) hi
  · exact late _ hi
  · simp [rebalance, late _ hi, late i (by omega)]

theorem holdings_quiet {T : Trader Φ R} {s : ℕ} (late : ∀ i < s, T i = 0) :
    ∀ i < s, holdings T i = 0 := by
  intro i hi
  refine Finset.sum_eq_zero fun j hj => late j ?_
  have := Finset.mem_range.mp hj
  omega

end Accounting

/-- The payoff range of `q` on `s` is at most `d`. In particular a constant
gamble qualifies even when its cost is very large. -/
def Spread (s : Set World) (eval : World → Φ → R) (q : Portfolio Φ R) (d : R) : Prop :=
  ∀ w ∈ s, ∀ v ∈ s, value (eval w) q - value (eval v) q ≤ d

variable {s : Set World} {p : Φ → R} {q : Portfolio Φ R} {K d : R}

theorem Spread.neg (h : Spread s eval q d) : Spread s eval (-q) d := by
  intro w hw v hv
  rw [value_neg, value_neg]
  linarith [h v hv w hw]

omit [IsStrictOrderedRing R] in
theorem Spread.mono {t : Set World} (h : Spread s eval q d) (sub : t ⊆ s) :
    Spread t eval q d := fun w hw v hv => h w (sub hw) v (sub hv)

theorem Spread.normalize (h : Spread s eval q d) (pos : 0 < d) :
    Spread s eval (d⁻¹ • q) 1 := by
  intro w hw v hv
  rw [value_smul, value_smul, ← mul_sub, inv_mul_eq_div, div_le_iff₀ pos, one_mul]
  exact h _ hw _ hv

theorem Centered.no_gain (h : Centered s eval p K)
    (nonneg : ∀ w ∈ s, 0 ≤ value (eval w) q - value p q) (w : World) (hw : w ∈ s) :
    value (eval w) q - value p q ≤ 0 := by
  by_contra! pos
  let c := (|K|+1) / (value (eval w) q - value p q)
  have hc : 0 < c := by unfold c; positivity
  have bound := h (c • q) (fun u hu => by
    rw [portfolioProfit_smul, profit_value]
    exact (neg_nonpos.mpr zero_le_one).trans (mul_nonneg hc.le (nonneg u hu))) w hw
  rw [portfolioProfit_smul, profit_value] at bound
  change c * (value (eval w) q - value p q) ≤ K at bound
  unfold c at bound
  rw [div_mul_cancel₀ _ pos.ne'] at bound
  linarith [le_abs_self K]

theorem Centered.le_spread (h : Centered s eval p K) (width : Spread s eval q d)
    (hd : 0 ≤ d) (w : World) (hw : w ∈ s) :
    value (eval w) q - value p q ≤ d := by
  by_contra! high
  have pos (v : World) (hv : v ∈ s) : 0 ≤ value (eval v) q - value p q := by
    linarith [width w hw v hv]
  linarith [h.no_gain pos w hw]

theorem Centered.abs_le_spread (h : Centered s eval p K) (width : Spread s eval q d)
    (hd : 0 ≤ d) (w : World) (hw : w ∈ s) :
    |value (eval w) q - value p q| ≤ d := by
  refine abs_le.mpr ⟨?_, h.le_spread width hd w hw⟩
  have a := h.le_spread width.neg hd w hw
  rw [value_neg, value_neg] at a
  linarith

/-- All finite runs of nights starting at `m`. Date `n` is the first morning
after the run and its surviving worlds may be different for different runs.
The positions are unrestricted except for their daily payoff *range*. -/
def VariationAt (W : WorldStream World) (eval : World → Φ → R) (P : Market Φ R)
    (m : ℕ) (V : R) : Prop :=
  ∀ n ≥ m, (W.atDay n).Nonempty → ∀ H : Trader Φ R,
    (∀ i ∈ Finset.Ico m n, Spread (W.atDay i) eval (H i) 1) →
    ∑ i ∈ Finset.Ico m n, |tick P i (H i)| ≤ V

/-- Uniformly bounded asymmetry of the centered payoff sets on a tail. -/
def Depth (W : WorldStream World) (eval : World → Φ → R) (P : Market Φ R) : Prop :=
  ∃ s : ℕ, ∃ K : R, 1 ≤ K ∧ ∀ i ≥ s, Centered (W.atDay i) eval (P i) K

/-- A single variation budget for every sequence of directions on some tail. -/
def FiniteVariation (W : WorldStream World) (eval : World → Φ → R) (P : Market Φ R) : Prop :=
  ∃ m : ℕ, ∃ V : R, VariationAt W eval P m V

variable {i m n : ℕ} {V : R}

private noncomputable def face (P : Market Φ R) (i : ℕ) (q : Portfolio Φ R) : Portfolio Φ R :=
  if 0 ≤ tick P i q then q else -q

private theorem tick_face (P : Market Φ R) (i : ℕ) (q : Portfolio Φ R) :
    tick P i (face P i q) = |tick P i q| := by
  unfold face
  split
  · exact (abs_of_nonneg ‹_›).symm
  · rw [tick_neg, abs_of_neg (lt_of_not_ge ‹_›)]

/-- Carry each desired position in its profitable direction for exactly one
night and finish flat. Each overnight gain is nonnegative by construction.
Marking during the run costs at most one in any currently plausible world. -/
theorem variation_capture (P : Market Φ R) (H : Trader Φ R) (hn : m ≤ n)
    (test : ∀ i ∈ Finset.Ico m n, Spread (W.atDay i) eval (H i) 1)
    (marks : ∀ i ≥ m, ∀ q, Spread (W.atDay i) eval q 1 →
      ∀ w ∈ W.atDay i, -1 ≤ value (eval w) q - value (P i) q) :
    ∃ T : Trader Φ R, (∀ i < m, T i = 0) ∧
      (∀ i ≤ n, ∀ w ∈ W.atDay i, -1 ≤ worldProfit P eval T w i) ∧
      ∀ w, worldProfit P eval T w n = ∑ i ∈ Finset.Ico m n, |tick P i (H i)| := by
  let Q : Trader Φ R := fun i => if i ∈ Finset.Ico m n then face P i (H i) else 0
  have late : ∀ i < m, Q i = 0 := fun i hi => ite_eq_right
    (fun h => hi.not_ge (Finset.mem_Ico.mp h).1)
  have eq (i : ℕ) : tick P i (Q i) =
      if i ∈ Finset.Ico m n then |tick P i (H i)| else 0 := by
    unfold Q
    split <;> simp [tick_face]
  have safe (j : ℕ) (_ : j ≤ n) (v : World) (hv : v ∈ W.atDay j) :
      -1 ≤ worldProfit P eval (rebalance Q) v j := by
    rw [accounting]
    refine le_add_of_nonneg_of_le (Finset.sum_nonneg fun i _ => ?_) ?_
    · rw [eq]
      split <;> simp
    by_cases hj : j ∈ Finset.Ico m n
    · have narrow : Spread (W.atDay j) eval (Q j) 1 := by
        simp only [Q, ite_eq_left hj, face]
        split <;> [exact test j hj; exact (test j hj).neg]
      rw [profit_value]
      exact marks j (Finset.mem_Ico.mp hj).1 _ narrow v hv
    rw [show Q j = 0 from ite_eq_right hj, portfolioProfit_zero]
    simp
  refine ⟨rebalance Q, rebalance_quiet late, safe, fun w => ?_⟩
  rw [accounting, show Q n = 0 by simp [Q], portfolioProfit_zero, add_zero,
    ← Finset.sum_range_add_sum_Ico _ hn, Finset.sum_eq_zero (s := Finset.range m)
      (fun j hj => by rw [eq, ite_eq_right (fun h =>
        (Finset.mem_range.mp hj).not_ge (Finset.mem_Ico.mp h).1)]), zero_add]
  refine Finset.sum_congr rfl ?_
  intro j hj
  rw [eq, ite_eq_left hj]

theorem variation_of_li [Archimedean R] (li : IsLogicalInductorStream W eval Set.univ P) :
    FiniteVariation W eval P := by
  obtain ⟨a, K, _, deep⟩ := depth_of_li li
  obtain ⟨b, B, _, hb⟩ := tail_bound (allowed := fun _ => Set.univ)
    (fun _ => trivial) (fun _ _ _ _ _ _ => trivial) (W := W) (eval := eval) (P := P)
    (fun T _ => li T trivial)
  let m := max a b
  refine ⟨m, B, ?_⟩
  rintro n hn ⟨w, hw⟩ H test
  obtain ⟨T, late, risk, paid⟩ := variation_capture P H hn test (fun j hj _ narrow v hv =>
    (abs_le.mp ((deep j ((le_max_left ..).trans hj)).abs_le_spread narrow zero_le_one v hv)).1)
  rw [← paid w]
  exact hb T (fun _ => trivial) (fun j hj => late j (hj.trans_le (le_max_right ..))) n risk w hw

/-- A bound on all such paths has uniformly small tails. No supremum or
convergence of an infinite sum in the price field is used. -/
theorem FiniteVariation.small [Archimedean R] (finite : FiniteVariation W eval P)
    (a : ℕ) {ε : R} (he : 0 < ε) : ∃ s ≥ a, VariationAt W eval P s ε := by
  obtain ⟨m, V, cap⟩ := finite
  by_contra! bad
  unfold VariationAt at bad
  push Not at bad
  let s := max m a
  have nonempty : (W.atDay s).Nonempty := by
    obtain ⟨n, hn, ⟨w, hw⟩, _⟩ := bad s (le_max_right ..)
    exact ⟨w, W.anti hn hw⟩
  have many (k : ℕ) : ∃ n ≥ s, (W.atDay n).Nonempty ∧ ∃ H : Trader Φ R,
      (∀ i ∈ Finset.Ico m n, Spread (W.atDay i) eval (H i) 1) ∧
      (k : R) * ε ≤ ∑ i ∈ Finset.Ico m n, |tick P i (H i)| := by
    induction k with
    | zero =>
      refine ⟨s, le_rfl, nonempty, fun _ => 0, ?_, ?_⟩
      · intro i _ w _ u _
        simp
      · simp
    | succ k ih =>
      obtain ⟨j, hj, _, H, hH, lower⟩ := ih
      obtain ⟨n, hn, live, Q, hQ, more⟩ := bad j ((le_max_right ..).trans hj)
      let F : Trader Φ R := fun i => if i < j then H i else Q i
      have before (i : ℕ) (hi : i ∈ Finset.Ico m j) : F i = H i :=
        ite_eq_left (Finset.mem_Ico.mp hi).2
      have after (i : ℕ) (hi : i ∈ Finset.Ico j n) : F i = Q i :=
        ite_eq_right (Finset.mem_Ico.mp hi).1.not_gt
      refine ⟨n, hj.trans hn, live, F, ?_, ?_⟩
      · intro i hi
        obtain ⟨mi, ni⟩ := Finset.mem_Ico.mp hi
        unfold F
        split
        · exact hH i (Finset.mem_Ico.mpr ⟨mi, ‹_›⟩)
        · exact hQ i (Finset.mem_Ico.mpr ⟨le_of_not_gt ‹_›, ni⟩)
      rw [← Finset.sum_Ico_consecutive _ ((le_max_left ..).trans hj) hn,
        Nat.cast_succ, add_mul, one_mul]
      refine add_le_add (lower.trans (le_of_eq ?_)) (more.le.trans (le_of_eq ?_))
      · exact Finset.sum_congr rfl fun i hi => by rw [before i hi]
      · exact Finset.sum_congr rfl fun i hi => by rw [after i hi]
  obtain ⟨k, hk⟩ := Archimedean.arch (V + 1) he
  obtain ⟨n, hn, live, H, hH, lt⟩ := many k
  rw [nsmul_eq_mul] at hk
  linarith [cap n ((le_max_left ..).trans hn) live H hH]

theorem VariationAt.later (variation : VariationAt W eval P m V) (start : m ≤ i) :
    VariationAt W eval P i V := by
  intro n hn hw H width
  let Q : Trader Φ R := fun j => if i ≤ j then H j else 0
  have same (j : ℕ) (hj : j ∈ Finset.Ico i n) : Q j = H j :=
    ite_eq_left (Finset.mem_Ico.mp hj).1
  have cap := variation n (start.trans hn) hw Q (by
    intro j hj
    unfold Q
    split
    · exact width j (Finset.mem_Ico.mpr ⟨‹_›, (Finset.mem_Ico.mp hj).2⟩)
    · intro v _ w _
      simp)
  refine le_trans ?_ cap
  rw [← Finset.sum_Ico_consecutive _ start hn]
  refine le_add_of_nonneg_of_le (Finset.sum_nonneg fun _ _ => abs_nonneg _) (le_of_eq ?_)
  exact Finset.sum_congr rfl fun j hj => by rw [same j hj]

theorem VariationAt.scaled (variation : VariationAt W eval P m V)
    (hn : m ≤ n) (live : (W.atDay n).Nonempty) (H : Trader Φ R)
    (pos : 0 < d) (width : ∀ j ∈ Finset.Ico m n, Spread (W.atDay j) eval (H j) d) :
    ∑ j ∈ Finset.Ico m n, |tick P j (H j)| ≤ d * V := by
  have h := variation n hn live (fun j => d⁻¹ • H j)
    (fun j hj => (width j hj).normalize pos)
  simp only [tick_smul, abs_mul, abs_of_pos (inv_pos.mpr pos), ← Finset.mul_sum] at h
  rw [inv_mul_eq_div, div_le_iff₀ pos] at h
  rwa [mul_comm]

/-- A fixed portfolio's subsequent price movement is measured against its
range at the *start* of the interval, even as evidence removes worlds. -/
theorem VariationAt.distance (variation : VariationAt W eval P m V)
    (hn : m ≤ n) (live : (W.atDay n).Nonempty)
    (pos : 0 < d) (width : Spread (W.atDay m) eval q d) :
    |value (P n) q - value (P m) q| ≤ d * V := by
  have cap := variation.scaled hn live (fun _ => q) pos
    (fun j hj => width.mono (W.anti (Finset.mem_Ico.mp hj).1))
  have a := (Finset.abs_sum_le_sum_abs ..).trans cap
  simp only [tick] at a
  rw [Finset.sum_Ico_sub (fun i => value (P i) q) hn] at a
  exact a

end Rati.LogicalInduction.Universal

/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalBounds

/-!
# A uniform bound hiding inside the logical induction criterion

On any daily order sets closed under reducing a position, protection against
every schedule implies a single bound on wealth at unit risk after dropping a
finite prefix. The proof trades disjoint finite blocks, risking half the
remaining budget on each. It does not use a world surviving all dates.

For unrestricted trading this also controls every one-day gamble. At fixed
prices the latter condition suffices because a whole history of orders has
the same value as its total holdings.
-/

namespace Rati.LogicalInduction.Universal

variable {Φ World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {W : WorldStream World} {eval : World → Φ → R} {P : Market Φ R}

/-- Every gamble risking at most one returns at most `K`, on the same world set. -/
def Centered (s : Set World) (eval : World → Φ → R) (p : Φ → R) (K : R) : Prop :=
  ∀ h : Portfolio Φ R, (∀ w ∈ s, -1 ≤ portfolioProfit (fun _ => p) eval h w 0) →
    ∀ w ∈ s, portfolioProfit (fun _ => p) eval h w 0 ≤ K

/-- A common bound for all finite runs, allowed to start late. -/
def TailBound (W : WorldStream World) (eval : World → Φ → R)
    (allowed : ℕ → Set (Portfolio Φ R)) (P : Market Φ R) : Prop :=
  ∃ s : ℕ, ∃ B : R, 1 ≤ B ∧ ∀ T : Trader Φ R, (∀ n, T n ∈ allowed n) →
    (∀ n < s, T n = 0) → ∀ N : ℕ,
    (∀ i ≤ N, ∀ w ∈ W.atDay i, -1 ≤ worldProfit P eval T w i) →
    ∀ w ∈ W.atDay N, worldProfit P eval T w N ≤ B

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem quiet {T : Trader Φ R} {s n : ℕ} (start : ∀ i < s, T i = 0) (hn : n < s)
    (P : Market Φ R) (eval : World → Φ → R) (w : World) :
    worldProfit P eval T w n = 0 := by
  refine Finset.sum_eq_zero fun i hi => ?_
  have := Finset.mem_range.mp hi
  simp [dayProfit, start i (by omega)]

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem sum_profit {ι : Type*} (s : Finset ι) (h : ι → Portfolio Φ R) (P : Market Φ R)
    (eval : World → Φ → R) (w : World) (n : ℕ) :
    portfolioProfit P eval (∑ i ∈ s, h i) w n =
      ∑ i ∈ s, portfolioProfit P eval (h i) w n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.sum_insert hi, portfolioProfit_add, ih, Finset.sum_insert hi]

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem stopped (T : Trader Φ R) (m n : ℕ) (P : Market Φ R)
    (eval : World → Φ → R) (w : World) :
    worldProfit P eval (fun t => if t ≤ m then T t else 0) w n =
      worldProfit P eval T w (min n m) := by
  by_cases hm : n ≤ m
  · rw [min_eq_left hm]
    refine Finset.sum_congr rfl fun i hi => ?_
    have := Finset.mem_range.mp hi
    simp [dayProfit, show i ≤ m by omega]
  rw [min_eq_right (by omega : m ≤ n)]
  let U : Trader Φ R := fun t => if t ≤ m then T t else 0
  change (∑ i ∈ Finset.range (n+1), dayProfit P eval U w i) = _
  rw [← Finset.sum_subset (Finset.range_mono (show m+1 ≤ n+1 by omega))
      (f := fun i => dayProfit P eval U w i) (by
        intro i _ hi
        simp only [Finset.mem_range] at hi
        simp [dayProfit, U, show ¬ i ≤ m by omega])]
  refine Finset.sum_congr rfl fun i hi => ?_
  have := Finset.mem_range.mp hi
  simp [dayProfit, U, show i ≤ m by omega]

omit [LinearOrder R] [IsStrictOrderedRing R] in
private theorem combine (T : ℕ → Trader Φ R) (late : ∀ k n, n < k → T k n = 0)
    (P : Market Φ R) (eval : World → Φ → R) (w : World) (n : ℕ) :
    worldProfit P eval (fun t => ∑ i ∈ Finset.range (t+1), T i t) w n =
      ∑ i ∈ Finset.range (n+1), worldProfit P eval (T i) w n := by
  induction n with
  | zero => simp [worldProfit_zero, dayProfit]
  | succ n ih =>
    rw [worldProfit_succ, ih]
    simp_rw [worldProfit_succ P eval (T _) w n]
    rw [Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_range_succ _ (n+1), quiet (late (n+1)) (Nat.lt_succ_self n) P eval w, add_zero]
    · exact sum_profit _ (fun i => T i (n+1)) P eval w (n+1)

/-- The risk allocation for successive blocks. -/
def blockRisk (k : ℕ) : R := (1 / 2 : R) ^ (k+1)

theorem blockRisk_pos (k : ℕ) : 0 < blockRisk (R := R) k := by unfold blockRisk; positivity

private theorem blockRisk_le (k : ℕ) : blockRisk (R := R) k ≤ 1 :=
  pow_le_one₀ (by positivity) (by norm_num)

variable {allowed : ℕ → Set (Portfolio Φ R)}

theorem exists_block (zero : ∀ n, 0 ∈ allowed n)
    (scale : ∀ n, ∀ q ∈ allowed n, ∀ c : R, 0 ≤ c → c ≤ 1 → c • q ∈ allowed n)
    (failure : ¬ TailBound W eval allowed P) (i s : ℕ) :
    ∃ m : ℕ, ∃ T : Trader Φ R, s ≤ m ∧
      (∀ n, T n ∈ allowed n) ∧ (∀ n, n < s ∨ m < n → T n = 0) ∧
      (∀ n, ∀ w ∈ W.atDay n, -blockRisk i ≤ worldProfit P eval T w n) ∧
      ∃ w ∈ W.atDay m, (i : R) + 1 < worldProfit P eval T w m := by
  have pos : 0 < blockRisk (R := R) i := blockRisk_pos i
  have lim : (1 : R) ≤ (i + 1 : R) / blockRisk i := by
    rw [le_div_iff₀ pos, one_mul]
    exact (blockRisk_le i).trans (by simp)
  unfold TailBound at failure
  push Not at failure
  obtain ⟨T, ok, late, m, risk, w, live, gain⟩ := failure s _ lim
  have large : (i : R) + 1 < blockRisk i * worldProfit P eval T w m := by
    rw [mul_comm]
    exact (div_lt_iff₀ pos).mp gain
  refine ⟨m, fun n => blockRisk (R := R) i • (if n ≤ m then T n else 0), ?_, ?_, ?_, ?_, ?_⟩
  · by_contra! h
    rw [quiet late h, mul_zero] at large
    exact not_lt_of_ge (by positivity) large
  · intro n
    apply scale n _ _ _ pos.le (blockRisk_le _)
    split <;> [exact ok n; exact zero n]
  · intro n hn
    rcases hn with early | after
    · simp [late n early]
    · simp [after.not_ge]
  · intro n v hv
    rw [worldProfit_smul, stopped]
    simpa using mul_le_mul_of_nonneg_left
      (risk (min n m) (min_le_right ..) v (W.anti (min_le_left ..) hv)) pos.le
  · exact ⟨w, live, by rw [worldProfit_smul, stopped, min_self]; exact large⟩

/-- Start the next search immediately after the previous settlement. -/
def blockStart (last : ℕ → ℕ → ℕ) : ℕ → ℕ :=
  Nat.rec 0 (fun i k => last i k + 1)

/-- The combined order needs at most the first n + 1 blocks on date n. -/
noncomputable def splice (last : ℕ → ℕ → ℕ) (run : ℕ → ℕ → Trader Φ R) : Trader Φ R :=
  fun n => ∑ i ∈ Finset.range (n + 1), run i (blockStart last i) n

/-- A choice of successful finite runs suffices to build one exploiter.
The choice may come from classical selection or an effective search. -/
theorem splice_exploits [Archimedean R] (zero : ∀ n, 0 ∈ allowed n)
    {last : ℕ → ℕ → ℕ} {run : ℕ → ℕ → Trader Φ R}
    (progress : ∀ i s, s ≤ last i s)
    (valid : ∀ i s n, run i s n ∈ allowed n)
    (window : ∀ i s n, n < s ∨ last i s < n → run i s n = 0)
    (risk : ∀ i s n, ∀ w ∈ W.atDay n, -blockRisk i ≤ worldProfit P eval (run i s) w n)
    (wins : ∀ i s, ∃ w ∈ W.atDay (last i s), (i : R) + 1 <
      worldProfit P eval (run i s) w (last i s)) :
    (∀ n, splice last run n ∈ allowed n) ∧ ExploitsStream W eval P (splice last run) := by
  classical
  let s := blockStart last
  have step (i : ℕ) : s (i+1) = last i (s i) + 1 := rfl
  have inc : StrictMono s :=
    strictMono_nat_of_lt_succ fun i => by rw [step]; exact Nat.lt_succ_of_le (progress i _)
  let T := fun i => run i (s i)
  have late (i n : ℕ) (h : n < i) : T i n = 0 :=
    window i _ _ (.inl (h.trans_le (inc.id_le i)))
  let U : Trader Φ R := fun n => ∑ i ∈ Finset.range (n+1), T i n
  have ok : ∀ n, U n ∈ allowed n := by
    intro n
    by_cases h : ∃ i ∈ Finset.range (n+1), T i n ≠ 0
    · obtain ⟨i, hi, hne⟩ := h
      have lo : s i ≤ n := le_of_not_gt fun h => hne (window i _ n (.inl h))
      have hi' : n < s (i+1) := by
        rw [step]
        exact Nat.lt_succ_of_le (le_of_not_gt fun h => hne (window i _ n (.inr h)))
      unfold U
      rw [Finset.sum_eq_single_of_mem i hi]
      · exact valid i _ n
      intro j _ hji
      rcases lt_or_gt_of_ne hji with l | g
      · have a := (inc.monotone (show j+1 ≤ i from l)).trans lo
        rw [step] at a
        exact window j _ n (.inr a)
      · exact window j _ n (.inl (hi'.trans_le (inc.monotone g)))
    · push Not at h
      unfold U
      rw [Finset.sum_eq_zero h]
      exact zero n
  have capital (n : ℕ) (w : World) :
      (∑ i ∈ Finset.range (n+1), (blockRisk i + worldProfit P eval (T i) w n)) ≤
        1 + worldProfit P eval U w n := by
    rw [Finset.sum_add_distrib, show worldProfit P eval U w n = _ from combine T late P eval w n]
    simp only [blockRisk, Rati.Math.sum_half_pow_succ]
    exact add_le_add_left (sub_le_self _ (by positivity)) _
  have nn (n : ℕ) (w : World) (hw : w ∈ W.atDay n) (i : ℕ) :
      0 ≤ blockRisk i + worldProfit P eval (T i) w n :=
    neg_le_iff_add_nonneg'.mp (risk i _ n w hw)
  change (∀ n, U n ∈ allowed n) ∧ ExploitsStream W eval P U
  refine ⟨ok, ⟨1, ?_⟩, ?_⟩
  · intro n w hw
    exact neg_le_iff_add_nonneg'.mpr
      ((Finset.sum_nonneg (fun i _ => nn n w hw i)).trans (capital n w))
  intro M
  obtain ⟨i, hi⟩ := exists_nat_gt M
  let m := last i (s i)
  obtain ⟨w, hw, large⟩ := wins i (s i)
  have mem : i ∈ Finset.range (m+1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le ((inc.id_le i).trans (progress i _)))
  have a := (Finset.single_le_sum (f := fun j => blockRisk j + worldProfit P eval (T j) w m)
    (fun j _ => nn m w hw j) mem).trans (capital m w)
  change (i : R) + 1 < worldProfit P eval (T i) w m at large
  exact ⟨m, w, hw, by linarith [blockRisk_pos (R := R) i]⟩

/-- Combine the half-budget blocks. At most one block places orders on any
day, so convexity of the allowed daily order set is unnecessary. -/
theorem tail_bound [Archimedean R] (zero : ∀ n, 0 ∈ allowed n)
    (scale : ∀ n, ∀ q ∈ allowed n, ∀ c : R, 0 ≤ c → c ≤ 1 → c • q ∈ allowed n)
    (li : IsLogicalInductorStream W eval {T | ∀ n, T n ∈ allowed n} P) :
    TailBound W eval allowed P := by
  classical
  by_contra failure
  choose last run progress valid window risk wins using exists_block zero scale failure
  obtain ⟨ok, profit⟩ := splice_exploits zero progress valid window risk wins
  exact li _ ok profit

/-- A bound on total profit at unit risk on finite runs starting at `m`.
The downside bound is imposed only through the date being tested. -/
def WealthAt (W : WorldStream World) (eval : World → Φ → R) (P : Market Φ R)
    (m : ℕ) (C : R) : Prop :=
  ∀ T : Trader Φ R, (∀ j < m, T j = 0) → ∀ n : ℕ,
    (∀ j ≤ n, ∀ w ∈ W.atDay j, -1 ≤ worldProfit P eval T w j) →
    ∀ w ∈ W.atDay n, worldProfit P eval T w n ≤ C

/-- Buying only once tests the same constant on the static payoff set. -/
theorem one_day_of_wealth {m n : ℕ} {K : R} (bound : WealthAt W eval P m K) (hn : m ≤ n) :
    Centered (W.atDay n) eval (P n) K := by
  intro h risk w hw
  let T : Trader Φ R := fun i => if i = n then h else 0
  have wait : ∀ i < n, T i = 0 := fun i hi => ite_eq_right hi.ne
  have eq (v : World) :
      worldProfit P eval T v n = portfolioProfit (fun _ => P n) eval h v 0 := by
    rw [worldProfit, Finset.sum_range_succ, Finset.sum_eq_zero (fun i hi =>
      show dayProfit P eval T v i = 0 from by
        rw [dayProfit, wait i (Finset.mem_range.mp hi), portfolioProfit_zero]), zero_add]
    change portfolioProfit P eval (if n = n then h else 0) v n = _
    rw [ite_eq_left rfl]; rfl
  rw [← eq w]
  refine bound T (fun i hi => wait i (hi.trans_le hn)) n ?_ w hw
  intro i hi v hv
  rcases hi.eq_or_lt with rfl | lt
  · rw [eq]
    exact risk v hv
  · rw [quiet wait lt]
    simp

/-- In particular a protected market eventually has uniformly bounded
one-day upside at unit risk, across arbitrary finite portfolios. -/
theorem depth_of_li [Archimedean R] (safe : IsLogicalInductorStream W eval Set.univ P) :
    ∃ N : ℕ, ∃ K : R, 1 ≤ K ∧ ∀ n ≥ N, Centered (W.atDay n) eval (P n) K := by
  classical
  obtain ⟨s, B, pos, bound⟩ := tail_bound (allowed := fun _ => Set.univ)
    (fun _ => trivial) (fun _ _ _ _ _ _ => trivial) (W := W) (eval := eval) (P := P)
    (fun T _ => safe T trivial)
  exact ⟨s, B, pos, fun n hn => one_day_of_wealth (fun T => bound T (fun _ => trivial)) hn⟩

/-- The reverse implication discards the original finite prefix, charges its
worst possible value against the remaining budget and scales down once. -/
theorem li_of_local_tail (zero : ∀ n, 0 ∈ allowed n)
    (scale : ∀ n, ∀ q ∈ allowed n, ∀ c : R, 0 ≤ c → c ≤ 1 → c • q ∈ allowed n)
    (localCap : ∀ n, FiniteUpside (W.atDay n) eval (allowed n))
    (bound : TailBound W eval allowed P) :
    IsLogicalInductorStream W eval {T | ∀ n, T n ∈ allowed n} P := by
  obtain ⟨s, K, hK, hb⟩ := bound
  rintro T (ht : ∀ n, T n ∈ allowed n) ⟨⟨B, risk⟩, big⟩
  obtain ⟨C, hc, hprefix⟩ := upper_prefix localCap ht risk s
  let D := 1 + |B| + C
  have one : 1 ≤ D := by unfold D; linarith [abs_nonneg B]
  have pos : 0 < D := zero_lt_one.trans_le one
  let U : Trader Φ R := fun n => D⁻¹ • shiftTrader s T n
  have ok (n : ℕ) : U n ∈ allowed n := by
    apply scale n _ _ _ (inv_pos.mpr pos).le (inv_le_one_of_one_le₀ one)
    unfold shiftTrader
    split <;> [exact ht n; exact zero n]
  have late (n : ℕ) (h : n < s) : U n = 0 := by simp [U, shiftTrader, h.not_ge]
  have boundU (n : ℕ) (w : World) (hw : w ∈ W.atDay n) : -1 ≤ worldProfit P eval U w n := by
    by_cases hn : n < s
    · rw [quiet late hn]; simp
    unfold U
    rw [worldProfit_smul, worldProfit_shiftTrader_eq_sub P eval s T w (le_of_not_gt hn),
      inv_mul_eq_div, le_div_iff₀ pos]
    have before := (hprefix s le_rfl w (W.anti (le_of_not_gt hn) hw)).1
    unfold D
    linarith [risk n w hw, le_abs_self B]
  obtain ⟨n, w, hw, h⟩ := big (C + K * D)
  rcases lt_or_ge n s with hn | hn
  · have pre := (hprefix n hn.le w hw).2
    exact (not_lt_of_ge (pre.trans (le_add_of_nonneg_right
      (mul_nonneg (zero_le_one.trans hK) pos.le)))) h
  have after := hb U ok late n (fun i _ => boundU i) w hw
  unfold U at after
  rw [worldProfit_smul, worldProfit_shiftTrader_eq_sub P eval s T w hn,
    inv_mul_eq_div, div_le_iff₀ pos] at after
  linarith [(hprefix s le_rfl w (W.anti hn hw)).1]

/-- With arbitrary payoffs, this is the only additional local condition.
It must hold even on dates before the tail starts. -/
theorem local_tail_iff [Archimedean R] (zero : ∀ n, 0 ∈ allowed n)
    (scale : ∀ n, ∀ q ∈ allowed n, ∀ c : R, 0 ≤ c → c ≤ 1 → c • q ∈ allowed n) :
    IsLogicalInductorStream W eval {T | ∀ n, T n ∈ allowed n} P ↔
      (∀ n, FiniteUpside (W.atDay n) eval (allowed n)) ∧ TailBound W eval allowed P :=
  ⟨fun safe => ⟨finiteUpside_of_li zero safe, tail_bound zero scale safe⟩,
    fun h => li_of_local_tail zero scale h.1 h.2⟩

theorem li_of_tail_bound (zero : ∀ n, 0 ∈ allowed n)
    (scale : ∀ n, ∀ q ∈ allowed n, ∀ c : R, 0 ≤ c → c ≤ 1 → c • q ∈ allowed n)
    (bounded : ∀ φ, ∃ b : R, ∀ w ∈ W.atDay 0, |eval w φ| ≤ b)
    (bound : TailBound W eval allowed P) :
    IsLogicalInductorStream W eval {T | ∀ n, T n ∈ allowed n} P := by
  exact li_of_local_tail zero scale (fun n => finiteUpside_of_initial bounded n) bound

theorem tail_bound_iff [Archimedean R] (zero : ∀ n, 0 ∈ allowed n)
    (scale : ∀ n, ∀ q ∈ allowed n, ∀ c : R, 0 ≤ c → c ≤ 1 → c • q ∈ allowed n)
    (bounded : ∀ φ, ∃ b : R, ∀ w ∈ W.atDay 0, |eval w φ| ≤ b) :
    IsLogicalInductorStream W eval {T | ∀ n, T n ∈ allowed n} P ↔ TailBound W eval allowed P :=
  ⟨tail_bound zero scale, li_of_tail_bound zero scale bounded⟩

variable {s : Set World} {p : Φ → R} {K : R}

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem const_profit (T : Trader Φ R) (p : Φ → R) (eval : World → Φ → R) (w : World) (n : ℕ) :
    worldProfit (fun _ => p) eval T w n =
      portfolioProfit (fun _ => p) eval (∑ i ∈ Finset.range (n+1), T i) w 0 :=
  (sum_profit _ T (fun _ => p) eval w 0).symm

theorem Centered.bound (h : Centered s eval p K) (q : Portfolio Φ R) {D : R} (pos : 0 < D)
    (risk : ∀ w ∈ s, -D ≤ portfolioProfit (fun _ => p) eval q w 0) (w : World) (hw : w ∈ s) :
    portfolioProfit (fun _ => p) eval q w 0 ≤ K * D := by
  have a := h (D⁻¹ • q) (fun v hv => by
    rw [portfolioProfit_smul, inv_mul_eq_div, le_div_iff₀ pos, neg_one_mul]
    exact risk v hv) w hw
  rwa [portfolioProfit_smul, inv_mul_eq_div, div_le_iff₀ pos] at a

/-- A static center works even for unboundedly many claims and worlds. -/
theorem li_of_centered (h : Centered s eval p K) :
    IsLogicalInductorStream (.const s) eval Set.univ (fun _ => p) := by
  rintro T _ ⟨⟨B, risk⟩, big⟩
  obtain ⟨n, w, hw, high⟩ := big (K * (|B|+1))
  refine high.not_ge ?_
  rw [const_profit]
  apply h.bound _ (by positivity) _ w hw
  intro v hv
  rw [← const_profit]
  exact le_trans (neg_le_neg (by linarith [le_abs_self B])) (risk n v hv)

/-- A single price vector that remains centered after some date suffices. -/
theorem li_of_eventually_centered {N : ℕ}
    (bounded : ∀ φ, ∃ b : R, ∀ w ∈ W.atDay 0, |eval w φ| ≤ b)
    (center : ∀ n ≥ N, Centered (W.atDay n) eval p K) :
    IsLogicalInductorStream W eval Set.univ (fun _ => p) := by
  suffices b : TailBound W eval (fun _ => Set.univ) (fun _ => p) from fun T _ =>
    li_of_tail_bound (fun _ => trivial) (fun _ _ _ _ _ _ => trivial) bounded b T (fun _ => trivial)
  refine ⟨N, max 1 K, le_max_left .., ?_⟩
  intro T _ late n risk w hw
  rcases lt_or_ge n N with hn | hn
  · rw [quiet late hn]
    exact zero_le_one.trans (le_max_left ..)
  rw [const_profit]
  refine (center n hn _ ?_ w hw).trans (le_max_right ..)
  intro v hv
  rw [← const_profit]
  exact risk n le_rfl v hv

end Rati.LogicalInduction.Universal

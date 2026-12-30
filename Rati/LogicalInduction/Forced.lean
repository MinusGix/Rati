/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Mathlib.Order.Filter.CountableInter
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.UnitInterval
import Rati.LogicalInduction.Dichotomy

/-!
# What every strong enough market must satisfy

No market resists every trader. A property is *forced* if some countable family of continuous
traders can only be resisted by markets that have it. Forced properties hold together, countably
many at a time, and never contradict each other (`forced`, a filter). Yet each single market
lacks one of them (`avoids_forced`).

The main example answers "how cheap may insurance get?" on the silent alarm. That the prices stay
above a schedule `f` named in advance is forced exactly when `f` has a finite total
(`insurance_iff`).
-/

namespace Rati.LogicalInduction

open Finset Filter

variable {World Φ : Type*}

/-- All prices lie between zero and one. -/
def Unit01 (P : Market Φ ℚ) : Prop := ∀ d φ, 0 ≤ P d φ ∧ P d φ ≤ 1

/-- The market does not let this strategy become rich. -/
def Resists (W : WorldStream World) (holds : World → Set Φ) (P : Market Φ ℚ)
    (S : ExprStrategy Φ ℚ) : Prop :=
  ¬ ExploitsStream W (Dichotomy.truth holds) P (S.toTrader P)

/-- The properties forced by countable families taken from the class `C` of strategies. -/
def forcedBy (C : Set (ExprStrategy Φ ℚ)) (W : WorldStream World) (holds : World → Set Φ) :
    Filter (Market Φ ℚ) where
  sets := {A | ∃ S : ℕ → ExprStrategy Φ ℚ, ∀ P, Unit01 P →
    (∀ i, S i ∈ C → Resists W holds P (S i)) → P ∈ A}
  univ_sets := ⟨fun _ => ⟨fun _ => ⟨[]⟩, fun _ => by simp [DayStrategy.rank]⟩, fun _ _ _ => trivial⟩
  sets_of_superset := fun ⟨S, h⟩ sub => ⟨S, fun P u r => sub (h P u r)⟩
  inter_sets := by
    rintro A B ⟨S, hS⟩ ⟨T, hT⟩
    refine ⟨fun k => if k.unpair.1 = 0 then S k.unpair.2 else T k.unpair.2, fun P u r => ⟨?_, ?_⟩⟩
    · exact hS P u fun i => by simpa using r (Nat.pair 0 i)
    · exact hT P u fun i => by simpa using r (Nat.pair 1 i)

/-- The properties forced by countable families of continuous traders. -/
abbrev forced (W : WorldStream World) (holds : World → Set Φ) : Filter (Market Φ ℚ) :=
  forcedBy Set.univ W holds

variable {C : Set (ExprStrategy Φ ℚ)} {W : WorldStream World} {holds : World → Set Φ}

/-- What one trader forces is forced. -/
theorem mem_forcedBy {A : Set (Market Φ ℚ)} (S : ExprStrategy Φ ℚ) (mem : S ∈ C)
    (h : ∀ P, Unit01 P → Resists W holds P S → P ∈ A) : A ∈ forcedBy C W holds :=
  ⟨fun _ => S, fun P u r => h P u (r 0 mem)⟩

theorem unit_mem : {P | Unit01 P} ∈ forcedBy C W holds := ⟨fun _ => ⟨fun _ => ⟨[]⟩, fun _ => by
  simp [DayStrategy.rank]⟩, fun _ u _ => u⟩

/-- Countably many forced properties are forced together. -/
instance : CountableInterFilter (forcedBy C W holds) := by
  refine ⟨fun F count h => ?_⟩
  rcases F.eq_empty_or_nonempty with rfl | ne
  · simp
  obtain ⟨A, rfl⟩ := count.exists_eq_range ne
  choose S hS using fun k => h (A k) ⟨k, rfl⟩
  refine ⟨fun k => S k.unpair.1 k.unpair.2, fun P u r => ?_⟩
  rintro _ ⟨k, rfl⟩
  exact hS k P u fun i => by simpa using r (Nat.pair k i)

/-- Nothing contradictory is forced. -/
instance : (forcedBy C W holds).NeBot := by
  refine ⟨fun bot => ?_⟩
  have m : (∅ : Set (Market Φ ℚ)) ∈ forcedBy C W holds := bot ▸ mem_bot
  obtain ⟨S, h⟩ := m
  obtain ⟨P, u, r⟩ := Dichotomy.resisted_from_any_start (W := W) (holds := holds) S
    (Q := fun _ _ => 0) (by simp)
  have start : Dichotomy.splice (fun _ _ => 0) P 0 = P := by
    funext n; simp [Dichotomy.splice]
  exact h P u fun i _ => by have := r 0 i; rwa [start] at this

/-- **No single market has every forced property**, when uncertainty never becomes finite. -/
theorem avoids_forced (com : Dichotomy.Combines holds) (inf : Dichotomy.NeverFinite W holds)
    (P : Market Φ ℚ) : {P}ᶜ ∈ forced W holds := by
  obtain ⟨T, -, hT⟩ := Dichotomy.insurer_exploits com inf
  let S := Dichotomy.blind (T P)
  have hS : ExploitsStream W (Dichotomy.truth holds) P (S.toTrader P) := by
    rw [Dichotomy.blind_eq]; exact hT P
  refine mem_forcedBy S trivial fun Q _ r e => ?_
  rw [Set.mem_singleton_iff.mp e] at r
  exact r hS

/-! ### Two tools -/

/-- A nonnegative series with bounded partial sums has small tails. -/
theorem tail_small {u : ℕ → ℚ} {B : ℚ} (hB : ∀ N, ∑ n ∈ range N, u n ≤ B)
    {δ : ℚ} (hδ : 0 < δ) : ∃ N, ∀ n ≥ N, ∑ i ∈ range n, u i ≤ ∑ i ∈ range N, u i + δ := by
  by_contra! far
  have grow (k : ℕ) : ∃ N, k * δ ≤ ∑ n ∈ range N, u n := by
    induction k with
    | zero => exact ⟨0, by simp⟩
    | succ k ih =>
      obtain ⟨N, hN⟩ := ih
      obtain ⟨n, -, h⟩ := far N
      exact ⟨n, by push_cast; linarith⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (B / δ)
  obtain ⟨N, hN⟩ := grow k
  linarith [(div_lt_iff₀ hδ).mp hk, hB N]

/-- Trade one claim a day, `c n` on day `n`, in the quantity `x n`. -/
def single (c : ℕ → Φ) (x : ℕ → ExpressibleFeature Φ ℚ) (h : ∀ n, (x n).rank ≤ n) :
    ExprStrategy Φ ℚ where
  day n := ⟨[(c n, x n)]⟩
  causal n := by simpa [DayStrategy.rank] using h n

theorem profit_single {eval : World → Φ → ℚ} {c : ℕ → Φ} {x : ℕ → ExpressibleFeature Φ ℚ} {h}
    (P : Market Φ ℚ) (w : World) (N : ℕ) :
    worldProfit P eval ((single c x h).toTrader P) w N =
      ∑ n ∈ range (N + 1), (x n).eval P * (eval w (c n) - P n (c n)) := by
  refine sum_congr rfl fun n _ => ?_
  simp [dayProfit, single, ExprStrategy.toTrader, DayStrategy.toPortfolio]

/-! ### How cheap may insurance get? -/

namespace SilentAlarm

/-- In each world of the alarm, the claims that hold: the day on which it rings. -/
def alarm (w : SilentAlarm.World) : Set ℕ := {k | w = some k}

theorem truth_alarm : Dichotomy.truth alarm = rings := by
  funext w k
  by_cases h : w = some k <;> simp [Dichotomy.truth, Dichotomy.pays, rings, alarm, h]

/-- Weights that grow without bound while the weighted total stays finite. -/
theorem exists_weights {f : ℕ → ℚ} (pos : ∀ n, 0 ≤ f n) {B : ℚ}
    (hB : ∀ N, ∑ n ∈ range N, f n ≤ B) :
    ∃ q : ℕ → ℕ, (∀ k, ∃ N, ∀ n ≥ N, k ≤ q n) ∧ ∃ D, ∀ N, ∑ n ∈ range N, q n * f n ≤ D := by
  choose T hT using fun k : ℕ => tail_small hB (δ := (1 / 2) ^ k) (by positivity)
  refine ⟨fun n => #{k ∈ range (n + 1) | T k ≤ n}, fun k => ?_, 2, fun N => ?_⟩
  · refine ⟨k + ∑ i ∈ range k, T i, fun n hn => ?_⟩
    have : range k ⊆ {k ∈ range (n + 1) | T k ≤ n} := fun i hi => by
      have := single_le_sum (f := T) (fun _ _ => Nat.zero_le _) hi
      have := mem_range.mp hi
      simp only [mem_filter, mem_range]
      omega
    simpa using card_le_card this
  · have tail (k : ℕ) : ∑ n ∈ range N, (if T k ≤ n then f n else 0) ≤ (1 / 2) ^ k := by
      rw [← sum_filter]
      rcases le_total (T k) N with h | h
      · have : {n ∈ range N | T k ≤ n} = Ico (T k) N := by
          ext n; simp only [mem_filter, mem_range, mem_Ico]; omega
        rw [this]
        have := sum_range_add_sum_Ico f h
        linarith [hT k N h]
      · rw [filter_eq_empty_iff.mpr fun n hn => by have := mem_range.mp hn; omega]
        simp
    calc ∑ n ∈ range N, (#{k ∈ range (n + 1) | T k ≤ n} : ℚ) * f n
        ≤ ∑ n ∈ range N, ∑ k ∈ range N, (if T k ≤ n then f n else 0) := by
          refine sum_le_sum fun n hn => ?_
          rw [← sum_filter, sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card ?_)) (pos n)
          exact filter_subset_filter _ (range_subset_range.mpr (mem_range.mp hn))
      _ = ∑ k ∈ range N, ∑ n ∈ range N, (if T k ≤ n then f n else 0) := sum_comm
      _ ≤ ∑ k ∈ range N, (1 / 2 : ℚ) ^ k := sum_le_sum fun k _ => tail k
      _ ≤ 2 := by
          have (m : ℕ) : ∑ k ∈ range m, (1 / 2 : ℚ) ^ k = 2 - 2 * (1 / 2) ^ m := by
            induction m with
            | zero => simp
            | succ m ih => rw [sum_range_succ, ih, pow_succ]; ring
          rw [this]
          linarith [show (0 : ℚ) < (1 / 2) ^ N by positivity]

/-- How much insurance to buy: `q` units when the price is far below `f`, and none above `f`. -/
def ramp (f : ℚ) (q n : ℕ) : ExpressibleFeature ℕ ℚ :=
  if f = 0 then .const 0 else
    .mul (.const q) (.max (.const 0) (.add (.const 1) (.mul (.const (-1 / f)) (.price n n))))

theorem ramp_rank (f : ℚ) (q n : ℕ) : (ramp f q n).rank ≤ n := by
  unfold ramp; split <;> simp [ExpressibleFeature.rank]

theorem ramp_eval {P : Market ℕ ℚ} (u : Unit01 P) {f : ℚ} (hf : 0 ≤ f) (q n : ℕ) :
    0 ≤ (ramp f q n).eval P ∧ (ramp f q n).eval P * P n n ≤ q * f ∧
      (2 * P n n < f → q ≤ 2 * (ramp f q n).eval P) := by
  have p0 := (u n n).1
  unfold ramp
  split_ifs with h
  · subst h
    exact ⟨le_rfl, by simp [ExpressibleFeature.eval], fun lt => by linarith⟩
  have hf : 0 < f := lt_of_le_of_ne hf (Ne.symm h)
  simp only [ExpressibleFeature.eval]
  have e : 1 + -1 / f * P n n = 1 - P n n / f := by ring
  rw [e]
  have q0 : (0 : ℚ) ≤ q := Nat.cast_nonneg q
  refine ⟨mul_nonneg q0 (le_max_left _ _), ?_, fun lt => ?_⟩
  · rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ q0
    rcases le_total (P n n) f with le | le
    · have : max 0 (1 - P n n / f) ≤ 1 := max_le zero_le_one (by linarith [div_nonneg p0 hf.le])
      nlinarith
    · have : 1 ≤ P n n / f := (one_le_div hf).mpr le
      rw [max_eq_left (by linarith)]
      linarith
  · have : P n n / f < 1 / 2 := (div_lt_iff₀ hf).mpr (by linarith)
    have : 1 / 2 ≤ max 0 (1 - P n n / f) := le_max_of_le_right (by linarith)
    nlinarith

/-- **How cheap insurance may get.** The prices stay above the schedule `f` from some day on, in
every strong enough market, exactly when `f` has a finite total. So insurance must cost more than
any affordable schedule that can be named in advance, and nothing more can be demanded. -/
theorem insurance_iff {f : ℕ → ℚ} (pos : ∀ n, 0 ≤ f n) :
    {P : Market ℕ ℚ | ∀ᶠ n in atTop, f n ≤ P n n} ∈ forced silent alarm ↔
      ∃ B, ∀ N, ∑ n ∈ range N, f n ≤ B := by
  constructor
  · intro above
    have total : {P : Market ℕ ℚ | ∃ B, ∀ N, ∑ n ∈ range N, P n n ≤ B} ∈ forced silent alarm :=
      mem_forcedBy (blind fun _ => -1) trivial fun P u r =>
        total_bounded (fun n => (u n n).1) (by rwa [Resists, truth_alarm] at r)
    obtain ⟨P, ⟨above, B, hB⟩, u⟩ :=
      (forced silent alarm).nonempty_of_mem (inter_mem (inter_mem above total) unit_mem)
    obtain ⟨m, hm⟩ := eventually_atTop.mp above
    refine ⟨∑ n ∈ range m, f n + B, fun N => ?_⟩
    calc ∑ n ∈ range N, f n ≤ ∑ n ∈ range N, ((if n < m then f n else 0) + P n n) := by
          refine sum_le_sum fun n _ => ?_
          split_ifs with h
          · linarith [(u n n).1]
          · linarith [hm n (not_lt.mp h)]
      _ ≤ _ := by
          rw [sum_add_distrib, ← sum_filter]
          refine add_le_add (sum_le_sum_of_subset_of_nonneg (fun n hn => ?_) fun n _ _ => pos n)
            (hB N)
          exact mem_range.mpr (mem_filter.mp hn).2
  · rintro ⟨B, hB⟩
    obtain ⟨q, grow, D, hD⟩ := exists_weights (f := fun n => 2 * f n)
      (fun n => mul_nonneg zero_le_two (pos n)) (B := 2 * B)
      (fun N => by rw [← mul_sum]; linarith [hB N])
    refine mem_forcedBy (single id (fun n => ramp (2 * f n) (q n) n) fun n => ramp_rank _ _ _)
      trivial fun P u r => ?_
    have x n := ramp_eval u (mul_nonneg zero_le_two (pos n)) (q n) n
    by_contra often
    rw [Resists, truth_alarm] at r
    have cost (N) : -D ≤ ∑ n ∈ range N, (ramp (2 * f n) (q n) n).eval P * -P n n := by
      have := (sum_le_sum fun n (_ : n ∈ range N) => (x n).2.1).trans (hD N)
      simp only [mul_neg, sum_neg_distrib]
      exact neg_le_neg this
    have parts (w N) : worldProfit P rings ((single id (fun n => ramp (2 * f n) (q n) n)
        fun n => ramp_rank _ _ _).toTrader P) w N =
          ∑ n ∈ range (N + 1), (ramp (2 * f n) (q n) n).eval P * rings w n +
            ∑ n ∈ range (N + 1), (ramp (2 * f n) (q n) n).eval P * -P n n := by
      rw [profit_single, ← sum_add_distrib]
      exact sum_congr rfl fun n _ => by simp only [id]; ring
    refine r ⟨⟨D, fun N w _ => ?_⟩, fun M => ?_⟩
    · rw [parts]
      have : 0 ≤ ∑ n ∈ range (N + 1), (ramp (2 * f n) (q n) n).eval P * rings w n :=
        sum_nonneg fun n _ => mul_nonneg (x n).1 (by unfold rings; split <;> norm_num)
      linarith [cost (N + 1)]
    · obtain ⟨k, hk⟩ := exists_nat_gt (2 * (M + D))
      obtain ⟨N, hN⟩ := grow k
      simp only [Set.mem_ofPred_eq, eventually_atTop, not_exists, not_forall, not_le] at often
      obtain ⟨n, hn, low⟩ := often N
      refine ⟨n, some n, fun k hk h => hk.ne (Option.some.inj h).symm, ?_⟩
      rw [parts]
      have : ∑ m ∈ range (n + 1), (ramp (2 * f m) (q m) m).eval P * rings (some n) m =
          (ramp (2 * f n) (q n) n).eval P := by simp [rings]
      rw [this]
      have : (k : ℚ) ≤ q n := by exact_mod_cast hN n hn
      linarith [cost (n + 1), (x n).2.2 (by linarith)]

/-- Typical price sequences, in the sense of Baire category, exceed every level below one again
and again. So by `eventually_cheap` one seller exploits a typical market on the alarm. -/
theorem typical_dear {e : ℝ} (he : e < 1) :
    ∀ᶠ p : ℕ → unitInterval in residual _, ∃ᶠ n in atTop, e < p n := by
  have opens (N : ℕ) : IsOpen (⋃ n ≥ N, {p : ℕ → unitInterval | e < p n}) :=
    isOpen_iUnion fun n => isOpen_iUnion fun _ => isOpen_lt continuous_const
      (continuous_subtype_val.comp (continuous_apply n))
  have dense (N : ℕ) : Dense (⋃ n ≥ N, {p : ℕ → unitInterval | e < p n}) := fun p => by
    refine mem_closure_of_tendsto (f := fun n => Function.update p n 1) (b := atTop) ?_ ?_
    · refine tendsto_pi_nhds.mpr fun k => tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop k] with n hn
      rw [Function.update_of_ne hn.ne]
    · filter_upwards [eventually_ge_atTop N] with n hn
      exact Set.mem_iUnion₂.mpr ⟨n, hn, by simpa using he⟩
  have all := eventually_countable_forall.mpr fun N =>
    residual_of_dense_open (opens N) (dense N)
  filter_upwards [all] with p hp
  refine frequently_atTop.mpr fun N => ?_
  obtain ⟨n, hn, h⟩ := Set.mem_iUnion₂.mp (hp N)
  exact ⟨n, hn, h⟩

end SilentAlarm

end Rati.LogicalInduction

/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Mathlib.Topology.Instances.Rat
import Rati.LogicalInduction.Forced

/-!
# When must two strong reasoners agree?

Two markets price the same claims. Traders see both. All traders here are continuous and win as in
the logical induction paper.

* **One trader works in both markets.** Then the prices must meet, on every claim and with no need
  for any answer (`arbitrage`).
* **Each trader works in one market.** Then answers are needed.
  * If each claim settles by the next day, the squared differences have a finite total
    (`prompt_agreement`).
  * If each claim settles some day, with no bound on the wait, the prices still meet
    (`late_agreement`). Two traders do this and know nothing in advance: their orders
    use an answer only after it is out (`bettor_honest`).
  * If a claim never settles, the two may disagree forever (`never_settled`).

A trader who already knows the answers would force much more (`foreknowledge`). This is why it
matters that the traders above are honest.
-/

namespace Rati.LogicalInduction.Agreement

open Finset Filter Dichotomy

variable {World Φ : Type*}

/-- A pair of markets is one market with two copies of each claim. Both copies hold together. -/
def pair (holds : World → Set Φ) (w : World) : Set (Φ ⊕ Φ) := Sum.elim id id ⁻¹' holds w

@[simp] theorem truth_inl (holds : World → Set Φ) (w : World) (φ : Φ) :
    truth (pair holds) w (.inl φ) = truth holds w φ := by
  by_cases h : φ ∈ holds w <;> simp [truth, pays, pair, h]

@[simp] theorem truth_inr (holds : World → Set Φ) (w : World) (φ : Φ) :
    truth (pair holds) w (.inr φ) = truth holds w φ := by
  by_cases h : φ ∈ holds w <;> simp [truth, pays, pair, h]

/-- How far apart the two prices of `c n` are on day `n`. -/
def gap (P : Market (Φ ⊕ Φ) ℚ) (c : ℕ → Φ) (n : ℕ) : ℚ := P n (.inl (c n)) - P n (.inr (c n))

/-! ### A trader who works in both markets -/

/-- Buy where the claim is cheap and sell the same amount where it is dear. -/
def arbitrageur (c : ℕ → Φ) : ExprStrategy (Φ ⊕ Φ) ℚ where
  day n := ⟨[(.inl (c n), .sub (.price n (.inr (c n))) (.price n (.inl (c n)))),
    (.inr (c n), .sub (.price n (.inl (c n))) (.price n (.inr (c n))))]⟩
  causal n := by simp [DayStrategy.rank, ExpressibleFeature.rank]

variable {W : WorldStream World} {holds : World → Set Φ}

theorem profit_arbitrageur (c : ℕ → Φ) (P : Market (Φ ⊕ Φ) ℚ) (w : World) (N : ℕ) :
    worldProfit P (truth (pair holds)) ((arbitrageur c).toTrader P) w N =
      ∑ n ∈ range (N + 1), gap P c n ^ 2 := by
  refine sum_congr rfl fun n _ => ?_
  simp only [dayProfit, arbitrageur, ExprStrategy.toTrader, DayStrategy.toPortfolio,
    List.foldr_cons, List.foldr_nil, portfolioProfit_add, portfolioProfit_single,
    portfolioProfit_zero, truth_inl, truth_inr, ExpressibleFeature.eval_sub,
    ExpressibleFeature.eval, gap]
  ring

/-- **A trader working in both markets makes them agree about everything.** The claims need never
settle, and the squared differences have a finite total. -/
theorem arbitrage (live : ∀ n, (W.atDay n).Nonempty) (c : ℕ → Φ) {P : Market (Φ ⊕ Φ) ℚ}
    (r : Resists W (pair holds) P (arbitrageur c)) :
    ∃ B, ∀ N, ∑ n ∈ range N, gap P c n ^ 2 ≤ B := by
  by_contra! big
  refine r ⟨⟨0, fun N w _ => ?_⟩, fun M => ?_⟩
  · rw [profit_arbitrageur, neg_zero]
    exact sum_nonneg fun n _ => sq_nonneg _
  · obtain ⟨N, hN⟩ := big M
    obtain ⟨w, hw⟩ := live N
    refine ⟨N, w, hw, ?_⟩
    rw [profit_arbitrageur, sum_range_succ]
    linarith [sq_nonneg (gap P c N)]

/-! ### Betting with money that comes back late -/

/-- The free money of a bettor. On day `n` it puts the share `s n` of its free money on claim `n`.
The bet multiplies that money by `g n`, and pays out on day `τ n`. -/
def purse (τ : ℕ → ℕ) (s g : ℕ → ℚ) : ℕ → ℚ
  | 0 => 1
  | n + 1 => (1 - s n) * purse τ s g n +
      ∑ i : Fin (n + 1), if τ i = n + 1 then s i * purse τ s g i * g i else 0

/-- Everything the bettor owns before day `n`, if the open bets turn out as `g` says. -/
def wealth (τ : ℕ → ℕ) (s g : ℕ → ℚ) (n : ℕ) : ℚ :=
  purse τ s g n + ∑ i ∈ range n, if n < τ i then s i * purse τ s g i * g i else 0

section Purse

variable {τ : ℕ → ℕ} {s : ℕ → ℚ}

theorem purse_succ (g : ℕ → ℚ) (n : ℕ) : purse τ s g (n + 1) = (1 - s n) * purse τ s g n +
    ∑ i ∈ range (n + 1), if τ i = n + 1 then s i * purse τ s g i * g i else 0 := by
  rw [purse, ← Fin.sum_univ_eq_sum_range
    fun i => if τ i = n + 1 then s i * purse τ s g i * g i else 0]

/-- The books balance: what is owned is what was won so far. The open bets may be valued by any
`v` that agrees with the settled ones. -/
theorem wealth_eq (late : ∀ i, i < τ i) (g v : ℕ → ℚ) (n : ℕ) (same : ∀ i, τ i ≤ n → v i = g i) :
    purse τ s g n + (∑ i ∈ range n, if n < τ i then s i * purse τ s g i * v i else 0) =
      1 + ∑ i ∈ range n, s i * purse τ s g i * (v i - 1) := by
  induction n with
  | zero => simp [purse]
  | succ n ih =>
    have ih := ih fun i h => same i (h.trans n.le_succ)
    have merge : (∑ i ∈ range (n + 1), if τ i = n + 1 then s i * purse τ s g i * g i else 0) +
        (∑ i ∈ range (n + 1), if n + 1 < τ i then s i * purse τ s g i * v i else 0) =
          ∑ i ∈ range (n + 1), if n < τ i then s i * purse τ s g i * v i else 0 := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rcases lt_trichotomy (τ i) (n + 1) with h | h | h
      · simp [h.ne, not_lt.mpr h.le, not_lt.mpr (Nat.lt_succ_iff.mp h)]
      · simp [h, same i h.le]
      · simp [h.ne', h, n.lt_succ_self.trans h]
    rw [purse_succ, add_assoc, merge, sum_range_succ, sum_range_succ, ite_eq_left (late n)]
    linarith

theorem wealth_eq_one_add (late : ∀ i, i < τ i) (g : ℕ → ℚ) (n : ℕ) :
    wealth τ s g n = 1 + ∑ i ∈ range n, s i * purse τ s g i * (g i - 1) :=
  wealth_eq late g g n fun _ _ => rfl

/-- `g` lies below the geometric mean of `a` and `b`. -/
def Between (a b g : ℚ) : Prop := 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ g ∧ g ^ 2 ≤ a * b

theorem Between.add {a b g a' b' g' : ℚ} (h : Between a b g) (h' : Between a' b' g') :
    Between (a + a') (b + b') (g + g') := by
  obtain ⟨a0, b0, g0, k⟩ := h
  obtain ⟨a0', b0', g0', k'⟩ := h'
  refine ⟨by positivity, by positivity, by positivity, ?_⟩
  have cross : 2 * (g * g') ≤ a * b' + a' * b := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    have := mul_le_mul k k' (sq_nonneg _) (by positivity)
    nlinarith [sq_nonneg (a * b' - a' * b)]
  nlinarith

theorem Between.mul {a b g a' b' g' : ℚ} (h : Between a b g) (h' : Between a' b' g') :
    Between (a * a') (b * b') (g * g') := by
  obtain ⟨a0, b0, g0, k⟩ := h
  obtain ⟨a0', b0', g0', k'⟩ := h'
  refine ⟨by positivity, by positivity, by positivity, ?_⟩
  have := mul_le_mul k k' (sq_nonneg _) (by positivity)
  nlinarith

theorem Between.self {a : ℚ} (h : 0 ≤ a) : Between a a a := ⟨h, h, h, (sq a).le⟩

theorem Between.sum {S : Finset ℕ} {a b g : ℕ → ℚ} (h : ∀ i ∈ S, Between (a i) (b i) (g i)) :
    Between (∑ i ∈ S, a i) (∑ i ∈ S, b i) (∑ i ∈ S, g i) := by
  induction S using Finset.cons_induction with
  | empty => simpa using Between.self le_rfl
  | cons i S hi ih =>
    simp only [sum_cons]
    exact (h i (mem_cons_self i S)).add (ih fun j hj => h j (mem_cons_of_mem hj))

theorem Between.ite {p : Prop} [Decidable p] {a b g : ℚ} (h : Between a b g) :
    Between (if p then a else 0) (if p then b else 0) (if p then g else 0) := by
  split
  · exact h
  · exact Between.self le_rfl

variable {a b g : ℕ → ℚ}

theorem purse_between (share : ∀ n, 0 ≤ s n ∧ s n ≤ 1) (h : ∀ n, Between (a n) (b n) (g n))
    (n : ℕ) : Between (purse τ s a n) (purse τ s b n) (purse τ s g n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simpa [purse] using Between.self zero_le_one
    | succ n =>
      simp only [purse_succ]
      refine ((Between.self (sub_nonneg.mpr (share n).2)).mul (ih n n.lt_succ_self)).add
        (Between.sum fun i hi => Between.ite ?_)
      exact ((Between.self (share i).1).mul (ih i (mem_range.mp hi))).mul (h i)

/-- The wealth of two bettors multiplies to at least the square of a third. -/
theorem wealth_between (share : ∀ n, 0 ≤ s n ∧ s n ≤ 1) (h : ∀ n, Between (a n) (b n) (g n))
    (n : ℕ) : Between (wealth τ s a n) (wealth τ s b n) (wealth τ s g n) :=
  (purse_between share h n).add (Between.sum fun i _ =>
    Between.ite (((Between.self (share i).1).mul (purse_between share h i)).mul (h i)))

theorem purse_nonneg (share : ∀ n, 0 ≤ s n ∧ s n ≤ 1) (h : ∀ n, 0 ≤ g n) (n : ℕ) :
    0 ≤ purse τ s g n :=
  (purse_between (b := g) (g := g) share (fun n => Between.self (h n)) n).1

/-- If two bettors stay bounded, so does the third. -/
theorem wealth_bounded (late : ∀ i, i < τ i) (share : ∀ n, 0 ≤ s n ∧ s n ≤ 1)
    (h : ∀ n, Between (a n) (b n) (g n)) (up : ∀ n, 1 ≤ g n) {A B : ℚ}
    (hA : ∀ n, wealth τ s a n ≤ A) (hB : ∀ n, wealth τ s b n ≤ B) (n : ℕ) :
    1 ≤ wealth τ s g n ∧ wealth τ s g n ≤ A * B := by
  have one : 1 ≤ wealth τ s g n := by
    rw [wealth_eq_one_add late]
    have := sum_nonneg fun i (_ : i ∈ range n) => mul_nonneg
      (mul_nonneg (share i).1 (purse_nonneg (τ := τ) share (fun n => (h n).2.2.1) i))
      (sub_nonneg.mpr (up i))
    linarith
  obtain ⟨a0, b0, -, k⟩ := wealth_between (τ := τ) share h n
  refine ⟨one, ?_⟩
  have := mul_le_mul (hA n) (hB n) b0 (a0.trans (hA n))
  nlinarith

/-- A steady gain cannot repeat without bound. Money put on slow claims comes back in the end, so
at some point it is free again when the next good bet comes. -/
theorem finitely_often (late : ∀ i, i < τ i) (share : ∀ n, 0 ≤ s n ∧ s n ≤ 1)
    (up : ∀ n, 1 ≤ g n) (cap : ∀ n, g n ≤ 2) {k : ℚ} (hk : 0 < k)
    (gain : ∀ n, 0 < s n → 1 + k ≤ g n) {M : ℚ} (hM : ∀ n, wealth τ s g n ≤ M) :
    ∀ᶠ n in atTop, s n ≠ 1 := by
  have F0 := purse_nonneg (τ := τ) share (fun n => zero_le_one.trans (up n))
  have u0 (i) : 0 ≤ s i * purse τ s g i := mul_nonneg (share i).1 (F0 i)
  have total (N) : ∑ i ∈ range N, s i * purse τ s g i ≤ (M - 1) / k := by
    rw [le_div_iff₀ hk, sum_mul]
    have := hM N
    rw [wealth_eq_one_add late] at this
    refine le_trans (sum_le_sum fun i _ => ?_) (by linarith : _ ≤ M - 1)
    rcases (share i).1.eq_or_lt with h | h
    · simp [← h]
    · exact mul_le_mul_of_nonneg_left (by linarith [gain i h]) (u0 i)
  obtain ⟨N, hN⟩ := tail_small total (δ := 1 / 8) (by norm_num)
  have rest {n} (h : N ≤ n) : ∑ i ∈ Ico N n, s i * purse τ s g i ≤ 1 / 8 := by
    have := sum_range_add_sum_Ico (fun i => s i * purse τ s g i) h
    linarith [hN n h]
  filter_upwards [eventually_ge_atTop (N + ∑ i ∈ range N, τ i)] with n hn one
  have hNn : N ≤ n := by omega
  -- All bets before day `N` are settled, and later bets are small, so most money is free.
  have open_le : (∑ i ∈ range n, if n < τ i then s i * purse τ s g i * g i else 0) ≤ 1 / 4 := by
    rw [← sum_range_add_sum_Ico _ hNn, sum_eq_zero fun i hi => ?_, zero_add]
    · calc _ ≤ ∑ i ∈ Ico N n, s i * purse τ s g i * 2 := by
            refine sum_le_sum fun i _ => ?_
            split
            · exact mul_le_mul_of_nonneg_left (cap i) (u0 i)
            · exact mul_nonneg (u0 i) zero_le_two
        _ ≤ 1 / 4 := by rw [← sum_mul]; linarith [rest hNn]
    · have := single_le_sum (f := τ) (fun _ _ => Nat.zero_le _) hi
      rw [ite_eq_right (by omega)]
  have w1 : 1 ≤ wealth τ s g n := by
    rw [wealth_eq_one_add late]
    have := sum_nonneg fun i (_ : i ∈ range n) => mul_nonneg (u0 i) (sub_nonneg.mpr (up i))
    linarith
  have free : 3 / 4 ≤ purse τ s g n := by
    unfold wealth at w1
    linarith
  have last := single_le_sum (f := fun i => s i * purse τ s g i) (fun i _ => u0 i)
    (mem_Ico.mpr ⟨hNn, n.lt_succ_self⟩)
  have := rest (hNn.trans n.le_succ)
  simp only [one, one_mul] at last
  linarith

end Purse

/-! ### The two bettors -/

section Bettor

/-- The bet's payoff per unit staked, for a trader paying `m`, seeing the other price `o`, when
the answer is `y`. -/
def factor (m o y : ℚ) : ℚ := 1 + 1 / 2 * (o - m) * (y - m)

theorem factor_nonneg {m o y : ℚ} (hm : 0 ≤ m ∧ m ≤ 1) (ho : 0 ≤ o ∧ o ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1) :
    0 ≤ factor m o y := by
  have : |(o - m) * (y - m)| ≤ 1 := by
    rw [abs_mul]
    have a : |o - m| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have b : |y - m| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    exact (mul_le_of_le_one_left (abs_nonneg _) a).trans b
  unfold factor
  linarith [(abs_le.mp this).1]

/-- **Together they gain.** Whatever the answer, the two factors multiply to more than one, by an
amount fixed by the squared difference of the prices. -/
theorem factor_between {p q y : ℚ} (hp : 0 ≤ p ∧ p ≤ 1) (hq : 0 ≤ q ∧ q ≤ 1)
    (hy : y = 0 ∨ y = 1) :
    Between (factor p q y) (factor q p y) (1 + (p - q) ^ 2 / 9) := by
  have y01 : 0 ≤ y ∧ y ≤ 1 := by rcases hy with rfl | rfl <;> norm_num
  refine ⟨factor_nonneg hp hq y01, factor_nonneg hq hp y01, by positivity, ?_⟩
  have d1 : (p - q) ^ 2 ≤ 1 := by
    rw [sq_le_one_iff_abs_le_one]; exact abs_le.mpr ⟨by linarith, by linarith⟩
  have cross : (y - p) * (y - q) ≤ 1 := by
    rcases hy with rfl | rfl <;> nlinarith
  have := mul_nonneg (sq_nonneg (p - q)) (sub_nonneg.mpr cross)
  have := mul_nonneg (sq_nonneg (p - q)) (sub_nonneg.mpr d1)
  unfold factor
  nlinarith

variable (c : ℕ → Φ) (τ : ℕ → ℕ) (y : ℕ → ℚ) (s : ℕ → ExpressibleFeature (Φ ⊕ Φ) ℚ)
  (me other : Φ → Φ ⊕ Φ)

/-- The payoff of the bet on day `n` as a function of the prices. -/
def factorF (n : ℕ) : ExpressibleFeature (Φ ⊕ Φ) ℚ :=
  .add (.const 1) (.mul
    (.mul (.const (1 / 2)) (.sub (.price n (other (c n))) (.price n (me (c n)))))
    (.sub (.const (y n)) (.price n (me (c n)))))

/-- The bettor's free money as a function of the prices. -/
def purseF : ℕ → ExpressibleFeature (Φ ⊕ Φ) ℚ
  | 0 => .const 1
  | n + 1 => .add (.mul (.sub (.const 1) (s n)) (purseF n))
    (.sumList (List.ofFn fun i : Fin (n + 1) =>
      if τ i = n + 1 then .mul (.mul (s i) (purseF i)) (factorF c y me other i) else .const 0))

/-- The order of day `n`: move toward the other market's price, in proportion to the free money. -/
def orderF (n : ℕ) : ExpressibleFeature (Φ ⊕ Φ) ℚ :=
  .mul (.mul (s n) (purseF c τ y s me other n))
    (.mul (.const (1 / 2)) (.sub (.price n (other (c n))) (.price n (me (c n)))))

theorem factorF_rank (n : ℕ) : (factorF c y me other n).rank ≤ n := by
  simp [factorF, ExpressibleFeature.rank]

variable {s}

theorem purseF_rank (hs : ∀ n, (s n).rank ≤ n) (n : ℕ) : (purseF c τ y s me other n).rank ≤ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simp [purseF, ExpressibleFeature.rank]
    | succ n =>
      rw [purseF]
      simp only [ExpressibleFeature.rank, ExpressibleFeature.rank_sub, max_le_iff]
      refine ⟨⟨⟨Nat.zero_le _, (hs n).trans n.le_succ⟩, (ih n n.lt_succ_self).trans n.le_succ⟩,
        ExpressibleFeature.rank_sumList_le _ fun f hf => ?_⟩
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hf
      have hi := i.2.le
      split
      · simp only [ExpressibleFeature.rank, max_le_iff]
        exact ⟨⟨(hs i).trans hi, (ih i i.2).trans hi⟩, (factorF_rank c y me other i).trans hi⟩
      · simp [ExpressibleFeature.rank]

theorem orderF_rank (hs : ∀ n, (s n).rank ≤ n) (n : ℕ) : (orderF c τ y s me other n).rank ≤ n := by
  simp [orderF, ExpressibleFeature.rank, hs n, purseF_rank c τ y me other hs n]

/-- A trader who works in one market only, and reads both. -/
def bettor (hs : ∀ n, (s n).rank ≤ n) : ExprStrategy (Φ ⊕ Φ) ℚ :=
  single (fun n => me (c n)) (orderF c τ y s me other) (orderF_rank c τ y me other hs)

variable (s) in
theorem purseF_congr {τ' : ℕ → ℕ} {y' : ℕ → ℚ} (n : ℕ)
    (same : ∀ i, τ i ≤ n ∨ τ' i ≤ n → τ i = τ' i ∧ y i = y' i) :
    purseF c τ y s me other n = purseF c τ' y' s me other n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simp [purseF]
    | succ n =>
      have earlier (k) (hk : k < n + 1) := ih k hk fun i h =>
        same i (h.imp (·.trans hk.le) (·.trans hk.le))
      rw [purseF, purseF, earlier n n.lt_succ_self]
      congr 3
      funext i
      by_cases h : τ i = n + 1
      · obtain ⟨t, a⟩ := same i (.inl h.le)
        rw [ite_eq_left h, ite_eq_left (t ▸ h), earlier i i.2]
        simp only [factorF, a]
      · have h' : τ' i ≠ n + 1 := fun e => h ((same i (.inr e.le)).1.trans e)
        rw [ite_eq_right h, ite_eq_right h']

/-- **The bettors know nothing in advance.** The order of day `n` depends on settlement days and
answers only for the claims already settled. -/
theorem bettor_honest (hs : ∀ n, (s n).rank ≤ n) {τ' : ℕ → ℕ} {y' : ℕ → ℚ} (n : ℕ)
    (same : ∀ i, τ i ≤ n ∨ τ' i ≤ n → τ i = τ' i ∧ y i = y' i) :
    (bettor c τ y me other hs).day n = (bettor c τ' y' me other hs).day n := by
  simp only [bettor, single, orderF, purseF_congr c τ y s me other n same]

variable (P : Market (Φ ⊕ Φ) ℚ)

/-- The factor at the actual prices. -/
def factorAt (n : ℕ) : ℚ := factor (P n (me (c n))) (P n (other (c n))) (y n)

theorem purseF_eval (n : ℕ) : (purseF c τ y s me other n).eval P =
    purse τ (fun n => (s n).eval P) (factorAt c y me other P) n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simp [purseF, purse, ExpressibleFeature.eval]
    | succ n =>
      rw [purseF, purse]
      simp only [ExpressibleFeature.eval, ExpressibleFeature.eval_sub, ih n n.lt_succ_self,
        ExpressibleFeature.eval_sumList, List.map_ofFn, List.sum_ofFn, Function.comp]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      split
      · simp only [ExpressibleFeature.eval, ih i i.2]
        congr 1
        simp [factorF, factorAt, factor, ExpressibleFeature.eval]
      · rfl

end Bettor

/-- The claims `c n` settle: the world is `ω`, and by day `τ n` every world still possible gives
`c n` the answer it has in `ω`. The day may be arbitrarily late. -/
structure Settles (W : WorldStream World) (holds : World → Set Φ) (c : ℕ → Φ) (τ : ℕ → ℕ)
    (ω : World) : Prop where
  live : ∀ n, ω ∈ W.atDay n
  late : ∀ n, n < τ n
  settled : ∀ n, ∀ w ∈ W.atDay (τ n), truth holds w (c n) = truth holds ω (c n)

/-- A bettor in one market never goes into debt, so its wealth stays bounded if it is resisted. -/
theorem bettor_bounded {c : ℕ → Φ} {τ : ℕ → ℕ} {ω : World} (set : Settles W holds c τ ω)
    {s : ℕ → ExpressibleFeature (Φ ⊕ Φ) ℚ} (hs : ∀ n, (s n).rank ≤ n) {me other : Φ → Φ ⊕ Φ}
    (hme : ∀ w φ, truth (pair holds) w (me φ) = truth holds w φ) {P : Market (Φ ⊕ Φ) ℚ}
    (u : Unit01 P) (share : ∀ n, 0 ≤ (s n).eval P ∧ (s n).eval P ≤ 1)
    (r : Resists W (pair holds) P (bettor c τ (fun n => truth holds ω (c n)) me other hs)) :
    ∃ B, ∀ n, wealth τ (fun n => (s n).eval P)
      (factorAt c (fun n => truth holds ω (c n)) me other P) n ≤ B := by
  set y : ℕ → ℚ := fun n => truth holds ω (c n)
  set g := factorAt c y me other P
  set S : ℕ → ℚ := fun n => (s n).eval P
  have pos (w : World) (n) : 0 ≤ factorAt c (fun n => truth holds w (c n)) me other P n :=
    factor_nonneg (u n _) (u n _) (pays_mem _ _)
  have F0 := purse_nonneg (τ := τ) share (pos ω)
  have profit (w : World) (N : ℕ) : worldProfit P (truth (pair holds))
      ((bettor c τ y me other hs).toTrader P) w N = ∑ n ∈ range (N + 1),
        S n * purse τ S g n * (factorAt c (fun n => truth holds w (c n)) me other P n - 1) := by
    rw [bettor, profit_single]
    refine sum_congr rfl fun n _ => ?_
    simp only [orderF, ExpressibleFeature.eval, ExpressibleFeature.eval_sub, purseF_eval, hme,
      factorAt, factor, S, g]
    ring
  by_contra! big
  refine r ⟨⟨1, fun N w hw => ?_⟩, fun M => ?_⟩
  · have bal := wealth_eq (s := S) set.late g (factorAt c (fun n => truth holds w (c n)) me other P)
      N fun i hi => by simp only [g, factorAt, y, set.settled i w (W.anti hi hw)]
    have opens : 0 ≤ ∑ i ∈ range N, if N < τ i then
        S i * purse τ S g i * factorAt c (fun n => truth holds w (c n)) me other P i else 0 :=
      sum_nonneg fun i _ => by
        split
        · exact mul_nonneg (mul_nonneg (share i).1 (F0 i)) (pos w i)
        · exact le_rfl
    rw [profit, sum_range_succ]
    have a := mul_nonneg (mul_nonneg (share N).1 (F0 N)) (pos w N)
    have b := mul_nonneg (sub_nonneg.mpr (share N).2) (F0 N)
    have e : S N * purse τ S g N * (factorAt c (fun n => truth holds w (c n)) me other P N - 1) =
        S N * purse τ S g N * factorAt c (fun n => truth holds w (c n)) me other P N +
          (1 - S N) * purse τ S g N - purse τ S g N := by ring
    rw [e]
    linarith
  · obtain ⟨n, hn⟩ := big (max (M + 1) 1)
    have hn' := (le_max_left _ _).trans_lt hn
    have hn1 := (le_max_right _ _).trans_lt hn
    rw [wealth_eq_one_add set.late] at hn' hn1
    cases n with
    | zero => simp at hn1
    | succ n =>
      refine ⟨n, ω, set.live n, ?_⟩
      rw [profit]
      linarith

/-- The two bettors, one in each market. -/
def Watched (W : WorldStream World) (holds : World → Set Φ) (c : ℕ → Φ) (τ : ℕ → ℕ) (ω : World)
    {s : ℕ → ExpressibleFeature (Φ ⊕ Φ) ℚ} (hs : ∀ n, (s n).rank ≤ n) (P : Market (Φ ⊕ Φ) ℚ) :
    Prop :=
  Resists W (pair holds) P (bettor c τ (fun n => truth holds ω (c n)) .inl .inr hs) ∧
    Resists W (pair holds) P (bettor c τ (fun n => truth holds ω (c n)) .inr .inl hs)

theorem watched_bounded {c : ℕ → Φ} {τ : ℕ → ℕ} {ω : World} (set : Settles W holds c τ ω)
    {s : ℕ → ExpressibleFeature (Φ ⊕ Φ) ℚ} (hs : ∀ n, (s n).rank ≤ n) {P : Market (Φ ⊕ Φ) ℚ}
    (u : Unit01 P) (share : ∀ n, 0 ≤ (s n).eval P ∧ (s n).eval P ≤ 1)
    (r : Watched W holds c τ ω hs P) :
    ∃ B, ∀ n, 1 ≤ wealth τ (fun n => (s n).eval P) (fun n => 1 + gap P c n ^ 2 / 9) n ∧
      wealth τ (fun n => (s n).eval P) (fun n => 1 + gap P c n ^ 2 / 9) n ≤ B := by
  obtain ⟨A, hA⟩ := bettor_bounded set hs (truth_inl holds) u share r.1
  obtain ⟨B, hB⟩ := bettor_bounded set hs (truth_inr holds) u share r.2
  refine ⟨A * B, wealth_bounded set.late share (fun n => ?_) (fun n => ?_) hA hB⟩
  · refine factor_between (u n _) (u n _) ?_
    change truth holds ω (c n) = 0 ∨ truth holds ω (c n) = 1
    unfold truth pays; split <;> simp
  · linarith [sq_nonneg (gap P c n)]

/-- **Prompt answers.** If each claim settles by the next day, then the squared differences
have a finite total. The two traders stake everything each day. -/
theorem prompt_agreement {c : ℕ → Φ} {ω : World} (set : Settles W holds c (· + 1) ω)
    {P : Market (Φ ⊕ Φ) ℚ} (u : Unit01 P)
    (r : Watched W holds c (· + 1) ω (s := fun _ => .const 1) (fun _ => Nat.zero_le _) P) :
    ∃ B, ∀ N, ∑ n ∈ range N, gap P c n ^ 2 ≤ B := by
  obtain ⟨B, hB⟩ := watched_bounded set _ u (fun _ => by simp [ExpressibleFeature.eval]) r
  refine ⟨9 * (B - 1), fun N => ?_⟩
  simp only [ExpressibleFeature.eval] at hB
  have free (n) : 1 ≤ purse (· + 1) (fun _ => 1) (fun n => 1 + gap P c n ^ 2 / 9) n := by
    have := (hB n).1
    rwa [wealth, sum_eq_zero fun i hi => ?_, add_zero] at this
    have := mem_range.mp hi
    exact ite_eq_right (by omega)
  have := (hB N).2
  rw [wealth_eq_one_add set.late] at this
  have le : ∑ n ∈ range N, gap P c n ^ 2 / 9 ≤ ∑ n ∈ range N, 1 *
      purse (· + 1) (fun _ => 1) (fun n => 1 + gap P c n ^ 2 / 9) n *
        (1 + gap P c n ^ 2 / 9 - 1) := sum_le_sum fun n _ => by
    have := mul_le_mul_of_nonneg_right (free n) (show 0 ≤ gap P c n ^ 2 / 9 by positivity)
    linarith
  rw [← sum_div] at le
  linarith

/-- The share to stake: nothing when the prices differ by at most `e / 2`, everything from `e`. -/
def stake (e : ℚ) (c : ℕ → Φ) (n : ℕ) : ExpressibleFeature (Φ ⊕ Φ) ℚ :=
  .max (.const 0) (.min (.const 1) (.add (.mul (.const (2 / e))
    (.max (.sub (.price n (.inl (c n))) (.price n (.inr (c n))))
      (.sub (.price n (.inr (c n))) (.price n (.inl (c n)))))) (.const (-1))))

theorem stake_rank (e : ℚ) (c : ℕ → Φ) (n : ℕ) : (stake e c n).rank ≤ n := by
  simp [stake, ExpressibleFeature.rank]

theorem stake_eval (e : ℚ) (c : ℕ → Φ) (P : Market (Φ ⊕ Φ) ℚ) (n : ℕ) :
    (stake e c n).eval P = max 0 (min 1 (2 / e * |gap P c n| + -1)) := by
  simp only [stake, ExpressibleFeature.eval, ExpressibleFeature.eval_min,
    ExpressibleFeature.eval_sub, gap]
  rw [← neg_sub (P n (.inl (c n))) (P n (.inr (c n))), ← abs_eq_max_neg]

/-- **Late answers.** If every claim settles some day, however late, the two prices meet. More
exactly, they differ by `e` or more on finitely many days. -/
theorem late_agreement {c : ℕ → Φ} {τ : ℕ → ℕ} {ω : World} (set : Settles W holds c τ ω)
    {e : ℚ} (he : 0 < e) {P : Market (Φ ⊕ Φ) ℚ} (u : Unit01 P)
    (r : Watched W holds c τ ω (stake_rank e c) P) :
    ∀ᶠ n in atTop, |gap P c n| < e := by
  have share (n) : 0 ≤ (stake e c n).eval P ∧ (stake e c n).eval P ≤ 1 := by
    rw [stake_eval]
    exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  obtain ⟨B, hB⟩ := watched_bounded set _ u share r
  have small (n) : gap P c n ^ 2 ≤ 1 := by
    rw [sq_le_one_iff_abs_le_one]
    unfold gap
    exact abs_le.mpr ⟨by linarith [(u n (.inl (c n))).1, (u n (.inr (c n))).2],
      by linarith [(u n (.inl (c n))).2, (u n (.inr (c n))).1]⟩
  have := finitely_often set.late share (fun n => by linarith [sq_nonneg (gap P c n)])
    (fun n => by linarith [small n]) (k := (e / 2) ^ 2 / 9) (by positivity) (fun n pos => ?_)
    fun n => (hB n).2
  · filter_upwards [this] with n hn
    by_contra! big
    refine hn ?_
    have : 2 ≤ 2 / e * |gap P c n| := by
      rw [div_mul_eq_mul_div, le_div_iff₀ he]; linarith
    rw [stake_eval, min_eq_left (by linarith), max_eq_right zero_le_one]
  · rw [stake_eval] at pos
    have a := (lt_max_iff.mp pos).resolve_left (lt_irrefl _)
    have a := (lt_min_iff.mp a).2
    have : e / 2 < |gap P c n| := by
      have b : 1 < 2 * |gap P c n| / e := by rw [← div_mul_eq_mul_div]; linarith
      linarith [(lt_div_iff₀ he).mp b]
    have := pow_le_pow_left₀ (by positivity) this.le 2
    rw [sq_abs] at this
    linarith

/-! ### In terms of what is forced -/

/-- The strategies that trade in one of the two markets only. They may read both. -/
def OneMarket : Set (ExprStrategy (Φ ⊕ Φ) ℚ) :=
  {S | (∀ n, ∀ o ∈ (S.day n).orders, o.1.isLeft) ∨ ∀ n, ∀ o ∈ (S.day n).orders, o.1.isRight}

/-- **Agreement on what settles is forced**, already by traders who each work in one market. -/
theorem agreement_forced {c : ℕ → Φ} {τ : ℕ → ℕ} {ω : World} (set : Settles W holds c τ ω) :
    {P | Tendsto (gap P c) atTop (nhds 0)} ∈ forcedBy OneMarket W (pair holds) := by
  have each (k : ℕ) : {P | ∀ᶠ n in atTop, |gap P c n| < 1 / (k + 1)} ∈
      forcedBy OneMarket W (pair holds) := by
    have he : (0 : ℚ) < 1 / (k + 1) := by positivity
    filter_upwards [unit_mem,
      mem_forcedBy (A := {P | Resists W (pair holds) P (bettor c τ (fun n => truth holds ω (c n))
        .inl .inr (stake_rank (1 / (k + 1)) c))}) _ (.inl fun n o ho => by
          rw [List.mem_singleton.mp ho]; rfl) fun P _ r => r,
      mem_forcedBy (A := {P | Resists W (pair holds) P (bettor c τ (fun n => truth holds ω (c n))
        .inr .inl (stake_rank (1 / (k + 1)) c))}) _ (.inr fun n o ho => by
          rw [List.mem_singleton.mp ho]; rfl) fun P _ r => r] with P u l r
    exact late_agreement set he u ⟨l, r⟩
  filter_upwards [eventually_countable_forall.mpr each] with P h
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  filter_upwards [h k] with n hn
  rw [Rat.dist_eq, Rat.cast_zero, sub_zero, ← Rat.cast_abs]
  have : ((|gap P c n| : ℚ) : ℝ) < ((1 / (k + 1) : ℚ) : ℝ) := Rat.cast_lt.mpr hn
  push_cast at this
  exact this.trans hk

/-- **Arbitrage forces agreement on everything**, settled or not. -/
theorem arbitrage_forced (live : ∀ n, (W.atDay n).Nonempty) (c : ℕ → Φ) :
    {P | ∃ B, ∀ N, ∑ n ∈ range N, gap P c n ^ 2 ≤ B} ∈ forced W (pair holds) :=
  mem_forcedBy (arbitrageur c) trivial fun _ _ r => arbitrage live c r

/-! ### A question that never settles -/

/-- One claim, true in one of two worlds. Neither world is ever ruled out. -/
def open' : WorldStream Bool := .const Set.univ

/-- The claim holds in the world `true`. -/
def heads (w : Bool) : Set Unit := {_u | w = true}

/-- One market says `a` forever, and the other says `b`. -/
def stubborn (a b : ℚ) : Market (Unit ⊕ Unit) ℚ := fun _ => Sum.elim (fun _ => a) fun _ => b

/-- **Two views that nothing can move.** On a claim that never settles, one market may
say `a` forever and the other `b`, for any values strictly between zero and one. They resist every
trader who works in one of them, even with full sight of the other. -/
theorem never_settled {a b : ℚ} (ha : 0 < a ∧ a < 1) (hb : 0 < b ∧ b < 1)
    (S : ExprStrategy (Unit ⊕ Unit) ℚ) (one : S ∈ OneMarket) :
    Resists open' (pair heads) (stubborn a b) S := by
  -- All trades happen at one price, so gains in one world are losses in the other.
  obtain ⟨p, hp, x, hx⟩ : ∃ p : ℚ, (0 < p ∧ p < 1) ∧ ∃ x : ℕ → ℚ, ∀ w N,
      worldProfit (stubborn a b) (truth (pair heads)) (S.toTrader (stubborn a b)) w N =
        x N * ((if w then 1 else 0) - p) := by
    have list (l : List ((Unit ⊕ Unit) × ExpressibleFeature (Unit ⊕ Unit) ℚ)) (p : ℚ)
        (h : ∀ o ∈ l, ∀ n, stubborn a b n o.1 = p) (n : ℕ) (w : Bool) :
        portfolioProfit (stubborn a b) (truth (pair heads))
          ((⟨l⟩ : DayStrategy _ ℚ).toPortfolio (stubborn a b)) w n =
          (l.map fun o => o.2.eval (stubborn a b)).sum * ((if w then 1 else 0) - p) := by
      induction l with
      | nil => simp [DayStrategy.toPortfolio]
      | cons o l ih =>
        have t : truth (pair heads) w o.1 = if w then 1 else 0 := by
          rcases o with ⟨_ | _, _⟩ <;> cases w <;> simp [truth, pays, pair, heads]
        have ih := ih fun o ho => h o (List.mem_cons_of_mem _ ho)
        simp only [DayStrategy.toPortfolio] at ih
        simp only [DayStrategy.toPortfolio, List.foldr_cons, portfolioProfit_add, ih,
          portfolioProfit_single, h o List.mem_cons_self n, t, List.map_cons, List.sum_cons]
        ring
    have all (p : ℚ) (h : ∀ n, ∀ o ∈ (S.day n).orders, ∀ m, stubborn a b m o.1 = p) :
        ∃ x : ℕ → ℚ, ∀ w N, worldProfit (stubborn a b) (truth (pair heads))
          (S.toTrader (stubborn a b)) w N = x N * ((if w then 1 else 0) - p) :=
      ⟨fun N => ∑ n ∈ range (N + 1), ((S.day n).orders.map fun o => o.2.eval (stubborn a b)).sum,
        fun w N => by rw [sum_mul]; exact sum_congr rfl fun n _ => list _ p (h n) n w⟩
    rcases one with h | h
    · exact ⟨a, ha, all a fun n o ho m => by
        have := h n o ho
        rcases o with ⟨_ | _, _⟩ <;> simp_all [stubborn]⟩
    · exact ⟨b, hb, all b fun n o ho m => by
        have := h n o ho
        rcases o with ⟨_ | _, _⟩ <;> simp_all [stubborn]⟩
  rintro ⟨⟨B, low⟩, high⟩
  have up (N) : -B ≤ x N * (1 - p) := by simpa [hx] using low N true trivial
  have dn (N) : -B ≤ x N * (0 - p) := by simpa [hx] using low N false trivial
  obtain ⟨N, w, -, h⟩ := high (|B| / p + |B| / (1 - p))
  have q0 : 0 < 1 - p := by linarith [hp.2]
  have le1 : x N ≤ |B| / p := by
    rw [le_div_iff₀ hp.1]; linarith [dn N, le_abs_self B]
  have le2 : -x N ≤ |B| / (1 - p) := by
    rw [le_div_iff₀ q0]; linarith [up N, le_abs_self B]
  have p1 : 0 ≤ |B| / p := div_nonneg (abs_nonneg _) hp.1.le
  have p2 : 0 ≤ |B| / (1 - p) := div_nonneg (abs_nonneg _) q0.le
  rw [hx] at h
  cases w
  · simp only [Bool.false_eq_true, ite_false] at h
    nlinarith [hp.1, hp.2]
  · simp only [ite_true] at h
    nlinarith [hp.1, hp.2]

/-- So on such a claim no agreement is forced by traders who each work in one market. -/
theorem disagreement_allowed :
    {P : Market (Unit ⊕ Unit) ℚ | Tendsto (gap P fun _ => ()) atTop (nhds 0)} ∉
      forcedBy OneMarket open' (pair heads) := by
  rintro ⟨S, h⟩
  have := h (stubborn (1 / 3) (2 / 3))
    (fun _ φ => by rcases φ with _ | _ <;> norm_num [stubborn])
    fun i hi => never_settled (by norm_num) (by norm_num) (S i) hi
  have e : gap (stubborn (1 / 3) (2 / 3)) (fun _ => ()) = fun _ => (-1 / 3 : ℚ) := by
    funext n; norm_num [gap, stubborn]
  rw [Set.mem_ofPred_eq, e] at this
  have := tendsto_nhds_unique this tendsto_const_nhds
  norm_num at this

/-! ### Why honesty matters -/

/-- A trader who knows each answer `y n` in advance and always bets one unit on it. -/
def tipster (c : ℕ → Φ) (y : ℕ → ℚ) : ExprStrategy Φ ℚ :=
  single c (fun n => .const (2 * y n - 1)) fun _ => Nat.zero_le _

theorem profit_tipster (c : ℕ → Φ) (y : ℕ → ℚ) (P : Market Φ ℚ) (w : World) (N : ℕ) :
    worldProfit P (truth holds) ((tipster c y).toTrader P) w N =
      ∑ n ∈ range (N + 1), (2 * y n - 1) * (truth holds w (c n) - P n (c n)) :=
  profit_single P w N

/-- **A trader who knows the answers forces the prices to know them too.** For each fixed truth
there is such a trader, so on promptly settled claims "forced by some countable family" already
includes foresight. The agreement results above do not rest on this. -/
theorem foreknowledge {c : ℕ → Φ} {ω : World} (set : Settles W holds c (· + 1) ω)
    {P : Market Φ ℚ} (u : Unit01 P)
    (r : Resists W holds P (tipster c fun n => truth holds ω (c n))) :
    ∃ B, ∀ N, ∑ n ∈ range N, |truth holds ω (c n) - P n (c n)| ≤ B := by
  have win (n) : (2 * truth holds ω (c n) - 1) * (truth holds ω (c n) - P n (c n)) =
      |truth holds ω (c n) - P n (c n)| := by
    have := u n (c n)
    unfold truth pays
    split
    · rw [abs_of_nonneg (by linarith)]; ring
    · rw [abs_of_nonpos (by linarith)]; ring
  by_contra! big
  refine r ⟨⟨1, fun N w hw => ?_⟩, fun M => ?_⟩
  · rw [profit_tipster, sum_range_succ]
    have past : 0 ≤ ∑ n ∈ range N, (2 * truth holds ω (c n) - 1) *
        (truth holds w (c n) - P n (c n)) := sum_nonneg fun n hn => by
      rw [set.settled n w (W.anti (mem_range.mp hn) hw), win]
      exact abs_nonneg _
    have now : -1 ≤ (2 * truth holds ω (c N) - 1) * (truth holds w (c N) - P N (c N)) := by
      have := u N (c N)
      have := pays_mem (holds w) (c N)
      have h : truth holds ω (c N) = 0 ∨ truth holds ω (c N) = 1 := by
        unfold truth pays; split <;> simp
      rcases h with h | h <;> rw [h] <;> unfold truth <;> linarith
    linarith
  · obtain ⟨N, hN⟩ := big M
    refine ⟨N, ω, set.live N, ?_⟩
    rw [profit_tipster, sum_range_succ]
    simp only [win]
    linarith [abs_nonneg (truth holds ω (c N) - P N (c N))]

end Rati.LogicalInduction.Agreement

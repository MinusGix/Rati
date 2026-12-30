/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Rati.LogicalInduction.ForcedAgreement

/-!
# How much disagreement can unanswerable questions protect?

One claim is raised each day. It is answered by the next day, or it stays open, and nobody can tell
in advance which. Two markets price the claims. Each trader works in one market and sees both.

* **A larger gap is punished** (`gap_punished`). Two honest traders force this: the number of days
  with a gap of at least `e`, times any `a < e`, exceeds the number of unanswered claims by at most
  a constant. So if a share `u < e` of the claims goes unanswered, the gap cannot stay at `e`.
* **A smaller gap survives** (`gap_survives`). Let `g < u`. For every countable family of honest
  traders there is a course of events with a share `u` of unanswered claims, on which two markets
  resist the whole family and stay `g` apart every day, also on the claims that do get answered.

So the largest gap that can last is the share of unanswered claims. But the gap is not about
anything that will be seen. The prices of "it will be answered yes" are the same in both markets
(`quote_new`). If the claims can speak about the arrival of answers, then honest traders force
agreement on what will be seen, whatever the share of unanswered claims (`seen_agreement`).
-/

namespace Rati.LogicalInduction.Gap

open Finset Filter Dichotomy Agreement

/-! ### Two small tools -/

theorem sub_sq_le_log {t : ℝ} (h : -(1 / 2) ≤ t) : t - t ^ 2 ≤ Real.log (1 + t) := by
  have pos : 0 < 1 + t := by linarith
  rcases le_total 0 t with t0 | t0
  · refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos pos)
    rw [le_sub_iff_add_le, ← le_sub_iff_add_le', inv_le_iff_one_le_mul₀ pos]
    nlinarith [mul_nonneg t0 (sq_nonneg t)]
  · have s0 : 0 ≤ -t + t ^ 2 := by nlinarith
    have q := Real.quadratic_le_exp_of_nonneg s0
    rw [Real.le_log_iff_exp_le pos, show t - t ^ 2 = -(-t + t ^ 2) by ring, Real.exp_neg,
      inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    have : 1 ≤ (1 + t) * (1 + (-t + t ^ 2) + (-t + t ^ 2) ^ 2 / 2) := by
      have : (1 + t) * (1 + (-t + t ^ 2) + (-t + t ^ 2) ^ 2 / 2) - 1 =
          t ^ 2 * (1 / 2 + t / 2 + (t ^ 2 * (1 / 2 + t / 2) - t * (1 + t)) + 0) + t ^ 3 := by ring
      nlinarith [sq_nonneg t, mul_nonneg (sq_nonneg t) (sq_nonneg t),
        mul_nonneg (sq_nonneg t) (neg_nonneg.mpr t0),
        mul_nonneg (sq_nonneg t) (by linarith : 0 ≤ 1 / 2 + t)]
    exact this.trans (mul_le_mul_of_nonneg_left q pos.le)

/-- A product of factors `1 + t n` that stays bounded keeps the sum of `t n - (t n)²` bounded. -/
theorem sum_le_log {t : ℕ → ℚ} (h : ∀ n, -(1 / 2) ≤ t n) {B : ℚ}
    (hB : ∀ N, ∏ n ∈ range N, (1 + t n) ≤ B) :
    ∃ C : ℚ, ∀ N, ∑ n ∈ range N, (t n - t n ^ 2) ≤ C := by
  obtain ⟨C, hC⟩ := exists_rat_gt (Real.log B)
  refine ⟨C, fun N => ?_⟩
  have pos (n) : (0 : ℝ) < 1 + t n := by
    have : ((-(1 / 2) : ℚ) : ℝ) ≤ t n := Rat.cast_le.mpr (h n)
    push_cast at this
    linarith
  have a :
      (∑ n ∈ range N, ((t n : ℝ) - (t n : ℝ) ^ 2)) ≤ Real.log (∏ n ∈ range N, (1 + (t n : ℝ))) := by
    rw [Real.log_prod fun n _ => (pos n).ne']
    refine sum_le_sum fun n _ => sub_sq_le_log ?_
    have : ((-(1 / 2) : ℚ) : ℝ) ≤ t n := Rat.cast_le.mpr (h n)
    push_cast at this
    linarith
  have b : ∏ n ∈ range N, (1 + (t n : ℝ)) ≤ B := by exact_mod_cast hB N
  have := (a.trans (Real.log_le_log (prod_pos fun n _ => pos n) b)).trans hC.le
  exact_mod_cast this

/-! ### A larger gap is punished -/

section Punished

variable {World Φ : Type*} {W : WorldStream World} {holds : World → Set Φ}

/-- The direction and strength of the bet, from `-1` to `1`. It is zero while the prices differ by
at most `l`, and full once they differ by `l + w`. -/
def lean (l w m o : ℚ) : ℚ := ctsIndGt w (o - m) l - ctsIndGt w (m - o) l

/-- What a stake of `x` per unit of money does to the money set aside. An answer `y` settles the
bet. Without an answer the possible loss is written off. -/
def grow (answered : Bool) (x m y : ℚ) : ℚ :=
  if answered then 1 + x * (y - m) else min (1 - x * m) (1 + x * (1 - m))

variable (c : ℕ → Φ) (ans : ℕ → Bool) (y : ℕ → ℚ) (f l w : ℚ) (me other : Φ → Φ ⊕ Φ)

def leanF (n : ℕ) : ExpressibleFeature (Φ ⊕ Φ) ℚ :=
  .mul (.const f) (.sub
    (.ctsIndGtFeature w (.sub (.price n (other (c n))) (.price n (me (c n)))) (.const l))
    (.ctsIndGtFeature w (.sub (.price n (me (c n))) (.price n (other (c n)))) (.const l)))

def growF (n : ℕ) : ExpressibleFeature (Φ ⊕ Φ) ℚ :=
  if ans n then .add (.const 1)
    (.mul (leanF c f l w me other n) (.sub (.const (y n)) (.price n (me (c n)))))
  else .min (.sub (.const 1) (.mul (leanF c f l w me other n) (.price n (me (c n)))))
    (.add (.const 1) (.mul (leanF c f l w me other n) (.sub (.const 1) (.price n (me (c n))))))

def safeF : ℕ → ExpressibleFeature (Φ ⊕ Φ) ℚ
  | 0 => .const 1
  | n + 1 => .mul (safeF n) (growF c ans y f l w me other n)

theorem leanF_rank (n : ℕ) : (leanF c f l w me other n).rank ≤ n := by
  simp [leanF, ExpressibleFeature.rank, ExpressibleFeature.rank_ctsIndGtFeature]

theorem safeF_rank (n : ℕ) : (safeF c ans y f l w me other n).rank ≤ n := by
  induction n with
  | zero => simp [safeF, ExpressibleFeature.rank]
  | succ n ih =>
    have := leanF_rank c f l w me other n
    have g : (growF c ans y f l w me other n).rank ≤ n := by
      unfold growF; split <;> simp [ExpressibleFeature.rank, this]
    simp only [safeF, ExpressibleFeature.rank]
    exact max_le (ih.trans n.le_succ) (g.trans n.le_succ)

/-- A trader in one market who always keeps the possible losses of open bets in reserve. -/
def careful : ExprStrategy (Φ ⊕ Φ) ℚ :=
  single (fun n => me (c n))
    (fun n => .mul (leanF c f l w me other n) (safeF c ans y f l w me other n)) fun n => by
      simpa [ExpressibleFeature.rank] using
        ⟨leanF_rank c f l w me other n, safeF_rank c ans y f l w me other n⟩

/-- **The careful trader is honest.** The order of day `n` uses only what is known by then: which
of the earlier claims were answered, and how. -/
theorem careful_honest {ans' : ℕ → Bool} {y' : ℕ → ℚ} (n : ℕ)
    (same : ∀ i < n, ans i = ans' i ∧ (ans i → y i = y' i)) :
    (careful c ans y f l w me other).day n = (careful c ans' y' f l w me other).day n := by
  have : safeF c ans y f l w me other n = safeF c ans' y' f l w me other n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      obtain ⟨a, b⟩ := same n n.lt_succ_self
      rw [safeF, safeF, ih fun i hi => same i (hi.trans n.lt_succ_self)]
      congr 1
      unfold growF
      rw [← a]
      split
      · rw [b ‹_›]
      · rfl
  simp only [careful, single, this]

variable (P : Market (Φ ⊕ Φ) ℚ)

/-- The bet's size at the actual prices. -/
def bet (n : ℕ) : ℚ := f * lean l w (P n (me (c n))) (P n (other (c n)))

/-- The money set aside at the actual prices. -/
def safe (n : ℕ) : ℚ :=
  ∏ i ∈ range n, grow (ans i) (bet c f l w me other P i) (P i (me (c i))) (y i)

theorem leanF_eval (n : ℕ) : (leanF c f l w me other n).eval P = bet c f l w me other P n := by
  simp [leanF, bet, lean, ExpressibleFeature.eval]

theorem safeF_eval (n : ℕ) :
    (safeF c ans y f l w me other n).eval P = safe c ans y f l w me other P n := by
  induction n with
  | zero => simp [safeF, safe, ExpressibleFeature.eval]
  | succ n ih =>
    rw [safeF, ExpressibleFeature.eval, ih, safe, safe, prod_range_succ]
    congr 1
    unfold growF grow
    split <;> simp [ExpressibleFeature.eval, leanF_eval]

variable {f l w}

theorem lean_mem (l w m o : ℚ) : -1 ≤ lean l w m o ∧ lean l w m o ≤ 1 := by
  have a := ctsIndGt_nonneg w (o - m) l
  have b := ctsIndGt_nonneg w (m - o) l
  have a' := ctsIndGt_le_one w (o - m) l
  have b' := ctsIndGt_le_one w (m - o) l
  unfold lean
  constructor <;> linarith

theorem grow_pos {b : Bool} {x m y : ℚ} (hx : -(1 / 2) ≤ x ∧ x ≤ 1 / 2) (hm : 0 ≤ m ∧ m ≤ 1)
    (hy : 0 ≤ y ∧ y ≤ 1) : 0 ≤ grow b x m y := by
  have key {z : ℚ} (hz : -1 ≤ z ∧ z ≤ 1) : 0 ≤ 1 + x * z := by
    have : |x * z| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr ⟨by linarith, by linarith⟩)).trans
        (abs_le.mpr hz)
    linarith [(abs_le.mp this).1]
  unfold grow
  split
  · exact key ⟨by linarith, by linarith⟩
  · refine le_min ?_ (key ⟨by linarith, by linarith⟩)
    have := key (z := -m) ⟨by linarith, by linarith⟩
    linarith

/-- A resisted careful trader keeps a bounded reserve. -/
theorem safe_bounded {ω : World} (live : ∀ n, ω ∈ W.atDay n)
    (settled : ∀ n, ans n → ∀ v ∈ W.atDay (n + 1), truth holds v (c n) = truth holds ω (c n))
    (hme : ∀ v φ, truth (pair holds) v (me φ) = truth holds v φ) (hf : 0 ≤ f ∧ f ≤ 1 / 2)
    (u : Unit01 P)
    (r : Resists W (pair holds) P (careful c ans (fun n => truth holds ω (c n)) f l w me other)) :
    ∃ B, ∀ n, 0 ≤ safe c ans (fun n => truth holds ω (c n)) f l w me other P n ∧
      safe c ans (fun n => truth holds ω (c n)) f l w me other P n ≤ B := by
  set F := safe c ans (fun n => truth holds ω (c n)) f l w me other P
  set x := bet c f l w me other P
  have hx (n) : -(1 / 2) ≤ x n ∧ x n ≤ 1 / 2 := by
    obtain ⟨a, b⟩ := lean_mem l w (P n (me (c n))) (P n (other (c n)))
    simp only [x, bet]
    constructor <;> nlinarith
  have t01 (v : World) (n) : 0 ≤ truth holds v (c n) ∧ truth holds v (c n) ≤ 1 := pays_mem _ _
  have F0 (n) : 0 ≤ F n := prod_nonneg fun i _ => grow_pos (hx i) (u i _) (t01 ω i)
  have profit (v : World) (N) : worldProfit P (truth (pair holds))
      ((careful c ans (fun n => truth holds ω (c n)) f l w me other).toTrader P) v N =
        ∑ n ∈ range (N + 1), x n * F n * (truth holds v (c n) - P n (me (c n))) := by
    rw [careful, profit_single]
    refine sum_congr rfl fun n _ => ?_
    rw [ExpressibleFeature.eval, leanF_eval, safeF_eval, hme]
  -- The reserve never counts more than what is really there.
  have reserve (v : World) {N} (hv : v ∈ W.atDay N) (n) (hn : n ≤ N) :
      F n ≤ 1 + ∑ i ∈ range n, x i * F i * (truth holds v (c i) - P i (me (c i))) := by
    induction n with
    | zero => simp [F, safe]
    | succ n ih =>
      have ih := ih (n.le_succ.trans hn)
      have step : F (n + 1) = F n * grow (ans n) (x n) (P n (me (c n))) (truth holds ω (c n)) := by
        simp only [F, safe, prod_range_succ, x]
      have g : grow (ans n) (x n) (P n (me (c n))) (truth holds ω (c n)) ≤
          1 + x n * (truth holds v (c n) - P n (me (c n))) := by
        unfold grow
        split
        · rw [settled n ‹_› v (W.anti hn hv)]
        · have : truth holds v (c n) = 0 ∨ truth holds v (c n) = 1 := by
            unfold truth pays; split <;> simp
          rcases this with h | h
          · rw [h]; exact (min_le_left _ _).trans (by linarith)
          · rw [h]; exact min_le_right _ _
      rw [step, sum_range_succ]
      have := mul_le_mul_of_nonneg_left g (F0 n)
      linarith
  by_contra! big
  refine r ⟨⟨1, fun N v hv => ?_⟩, fun M => ?_⟩
  · rw [profit, sum_range_succ]
    have a := reserve v hv N le_rfl
    have b : 0 ≤ F N * (1 + x N * (truth holds v (c N) - P N (me (c N)))) :=
      mul_nonneg (F0 N) (by simpa [grow] using grow_pos (b := true) (hx N) (u N _) (t01 v N))
    linarith
  · obtain ⟨n, hn⟩ := big (max (M + 1) 1)
    have hn := hn (F0 n)
    have h1 := (le_max_left _ _).trans_lt hn
    have h2 := (le_max_right _ _).trans_lt hn
    cases n with
    | zero => simp [F, safe] at h2
    | succ n =>
      refine ⟨n, ω, live n, ?_⟩
      rw [profit]
      linarith [reserve ω (live (n + 1)) (n + 1) le_rfl]

/-- How strongly the two traders bet. -/
def force (l w d : ℚ) : ℚ := ctsIndGt w |d| l

/-- **What the two traders make together in one day.** An answer brings at least the gap, up to
the size of the bets. Without an answer they write off at most one minus the gap. -/
theorem together (hf : 0 ≤ f ∧ f ≤ 1 / 2) (hl : 0 < l) (hw : 0 < w) {p q y : ℚ} {b : Bool}
    (hp : 0 ≤ p ∧ p ≤ 1) (hq : 0 ≤ q ∧ q ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1) :
    1 + f * force l w (p - q) * (l - (if b then f else 1)) ≤
      grow b (f * lean l w p q) p y * grow b (f * lean l w q p) q y := by
  -- By symmetry the second price may be taken to be the larger one.
  wlog h : p ≤ q generalizing p q
  · have := this hq hp (le_of_not_ge h)
    rwa [mul_comm (grow _ _ q _), force, abs_sub_comm] at this
  have zero : ctsIndGt w (p - q) l = 0 := ctsIndGt_eq_zero_of_le hw (by linarith)
  have e : force l w (p - q) = ctsIndGt w (q - p) l := by
    rw [force, abs_sub_comm, abs_of_nonneg (by linarith)]
  set σ := ctsIndGt w (q - p) l with hσ
  have l1 : lean l w p q = σ := by rw [lean, zero, sub_zero]
  have l2 : lean l w q p = -σ := by rw [lean, zero, zero_sub]
  have s0 : 0 ≤ σ := ctsIndGt_nonneg _ _ _
  have s1 : σ ≤ 1 := ctsIndGt_le_one _ _ _
  rw [e, l1, l2]
  rcases s0.eq_or_lt with z | pos
  · rw [← z]; unfold grow; split <;> simp
  have gap : l < q - p := lt_of_ctsIndGt_pos hw pos
  have fs : 0 ≤ f * σ := mul_nonneg hf.1 s0
  have fs1 : f * σ ≤ f := mul_le_of_le_one_right hf.1 s1
  unfold grow
  cases b
  · simp only [Bool.false_eq_true, ite_false]
    rw [min_eq_left (by nlinarith : 1 - f * σ * p ≤ 1 + f * σ * (1 - p)),
      min_eq_right (by nlinarith : 1 + f * -σ * (1 - q) ≤ 1 - f * -σ * q)]
    have a := mul_nonneg fs (mul_nonneg fs (mul_nonneg hp.1 (sub_nonneg.mpr hq.2)))
    have b := mul_nonneg fs (sub_nonneg.mpr gap.le)
    nlinarith
  · simp only [ite_true]
    have c1 : (y - p) * (y - q) ≤ 1 := by
      have a : |y - p| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      have b : |y - q| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) a).trans b
    have a := mul_nonneg fs (sub_nonneg.mpr gap.le)
    have b := mul_nonneg (mul_nonneg fs fs) (sub_nonneg.mpr c1)
    have d := mul_nonneg fs (sub_nonneg.mpr fs1)
    nlinarith

/-- **A larger gap is punished.** Take any `a < e`. Two honest traders, one in each market, force
this: the days on which the prices differ by at least `e`, times `a`, are no more than the
unanswered claims, up to a constant. Answers that come later than the next day count as
missing. -/
theorem gap_punished {ω : World} (live : ∀ n, ω ∈ W.atDay n)
    (settled : ∀ n, ans n → ∀ v ∈ W.atDay (n + 1), truth holds v (c n) = truth holds ω (c n))
    {a e : ℚ} (ha : 0 ≤ a) (hae : a < e) (he : e ≤ 1) (u : Unit01 P)
    (left : Resists W (pair holds) P (careful c ans (fun n => truth holds ω (c n))
      ((e - a) / 4) ((a + e) / 2) ((e - a) / 2) .inl .inr))
    (right : Resists W (pair holds) P (careful c ans (fun n => truth holds ω (c n))
      ((e - a) / 4) ((a + e) / 2) ((e - a) / 2) .inr .inl)) :
    ∃ C : ℚ, ∀ N, a * #{n ∈ range N | e ≤ |gap P c n|} ≤ #{n ∈ range N | ans n = false} + C := by
  set f := (e - a) / 4 with hfd
  set l := (a + e) / 2 with hld
  set w := (e - a) / 2 with hwd
  have f0 : 0 < f := by linarith
  have hf : 0 ≤ f ∧ f ≤ 1 / 2 := ⟨f0.le, by linarith⟩
  have hl : 0 < l := by linarith
  have hw : 0 < w := by linarith
  obtain ⟨A, hA⟩ := safe_bounded c ans .inl .inr P live settled (truth_inl holds) hf u left
  obtain ⟨B, hB⟩ := safe_bounded c ans .inr .inl P live settled (truth_inr holds) hf u right
  let σ (n : ℕ) := force l w (gap P c n)
  have s0 (n) : 0 ≤ σ n := ctsIndGt_nonneg _ _ _
  have s1 (n) : σ n ≤ 1 := ctsIndGt_le_one _ _ _
  let t (n : ℕ) : ℚ := f * σ n * (l - if ans n then f else 1)
  have fs (n) : 0 ≤ f * σ n ∧ f * σ n ≤ f :=
    ⟨mul_nonneg f0.le (s0 n), mul_le_of_le_one_right f0.le (s1 n)⟩
  have in1 (n) : -1 ≤ (l - if ans n then f else 1) ∧ (l - if ans n then f else 1) ≤ 1 := by
    split <;> constructor <;> linarith
  have t2 (n) : -(1 / 2) ≤ t n := by
    have := fs n; have := in1 n
    simp only [t]; nlinarith
  have bound (N) : ∏ n ∈ range N, (1 + t n) ≤ A * B := by
    refine le_trans (Finset.prod_le_prod₀ (fun n _ => by linarith [t2 n]) fun n _ =>
      together (y := truth holds ω (c n)) (b := ans n) hf hl hw (u n (.inl (c n)))
        (u n (.inr (c n)))
        (pays_mem _ _)) ?_
    rw [prod_mul_distrib]
    exact mul_le_mul (hA N).2 (hB N).2 (hB N).1 ((hA N).1.trans (hA N).2)
  obtain ⟨C, hC⟩ := sum_le_log t2 bound
  refine ⟨C / f, fun N => ?_⟩
  have day (n) : f * (a * σ n - if ans n = false then 1 else 0) ≤ t n - t n ^ 2 := by
    have sq : t n ^ 2 ≤ f * σ n * f := by
      have h1 := in1 n
      have : (l - if ans n then f else 1) ^ 2 ≤ 1 := by nlinarith
      have h2 := mul_le_mul_of_nonneg_left this (sq_nonneg (f * σ n))
      have h3 := mul_le_mul_of_nonneg_left (fs n).2 (fs n).1
      simp only [t]
      nlinarith
    have e2 : l = a + 2 * f := by rw [hld, hfd]; ring
    have big := fs n
    have sf := mul_nonneg big.1 f0.le
    simp only [t] at sq ⊢
    rw [e2] at sq ⊢
    revert sq
    cases ans n <;> simp only [Bool.false_eq_true, ite_false, ite_true, reduceCtorEq] <;>
      intro sq <;> nlinarith
  have total := (sum_le_sum fun n (_ : n ∈ range N) => day n).trans (hC N)
  rw [← mul_sum, sum_sub_distrib, ← mul_sum, sum_boole] at total
  have count : (#{n ∈ range N | e ≤ |gap P c n|} : ℚ) ≤ ∑ n ∈ range N, σ n := by
    rw [← sum_boole]
    refine sum_le_sum fun n _ => ?_
    split_ifs with h
    · exact (ctsIndGt_eq_one_of_ge hw (by rw [hld, hwd]; linarith)).ge
    · exact s0 n
  have := (le_div_iff₀' f0).mpr total
  linarith [mul_le_mul_of_nonneg_left count ha]

end Punished

/-! ### A smaller gap survives -/

/-- **A course of events that favors no gambler.** Each gambler `j` owns `M j n` after `n` events,
never negative, and never expects to gain when the next event is drawn by `π`. Then some course of
events keeps every gambler bounded. -/
theorem steer {O : Type*} [Fintype O] [Nonempty O] {π : O → ℚ} (π0 : ∀ o, 0 ≤ π o)
    (π1 : ∑ o, π o = 1) (M : ℕ → ℕ → (ℕ → O) → ℚ)
    (known : ∀ j n ω ω', (∀ k < n, ω k = ω' k) → M j n ω = M j n ω') (pos : ∀ j n ω, 0 ≤ M j n ω)
    (fair : ∀ j n ω, ∑ o, π o * M j (n + 1) (Function.update ω n o) ≤ M j n ω) :
    ∃ ω, ∀ j, ∃ C, ∀ n, M j n ω ≤ C := by
  classical
  have start (j : ℕ) : ∃ K : ℚ, 0 < K ∧ ∀ ω, M j j ω ≤ K := by
    let ext (h : Fin j → O) : ℕ → O := fun k =>
      if hk : k < j then h ⟨k, hk⟩ else Classical.arbitrary O
    refine ⟨1 + ∑ h, M j j (ext h), by
      have := sum_nonneg fun h (_ : h ∈ univ) => pos j j (ext h)
      linarith, fun ω => ?_⟩
    rw [known j j ω (ext fun k => ω k) fun k hk => by simp [ext, hk]]
    have := single_le_sum (f := fun h => M j j (ext h)) (fun h _ => pos j j _)
      (mem_univ fun k : Fin j => ω k)
    linarith
  choose K K0 hK using start
  let share (j : ℕ) : ℚ := (1 / 2) ^ j / K j
  have share0 (j) : 0 < share j := div_pos (by positivity) (K0 j)
  let pool (n m : ℕ) (ω : ℕ → O) : ℚ := ∑ j ∈ range n, share j * M j m ω
  -- Some next event does not raise the pool of those already playing.
  have next (n : ℕ) (ω : ℕ → O) : ∃ o, pool (n + 1) (n + 1) (Function.update ω n o) ≤
      pool n n ω + (1 / 2) ^ n := by
    have avg : ∑ o, π o * pool (n + 1) (n + 1) (Function.update ω n o) ≤ pool (n + 1) n ω := by
      simp only [pool, mul_sum]
      rw [sum_comm]
      refine sum_le_sum fun j _ => ?_
      calc _ = share j * ∑ o, π o * M j (n + 1) (Function.update ω n o) := by
            rw [mul_sum]; exact sum_congr rfl fun o _ => by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (fair j n ω) (share0 j).le
    have new : pool (n + 1) n ω ≤ pool n n ω + (1 / 2) ^ n := by
      simp only [pool, sum_range_succ]
      have : share n * M n n ω ≤ share n * K n := mul_le_mul_of_nonneg_left (hK n ω) (share0 n).le
      have e : share n * K n = (1 / 2) ^ n := div_mul_cancel₀ _ (K0 n).ne'
      linarith
    by_contra! up
    have : pool n n ω + (1 / 2) ^ n <
        ∑ o, π o * pool (n + 1) (n + 1) (Function.update ω n o) := by
      obtain ⟨o, -, ho⟩ : ∃ o ∈ univ, 0 < π o := by
        by_contra! no
        linarith [sum_nonpos no]
      calc _ = ∑ o, π o * (pool n n ω + (1 / 2) ^ n) := by rw [← sum_mul, π1, one_mul]
        _ < _ := sum_lt_sum (fun o _ => mul_le_mul_of_nonneg_left (up o).le (π0 o))
          ⟨o, mem_univ o, mul_lt_mul_of_pos_left (up o) ho⟩
    linarith
  choose pick hpick using next
  let path : ℕ → ℕ → O := fun n =>
    Nat.rec (fun _ => Classical.arbitrary O) (fun n ω => Function.update ω n (pick n ω)) n
  let ω (k : ℕ) : O := path (k + 1) k
  have agree (n : ℕ) : ∀ k < n, ω k = path n k := by
    induction n with
    | zero => intro k hk; omega
    | succ n ih =>
      intro k hk
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h | rfl
      · rw [ih k h]
        exact (Function.update_of_ne h.ne _ _).symm
      · rfl
  have low (n : ℕ) : pool n n (path n) ≤ 2 - 2 * (1 / 2) ^ n := by
    induction n with
    | zero => simp [pool]
    | succ n ih =>
      have := hpick n (path n)
      change pool (n + 1) (n + 1) (path (n + 1)) ≤ _ at this
      rw [pow_succ]
      linarith
  refine ⟨ω, fun j => ⟨2 / share j + ∑ n ∈ range (j + 1), M j n ω, fun n => ?_⟩⟩
  have head : 0 ≤ ∑ n ∈ range (j + 1), M j n ω := sum_nonneg fun n _ => pos j n ω
  by_cases h : n < j + 1
  · have := single_le_sum (f := fun n => M j n ω) (fun n _ => pos j n ω) (mem_range.mpr h)
    linarith [div_nonneg zero_le_two (share0 j).le]
  · have a := single_le_sum (f := fun j => share j * M j n (path n))
      (fun j _ => mul_nonneg (share0 j).le (pos j n _)) (mem_range.mpr (by omega : j < n))
    have b := a.trans (low n)
    have : M j n ω ≤ 2 / share j := by
      rw [known j n ω (path n) (agree n), le_div_iff₀ (share0 j)]
      have : (0 : ℚ) < (1 / 2) ^ n := by positivity
      linarith
    linarith

/-- What happens to a claim: it is answered with yes or no, or it is never answered. -/
inductive Fate | yes | no | never
  deriving DecidableEq

instance : Fintype Fate := ⟨{.yes, .no, .never}, fun o => by cases o <;> decide⟩

instance : Nonempty Fate := ⟨.yes⟩

/-- A share `u` of the claims is never answered. The others are fair coin tosses. -/
def odds (u : ℚ) : Fate → ℚ
  | .yes => (1 - u) / 2
  | .no => (1 - u) / 2
  | .never => u

theorem sum_fate (f : Fate → ℚ) : ∑ o, f o = f .yes + f .no + f .never := by
  have : (univ : Finset Fate) = {.yes, .no, .never} := rfl
  rw [this, sum_insert (by decide), sum_insert (by decide), sum_singleton]
  ring

/-- The worlds are sets of true claims. A world is possible until an answer rules it out. -/
def possible (ω : ℕ → Fate) : WorldStream (Set ℕ) where
  atDay n := {v | ∀ k < n, (ω k = .yes → k ∈ v) ∧ (ω k = .no → k ∉ v)}
  anti _ _ h _ hv k hk := hv k (hk.trans_le h)

/-- The price of claim `k` on day `n` in a market that gives unanswerable claims the chance `s`.
Later claims are still ahead, and mix the three fates. -/
def quote (u s : ℚ) (ω : ℕ → Fate) (n k : ℕ) : ℚ :=
  if k < n then match ω k with
    | .yes => 1
    | .no => 0
    | .never => s
  else (1 - u) / 2 + u * s

/-- One market gives unanswerable claims a low chance, and the other a high one. -/
def rivals (u g : ℚ) (ω : ℕ → Fate) : Market (ℕ ⊕ ℕ) ℚ := fun n =>
  Sum.elim (quote u (1 / 2 - g / (2 * u)) ω n) (quote u (1 / 2 + g / (2 * u)) ω n)

/-- The two markets are `g` apart on every new claim, whatever becomes of it. -/
theorem gap_rivals {u : ℚ} (hu : 0 < u) (g : ℚ) (ω : ℕ → Fate) (n : ℕ) :
    gap (rivals u g ω) id n = -g := by
  simp only [gap, rivals, quote, Sum.elim_inl, Sum.elim_inr, id, lt_irrefl, ite_false]
  field_simp
  ring

theorem quote_congr {u s : ℚ} {ω ω' : ℕ → Fate} {n : ℕ} (h : ∀ k < n, ω k = ω' k) :
    quote u s ω n = quote u s ω' n := by
  funext k
  unfold quote
  split
  · rw [h k ‹_›]
  · rfl

theorem rivals_congr {u g : ℚ} {ω ω' : ℕ → Fate} {n : ℕ} (h : ∀ k < n, ω k = ω' k) :
    rivals u g ω n = rivals u g ω' n := by
  simp only [rivals, quote_congr h]

/-- Today's price is the expected price of tomorrow. -/
theorem quote_fair (u s : ℚ) (ω : ℕ → Fate) (n k : ℕ) :
    ∑ o, odds u o * quote u s (Function.update ω n o) (n + 1) k = quote u s ω n k := by
  rw [sum_fate]
  rcases lt_trichotomy k n with h | rfl | h
  · have h' : k < n + 1 := by omega
    simp only [quote, h, h', ite_true, Function.update_of_ne h.ne, odds]
    ring
  · simp [quote, odds]
  · have h' : ¬ k < n + 1 := by omega
    simp only [quote, h', not_lt.mpr h.le, ite_false, odds]
    ring

/-- Prices of claims without an answer keep away from zero and one. -/
theorem quote_mem {u s κ : ℚ} (hu : 0 < u ∧ u < 1) (hs : κ ≤ s ∧ s ≤ 1 - κ) (hκ : 0 < κ ∧ κ ≤ 1 / 2)
    (ω : ℕ → Fate) (n k : ℕ) : (0 ≤ quote u s ω n k ∧ quote u s ω n k ≤ 1) ∧
      ((k < n → ω k = .never) → κ ≤ quote u s ω n k ∧ quote u s ω n k ≤ 1 - κ) := by
  have new : κ ≤ (1 - u) / 2 + u * s ∧ (1 - u) / 2 + u * s ≤ 1 - κ := by constructor <;> nlinarith
  unfold quote
  split
  · refine ⟨?_, fun h => ?_⟩
    · split
      · norm_num
      · norm_num
      · constructor <;> linarith
    · rw [h ‹_›]; exact hs
  · exact ⟨⟨by linarith, by linarith⟩, fun _ => new⟩

/-- What the trades of the days before `m` are worth at the prices `r`. -/
def worth (P : Market (ℕ ⊕ ℕ) ℚ) (T : Trader (ℕ ⊕ ℕ) ℚ) (m : ℕ) (r : ℕ ⊕ ℕ → ℚ) : ℚ :=
  ∑ i ∈ range m, (T i).sum fun φ q => q * (r φ - P i φ)

theorem worth_sub (P : Market (ℕ ⊕ ℕ) ℚ) (T : Trader (ℕ ⊕ ℕ) ℚ) (m : ℕ) (r r' : ℕ ⊕ ℕ → ℚ) :
    worth P T m r - worth P T m r' =
      (∑ i ∈ range m, T i).sum fun φ q => q * (r φ - r' φ) := by
  unfold worth
  rw [← sum_sub_distrib, ← Finsupp.sum_finsetSum_index (fun _ => zero_mul _)
    fun _ _ _ => add_mul _ _ _]
  refine sum_congr rfl fun i _ => ?_
  simp only [Finsupp.sum]
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun φ _ => by ring

/-- **Possible riches are bounded by present worth.** If a trader in one market is worth at least
`-B` in every possible world, then no possible world makes it richer than a fixed multiple of its
worth at today's prices. -/
theorem riches_le {κ : ℚ} (hκ : 0 < κ ∧ κ ≤ 1 / 2) {ω : ℕ → Fate} {n : ℕ} {me : ℕ → ℕ ⊕ ℕ}
    (hme : ∀ v k, truth (pair id) v (me k) = truth id v k)
    {r : ℕ ⊕ ℕ → ℚ} (yes : ∀ k < n, ω k = .yes → r (me k) = 1)
    (no : ∀ k < n, ω k = .no → r (me k) = 0)
    (free : ∀ k, (k < n → ω k = .never) → κ ≤ r (me k) ∧ r (me k) ≤ 1 - κ)
    {P : Market (ℕ ⊕ ℕ) ℚ} {T : Trader (ℕ ⊕ ℕ) ℚ}
    (side : ∀ i, ∀ φ ∈ (T i).support, φ ∈ Set.range me) {m : ℕ} {B : ℚ}
    (low : ∀ v ∈ (possible ω).atDay n, -B ≤ worth P T m (truth (pair id) v)) :
    -B ≤ worth P T m r ∧ ∀ v ∈ (possible ω).atDay n,
      worth P T m (truth (pair id) v) ≤ worth P T m r + (worth P T m r + B) / κ := by
  classical
  set Z := ∑ i ∈ range m, T i
  have zside : ∀ φ ∈ Z.support, φ ∈ Set.range me := fun φ hφ => by
    obtain ⟨i, -, hi⟩ := Finsupp.mem_support_finsetSum φ hφ
    exact side i φ hi
  -- The worst possible world answers every open claim against the trader.
  let bad : Set ℕ := {k | (k < n ∧ ω k = .yes) ∨ ((k < n → ω k = .never) ∧ Z (me k) < 0)}
  have live : bad ∈ (possible ω).atDay n := fun k hk =>
    ⟨fun h => .inl ⟨hk, h⟩, fun h h' => by
      rcases h' with h' | h'
      · rw [h] at h'; exact absurd h'.2 (by decide)
      · have := h'.1 hk; rw [h] at this; exact absurd this (by decide)⟩
  have t (v : Set ℕ) (k) : truth id v k = if k ∈ v then 1 else 0 := by
    by_cases h : k ∈ v <;> simp [truth, pays, h]
  have each (v : Set ℕ) (hv : v ∈ (possible ω).atDay n) (φ) (hφ : φ ∈ Z.support) :
      0 ≤ Z φ * (r φ - truth (pair id) bad φ) ∧
        κ * (Z φ * (truth (pair id) v φ - r φ)) ≤ Z φ * (r φ - truth (pair id) bad φ) := by
    obtain ⟨k, rfl⟩ := zside φ hφ
    rw [hme, hme, t, t]
    by_cases h : k < n → ω k = .never
    · obtain ⟨a, b⟩ := free k h
      have mem : k ∈ bad ↔ Z (me k) < 0 := by
        refine ⟨fun h' => h'.elim (fun h' => ?_) And.right, fun h' => .inr ⟨h, h'⟩⟩
        have := h h'.1; rw [h'.2] at this; exact absurd this (by decide)
      rcases lt_or_ge (Z (me k)) 0 with neg | nn
      · rw [ite_eq_left (mem.mpr neg)]
        have h1 := mul_nonneg (neg_nonneg.mpr neg.le) (by linarith : 0 ≤ 1 - r (me k) - κ)
        have h2 := mul_nonneg hκ.1.le
          (mul_nonneg (neg_nonneg.mpr neg.le) (by linarith : 0 ≤ 1 - r (me k)))
        have h3 := mul_pos hκ.1 (neg_pos.mpr neg)
        split <;> constructor <;> linarith
      · rw [ite_eq_right (fun h => absurd (mem.mp h) (not_lt.mpr nn))]
        have h1 := mul_nonneg nn (by linarith : 0 ≤ r (me k) - κ)
        have h2 := mul_nonneg hκ.1.le (mul_nonneg nn (by linarith : 0 ≤ r (me k)))
        have h3 := mul_nonneg nn hκ.1.le
        split <;> constructor <;> linarith
    · push Not at h
      obtain ⟨hk, h⟩ := h
      rcases e : ω k with _ | _ | _
      · simp [yes k hk e, (hv k hk).1 e, (live k hk).1 e]
      · simp [no k hk e, (hv k hk).2 e, (live k hk).2 e]
      · exact absurd e h
  have drop := worth_sub P T m r (truth (pair id) bad)
  have badlow := low bad live
  have d0 : 0 ≤ worth P T m r - worth P T m (truth (pair id) bad) := by
    rw [drop]; exact sum_nonneg fun φ hφ => (each bad live φ hφ).1
  refine ⟨by linarith, fun v hv => ?_⟩
  have rise := worth_sub P T m (truth (pair id) v) r
  have le : κ * (worth P T m (truth (pair id) v) - worth P T m r) ≤
      worth P T m r - worth P T m (truth (pair id) bad) := by
    rw [rise, drop, Finsupp.sum, mul_sum]
    exact sum_le_sum fun φ hφ => (each v hv φ hφ).2
  have : worth P T m (truth (pair id) v) - worth P T m r ≤ (worth P T m r + B) / κ := by
    rw [le_div_iff₀ hκ.1]; linarith
  linarith

/-- The chance that the first market gives to unanswerable claims. -/
def low (u g : ℚ) : ℚ := 1 / 2 - g / (2 * u)

theorem low_mem {u g : ℚ} (hg : 0 < g) (hgu : g < u) : 0 < low u g ∧ low u g ≤ 1 / 2 := by
  have u0 : 0 < u := hg.trans hgu
  have : g / (2 * u) < 1 / 2 := by rw [div_lt_iff₀ (by linarith)]; linarith
  have : 0 < g / (2 * u) := by positivity
  unfold low
  constructor <;> linarith

theorem rivals_mem {u g : ℚ} (hg : 0 < g) (hgu : g < u) (hu : u < 1) (ω : ℕ → Fate) (n k : ℕ) :
    (0 ≤ rivals u g ω n (.inl k) ∧ rivals u g ω n (.inl k) ≤ 1) ∧
    (0 ≤ rivals u g ω n (.inr k) ∧ rivals u g ω n (.inr k) ≤ 1) ∧
    ((k < n → ω k = .never) →
      low u g ≤ rivals u g ω n (.inl k) ∧ rivals u g ω n (.inl k) ≤ 1 - low u g) ∧
    ((k < n → ω k = .never) →
      low u g ≤ rivals u g ω n (.inr k) ∧ rivals u g ω n (.inr k) ≤ 1 - low u g) := by
  have hκ := low_mem hg hgu
  have e : 1 / 2 + g / (2 * u) = 1 - low u g := by unfold low; ring
  have a := quote_mem (s := low u g) ⟨hg.trans hgu, hu⟩ ⟨le_rfl, by linarith⟩ hκ ω n k
  have b := quote_mem (s := 1 / 2 + g / (2 * u)) ⟨hg.trans hgu, hu⟩
    ⟨by rw [e]; linarith, e.le⟩ hκ ω n k
  exact ⟨a.1, b.1, a.2, b.2⟩

/-! #### Gamblers who copy the traders -/

section Copy

/-- A trader who sees the course of events, but no future event. -/
structure Honest (S : (ℕ → Fate) → ExprStrategy (ℕ ⊕ ℕ) ℚ) : Prop where
  known : ∀ n ω ω', (∀ k < n, ω k = ω' k) → (S ω).day n = (S ω').day n
  one : ∀ ω, S ω ∈ OneMarket

variable (u g : ℚ) (S : (ℕ → Fate) → ExprStrategy (ℕ ⊕ ℕ) ℚ) (B : ℕ)

/-- The trades made on the course of events `ω`. -/
noncomputable def trades (ω : ℕ → Fate) : Trader (ℕ ⊕ ℕ) ℚ := (S ω).toTrader (rivals u g ω)

/-- What the trades before day `m` are worth at the prices `r`. -/
noncomputable def value (m : ℕ) (ω : ℕ → Fate) (r : ℕ ⊕ ℕ → ℚ) : ℚ :=
  worth (rivals u g ω) (trades u g S ω) m r

/-- No possible world on a day before `n` puts the trader below `-B`. -/
def Solvent (n : ℕ) (ω : ℕ → Fate) : Prop := ∀ m < n, ∀ v ∈ (possible ω).atDay m,
  -(B : ℚ) ≤ value u g S (m + 1) ω (truth (pair id) v)

open Classical in
/-- A gambler who starts with `B`, copies the trader, and stops before the first trade that could
lose more than `B`. -/
noncomputable def copy : ℕ → (ℕ → Fate) → ℚ
  | 0, _ => B
  | n + 1, ω => if Solvent u g S B (n + 1) ω then
      B + value u g S (n + 1) ω (rivals u g ω (n + 1)) else copy n ω

variable {u g S B}

theorem trades_congr (h : Honest S) {n : ℕ} {ω ω' : ℕ → Fate} (e : ∀ k < n, ω k = ω' k) :
    trades u g S ω n = trades u g S ω' n := by
  change (DayStrategy.toPortfolio _ _) = DayStrategy.toPortfolio _ _
  rw [h.known n ω ω' e]
  exact DayStrategy.toPortfolio_causal _ fun k hk => rivals_congr fun j hj =>
    e j (hj.trans_le (hk.trans ((S ω').causal n)))

theorem value_congr (h : Honest S) {n m : ℕ} {ω ω' : ℕ → Fate} (e : ∀ k < n, ω k = ω' k)
    (hm : m ≤ n + 1) (r : ℕ ⊕ ℕ → ℚ) : value u g S m ω r = value u g S m ω' r := by
  unfold value worth
  refine sum_congr rfl fun j hj => ?_
  have hj : ∀ k < j, ω k = ω' k := fun k hk => e k (by have := mem_range.mp hj; omega)
  rw [trades_congr h hj, rivals_congr hj]

theorem possible_congr {n : ℕ} {ω ω' : ℕ → Fate} (e : ∀ k < n, ω k = ω' k) :
    (possible ω).atDay n = (possible ω').atDay n := by
  ext v
  exact forall₂_congr fun k hk => by rw [e k hk]

/-- Whether a trade is safe is known before the next event. -/
theorem solvent_congr (h : Honest S) {n : ℕ} {ω ω' : ℕ → Fate} (e : ∀ k < n, ω k = ω' k) :
    Solvent u g S B (n + 1) ω ↔ Solvent u g S B (n + 1) ω' := by
  refine forall₂_congr fun m hm => ?_
  have hm' : ∀ k < m, ω k = ω' k := fun k hk => e k (by omega)
  rw [possible_congr hm']
  simp only [value_congr h hm' le_rfl]

theorem toPortfolio_mem {A : Set (ℕ ⊕ ℕ)} (P : Market (ℕ ⊕ ℕ) ℚ)
    (l : List ((ℕ ⊕ ℕ) × ExpressibleFeature (ℕ ⊕ ℕ) ℚ)) (h : ∀ o ∈ l, o.1 ∈ A) :
    ∀ φ ∈ ((⟨l⟩ : DayStrategy _ ℚ).toPortfolio P).support, φ ∈ A := by
  classical
  induction l with
  | nil => simp [DayStrategy.toPortfolio]
  | cons o l ih =>
    intro φ hφ
    have hφ : φ ∈ (Finsupp.single o.1 (o.2.eval P) +
      (⟨l⟩ : DayStrategy (ℕ ⊕ ℕ) ℚ).toPortfolio P).support := hφ
    have hφ := Finsupp.support_add hφ
    rcases mem_union.mp hφ with h' | h'
    · rw [mem_singleton.mp (Finsupp.support_single_subset h')]
      exact h o List.mem_cons_self
    · exact ih (fun o ho => h o (List.mem_cons_of_mem _ ho)) φ h'

theorem trades_side (h : Honest S) (ω : ℕ → Fate) :
    (∀ n, ∀ φ ∈ (trades u g S ω n).support, φ ∈ Set.range (Sum.inl : ℕ → ℕ ⊕ ℕ)) ∨
      ∀ n, ∀ φ ∈ (trades u g S ω n).support, φ ∈ Set.range (Sum.inr : ℕ → ℕ ⊕ ℕ) := by
  rcases h.one ω with h | h
  · exact .inl fun n => toPortfolio_mem _ _ fun o ho => by
      have := h n o ho
      rcases o with ⟨a | a, _⟩ <;> simp_all
  · exact .inr fun n => toPortfolio_mem _ _ fun o ho => by
      have := h n o ho
      rcases o with ⟨a | a, _⟩ <;> simp_all

theorem value_bounds (hg : 0 < g) (hgu : g < u) (hu : u < 1) (h : Honest S) {ω : ℕ → Fate}
    {n m : ℕ} {b : ℚ}
    (floor : ∀ v ∈ (possible ω).atDay n, -b ≤ value u g S m ω (truth (pair id) v)) :
    -b ≤ value u g S m ω (rivals u g ω n) ∧ ∀ v ∈ (possible ω).atDay n,
      value u g S m ω (truth (pair id) v) ≤ value u g S m ω (rivals u g ω n) +
        (value u g S m ω (rivals u g ω n) + b) / low u g := by
  have hκ := low_mem hg hgu
  have yes (k) (hk : k < n) (e : ω k = .yes) :
      rivals u g ω n (.inl k) = 1 ∧ rivals u g ω n (.inr k) = 1 := by
    simp [rivals, quote, hk, e]
  have no (k) (hk : k < n) (e : ω k = .no) :
      rivals u g ω n (.inl k) = 0 ∧ rivals u g ω n (.inr k) = 0 := by
    simp [rivals, quote, hk, e]
  have free := rivals_mem hg hgu hu ω n
  rcases trades_side (u := u) (g := g) h ω with s | s
  · exact riches_le hκ (truth_inl id) (fun k hk e => (yes k hk e).1) (fun k hk e => (no k hk e).1)
      (fun k => (free k).2.2.1) s floor
  · exact riches_le hκ (truth_inr id) (fun k hk e => (yes k hk e).2) (fun k hk e => (no k hk e).2)
      (fun k => (free k).2.2.2) s floor

theorem copy_solvent {n : ℕ} {ω : ℕ → Fate} (h : Solvent u g S B n ω) :
    copy u g S B n ω = B + value u g S n ω (rivals u g ω n) := by
  cases n with
  | zero => simp [copy, value, worth]
  | succ n => rw [copy, ite_eq_left h]

theorem copy_known (h : Honest S) (n : ℕ) :
    ∀ ω ω', (∀ k < n, ω k = ω' k) → copy u g S B n ω = copy u g S B n ω' := by
  classical
  induction n with
  | zero => exact fun _ _ _ => rfl
  | succ n ih =>
    intro ω ω' e
    have e' : ∀ k < n, ω k = ω' k := fun k hk => e k (hk.trans n.lt_succ_self)
    rw [copy, copy, ih _ _ e', rivals_congr e, value_congr h e' le_rfl]
    exact if_congr (solvent_congr h e') rfl rfl

theorem copy_nonneg (hg : 0 < g) (hgu : g < u) (hu : u < 1) (h : Honest S) (n : ℕ)
    (ω : ℕ → Fate) : 0 ≤ copy u g S B n ω := by
  induction n with
  | zero => exact Nat.cast_nonneg B
  | succ n ih =>
    rw [copy]
    split_ifs with safe
    · have := (value_bounds hg hgu hu h (n := n + 1) (m := n + 1) (b := B) fun v hv =>
        safe n n.lt_succ_self v ((possible ω).anti n.le_succ hv)).1
      linarith
    · exact ih

theorem odds_nonneg (h0 : 0 < u) (h1 : u < 1) (o : Fate) : 0 ≤ odds u o := by
  cases o <;> simp only [odds] <;> linarith

theorem odds_sum (u : ℚ) : ∑ o, odds u o = 1 := by rw [sum_fate]; simp only [odds]; ring

/-- Today's trades are worth nothing at today's prices. -/
theorem value_today (n : ℕ) (ω : ℕ → Fate) :
    value u g S (n + 1) ω (rivals u g ω n) = value u g S n ω (rivals u g ω n) := by
  rw [value, worth, sum_range_succ, ← worth, ← value]
  simp

/-- The worth of fixed trades is not expected to change. -/
theorem value_fair (n : ℕ) (ω : ℕ → Fate) :
    ∑ o, odds u o * value u g S (n + 1) ω (rivals u g (Function.update ω n o) (n + 1)) =
      value u g S (n + 1) ω (rivals u g ω n) := by
  have fairP (φ) : ∑ o, odds u o * rivals u g (Function.update ω n o) (n + 1) φ =
      rivals u g ω n φ := by
    rcases φ with k | k
    · exact quote_fair _ _ ω n k
    · exact quote_fair _ _ ω n k
  simp only [value, worth, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  simp only [Finsupp.sum, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun φ _ => ?_
  rw [← fairP φ]
  calc _ = trades u g S ω d φ * (∑ o, odds u o * rivals u g (Function.update ω n o) (n + 1) φ -
        (∑ o, odds u o) * rivals u g ω d φ) := by
        rw [sum_mul, ← sum_sub_distrib, mul_sum]
        exact sum_congr rfl fun o _ => by ring
    _ = _ := by rw [odds_sum, one_mul]

theorem copy_fair (h : Honest S) (n : ℕ) (ω : ℕ → Fate) :
    ∑ o, odds u o * copy u g S B (n + 1) (Function.update ω n o) ≤ copy u g S B n ω := by
  classical
  have before (o) : ∀ k < n, Function.update ω n o k = ω k :=
    fun k hk => Function.update_of_ne hk.ne _ _
  have step (o) : copy u g S B (n + 1) (Function.update ω n o) =
      if Solvent u g S B (n + 1) ω then
        B + value u g S (n + 1) ω (rivals u g (Function.update ω n o) (n + 1))
      else copy u g S B n ω := by
    rw [copy, value_congr h (before o) le_rfl, copy_known h n _ _ (before o)]
    exact if_congr (solvent_congr h (before o)) rfl rfl
  simp only [step]
  by_cases safe : Solvent u g S B (n + 1) ω
  · simp only [safe, ite_true]
    rw [copy_solvent fun m hm => safe m (hm.trans n.lt_succ_self)]
    simp only [mul_add, sum_add_distrib, ← sum_mul, odds_sum, one_mul, value_fair, value_today]
    exact le_rfl
  · simp only [safe, ite_false]
    rw [← sum_mul, odds_sum, one_mul]

/-- If all copies of a trader stay bounded, then the market resists it. -/
theorem resists_of_copy (hg : 0 < g) (hgu : g < u) (hu : u < 1) (h : Honest S) {ω : ℕ → Fate}
    (bounded : ∀ B, ∃ C, ∀ n, copy u g S B n ω ≤ C) :
    Resists (possible ω) (pair id) (rivals u g ω) (S ω) := by
  rintro ⟨⟨b, hb⟩, high⟩
  obtain ⟨B, hB⟩ := exists_nat_ge b
  have safe (n) : Solvent u g S B n ω := fun m _ v hv =>
    (neg_le_neg hB).trans (hb m v hv)
  obtain ⟨C, hC⟩ := bounded B
  obtain ⟨N, v, hv, big⟩ := high (C + C / low u g)
  have top := (value_bounds hg hgu hu h (n := N) (m := N + 1) (b := B)
    fun v hv => safe (N + 1) N N.lt_succ_self v hv).2 v hv
  have big : C + C / low u g < value u g S (N + 1) ω (truth (pair id) v) := big
  have c := hC N
  rw [copy_solvent (safe N)] at c
  rw [value_today] at top
  have : (value u g S N ω (rivals u g ω N) + B) / low u g ≤ C / low u g :=
    div_le_div_of_nonneg_right (by linarith) (low_mem hg hgu).1.le
  linarith [(Nat.cast_nonneg B : (0 : ℚ) ≤ B)]

end Copy

/-! #### Gamblers who test the share of unanswered claims -/

section Test

/-- How a test bets: a small amount for or against "never". -/
def tilt (k : ℕ) : ℚ := if k % 2 = 0 then 1 / (k + 2) else -(1 / (k + 2))

theorem tilt_abs (k : ℕ) : |tilt k| = 1 / (k + 2) := by
  have : (0 : ℚ) < 1 / (k + 2) := by positivity
  simp only [tilt]; split
  · exact abs_of_pos this
  · rw [abs_neg, abs_of_pos this]

def excess (u : ℚ) (o : Fate) : ℚ := (if o = .never then 1 else 0) - u

def test (u : ℚ) (k n : ℕ) (ω : ℕ → Fate) : ℚ := ∏ j ∈ range n, (1 + tilt k * excess u (ω j))

variable {u : ℚ}

theorem tilt_small (h0 : 0 < u) (h1 : u < 1) (k : ℕ) (o : Fate) :
    |tilt k * excess u o| ≤ 1 / (k + 2) := by
  rw [abs_mul, tilt_abs]
  refine mul_le_of_le_one_right (by positivity) (abs_le.mpr ?_)
  simp only [excess]; split <;> constructor <;> linarith

theorem tilt_ge (h0 : 0 < u) (h1 : u < 1) (k : ℕ) (o : Fate) :
    -(1 / 2) ≤ tilt k * excess u o := by
  have : (1 : ℚ) / (k + 2) ≤ 1 / 2 :=
    one_div_le_one_div_of_le two_pos (by linarith [(Nat.cast_nonneg k : (0 : ℚ) ≤ k)])
  linarith [(abs_le.mp (tilt_small h0 h1 k o)).1]

theorem test_fair (k n : ℕ) (ω : ℕ → Fate) :
    ∑ o, odds u o * test u k (n + 1) (Function.update ω n o) = test u k n ω := by
  have step (o) : test u k (n + 1) (Function.update ω n o) =
      test u k n ω * (1 + tilt k * excess u o) := by
    simp only [test, prod_range_succ, Function.update_self]
    congr 1
    exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_range.mp hj).ne]
  simp only [step, sum_fate, odds, excess, reduceCtorEq, ite_false, ite_true]
  ring

theorem share_side (h0 : 0 < u) (h1 : u < 1) {ω : ℕ → Fate} {k : ℕ}
    (bounded : ∃ C, ∀ n, test u k n ω ≤ C) : ∃ C : ℚ, 0 ≤ C ∧ ∀ N : ℕ,
      tilt k / |tilt k| * ((#{n ∈ range N | ω n = .never} : ℚ) - u * N) ≤ |tilt k| * N + C := by
  obtain ⟨B, hB⟩ := bounded
  obtain ⟨C, hC⟩ := sum_le_log (t := fun j => tilt k * excess u (ω j))
    (fun j => tilt_ge h0 h1 k (ω j)) hB
  have a0 : 0 < |tilt k| := by rw [tilt_abs]; positivity
  refine ⟨|C| / |tilt k|, by positivity, fun N => ?_⟩
  have count : ∑ j ∈ range N, excess u (ω j) =
      (#{n ∈ range N | ω n = .never} : ℚ) - u * N := by
    simp only [excess, sum_sub_distrib, sum_boole, sum_const, card_range, nsmul_eq_mul]
    ring
  have sq : ∑ j ∈ range N, (tilt k * excess u (ω j)) ^ 2 ≤ N * |tilt k| ^ 2 := by
    have := sum_le_card_nsmul (range N) (fun j => (tilt k * excess u (ω j)) ^ 2) (|tilt k| ^ 2)
      fun j _ => by
        rw [← sq_abs (tilt k * _), tilt_abs k]
        exact pow_le_pow_left₀ (abs_nonneg _) (tilt_small h0 h1 k (ω j)) 2
    simpa using this
  have := hC N
  rw [sum_sub_distrib, ← mul_sum, count] at this
  rw [div_mul_eq_mul_div, div_le_iff₀ a0, add_mul, div_mul_cancel₀ _ a0.ne']
  linarith [le_abs_self C]

/-- If every test stays bounded, the share of unanswered claims is `u`. -/
theorem share_of_test (h0 : 0 < u) (h1 : u < 1) {ω : ℕ → Fate}
    (bounded : ∀ k, ∃ C, ∀ n, test u k n ω ≤ C) {ε : ℚ} (hε : 0 < ε) :
    ∃ C : ℚ, ∀ N : ℕ, |(#{n ∈ range N | ω n = .never} : ℚ) - u * N| ≤ ε * N + C := by
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  have fine (e : ℕ) (he : 2 * k ≤ e) (N : ℕ) : |tilt e| * N ≤ ε * N := by
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg N)
    rw [tilt_abs]
    refine le_trans (one_div_le_one_div_of_le (by positivity) ?_) hk.le
    have : (2 * k : ℚ) ≤ e := by exact_mod_cast he
    linarith [(Nat.cast_nonneg k : (0 : ℚ) ≤ k)]
  obtain ⟨C, C0, hC⟩ := share_side h0 h1 (bounded (2 * k))
  obtain ⟨D, D0, hD⟩ := share_side h0 h1 (bounded (2 * k + 1))
  have plus : tilt (2 * k) / |tilt (2 * k)| = 1 := by
    rw [div_eq_iff (by rw [tilt_abs]; positivity), one_mul, tilt_abs, tilt,
      ite_eq_left (by omega)]
  have minus : tilt (2 * k + 1) / |tilt (2 * k + 1)| = -1 := by
    rw [div_eq_iff (by rw [tilt_abs]; positivity), tilt_abs, tilt, ite_eq_right (by omega)]
    ring
  refine ⟨C + D, fun N => abs_le.mpr ⟨?_, ?_⟩⟩
  · have := hD N; rw [minus] at this; linarith [fine (2 * k + 1) (by omega) N]
  · have := hC N; rw [plus] at this; linarith [fine (2 * k) le_rfl N]

end Test

/-- **A smaller gap survives.** Let `0 < g < u < 1`, and take any countable family of honest
traders who each work in one market. They may trade every claim on every day, and use everything
known so far. Some course of events has a share `u` of unanswerable claims, and on it the two
markets resist the whole family. By `gap_rivals` they stay `g` apart on every new claim. -/
theorem gap_survives {u g : ℚ} (hg : 0 < g) (hgu : g < u) (hu : u < 1)
    (S : ℕ → (ℕ → Fate) → ExprStrategy (ℕ ⊕ ℕ) ℚ) (honest : ∀ i, Honest (S i)) :
    ∃ ω : ℕ → Fate, (∀ ε : ℚ, 0 < ε → ∃ C : ℚ, ∀ N : ℕ,
        |(#{n ∈ range N | ω n = .never} : ℚ) - u * N| ≤ ε * N + C) ∧
      Unit01 (rivals u g ω) ∧
      ∀ i, Resists (possible ω) (pair id) (rivals u g ω) (S i ω) := by
  have u0 : 0 < u := hg.trans hgu
  let M (j n : ℕ) (ω : ℕ → Fate) : ℚ := if j % 2 = 0 then test u (j / 2) n ω
    else copy u g (S (j / 2).unpair.1) (j / 2).unpair.2 n ω
  obtain ⟨ω, hω⟩ := steer (odds_nonneg u0 hu) (odds_sum u) M
    (fun j n ω ω' h => by
      simp only [M]; split
      · exact prod_congr rfl fun k hk => by rw [h k (mem_range.mp hk)]
      · exact copy_known (honest _) _ _ _ h)
    (fun j n ω => by
      simp only [M]; split
      · exact prod_nonneg fun k _ => by linarith [tilt_ge u0 hu (j / 2) (ω k)]
      · exact copy_nonneg hg hgu hu (honest _) _ _)
    (fun j n ω => by
      simp only [M]; split
      · exact (test_fair _ _ _).le
      · exact copy_fair (honest _) _ _)
  refine ⟨ω, fun ε hε => share_of_test u0 hu (fun k => ?_) hε, fun d φ => ?_, fun i =>
    resists_of_copy hg hgu hu (honest i) fun B => ?_⟩
  · obtain ⟨C, hC⟩ := hω (2 * k)
    refine ⟨C, fun n => ?_⟩
    have := hC n
    simp only [M] at this
    rwa [ite_eq_left (by omega), Nat.mul_div_cancel_left k two_pos] at this
  · rcases φ with k | k
    · exact (rivals_mem hg hgu hu ω d k).1
    · exact (rivals_mem hg hgu hu ω d k).2.1
  · obtain ⟨C, hC⟩ := hω (2 * Nat.pair i B + 1)
    refine ⟨C, fun n => ?_⟩
    have := hC n
    simp only [M] at this
    rwa [ite_eq_right (by omega), show (2 * Nat.pair i B + 1) / 2 = Nat.pair i B by omega,
      Nat.unpair_pair] at this

/-! ### Both halves about the same traders -/

/-- **A larger gap is punished by traders of the same kind.** Two honest traders work on every
course of events and against every pair of markets. -/
theorem honest_punish {a e : ℚ} (ha : 0 ≤ a) (hae : a < e) (he : e ≤ 1) :
    ∃ L R : (ℕ → Fate) → ExprStrategy (ℕ ⊕ ℕ) ℚ, Honest L ∧ Honest R ∧
      ∀ ω P, Unit01 P → Resists (possible ω) (pair id) P (L ω) →
        Resists (possible ω) (pair id) P (R ω) → ∃ C : ℚ, ∀ N,
          a * #{n ∈ range N | e ≤ |gap P id n|} ≤ #{n ∈ range N | ω n = .never} + C := by
  let ans (ω : ℕ → Fate) (n : ℕ) : Bool := ω n ≠ .never
  let real (ω : ℕ → Fate) : Set ℕ := {k | ω k = .yes}
  let S (me other : ℕ → ℕ ⊕ ℕ) (ω : ℕ → Fate) := careful id (ans ω)
    (fun n => truth id (real ω) n) ((e - a) / 4) ((a + e) / 2) ((e - a) / 2) me other
  have known (me other) (n) (ω ω' : ℕ → Fate) (h : ∀ k < n, ω k = ω' k) :
      (S me other ω).day n = (S me other ω').day n := by
    refine careful_honest _ _ _ _ _ _ _ _ n fun i hi => ⟨by simp only [ans, h i hi], fun _ => ?_⟩
    have : i ∈ real ω ↔ i ∈ real ω' := by simp only [real, Set.mem_ofPred_eq, h i hi]
    by_cases k : i ∈ real ω
    · simp [truth, pays, k, this.mp k]
    · have k' : i ∉ real ω' := fun h => k (this.mpr h)
      simp [truth, pays, k, k']
  refine ⟨S .inl .inr, S .inr .inl, ⟨known _ _, fun ω => .inl fun n o ho => ?_⟩,
    ⟨known _ _, fun ω => .inr fun n o ho => ?_⟩, fun ω P u l r => ?_⟩
  · rw [List.mem_singleton.mp ho]; rfl
  · rw [List.mem_singleton.mp ho]; rfl
  have live (n) : real ω ∈ (possible ω).atDay n := fun k _ => ⟨fun h => h, fun h h' => by
    have h' : ω k = .yes := h'
    rw [h] at h'; exact absurd h' (by decide)⟩
  have settled (n) (hn : ans ω n) (v) (hv : v ∈ (possible ω).atDay (n + 1)) :
      truth id v (id n) = truth id (real ω) (id n) := by
    have fate := hv n n.lt_succ_self
    have fate' := live (n + 1) n n.lt_succ_self
    rcases e : ω n with _ | _ | _
    · have a : n ∈ v := fate.1 e
      have b : n ∈ real ω := fate'.1 e
      simp [truth, pays, a, b]
    · have a : n ∉ v := fate.2 e
      have b : n ∉ real ω := fate'.2 e
      simp [truth, pays, a, b]
    · simp [ans, e] at hn
  obtain ⟨C, hC⟩ := gap_punished id (ans ω) P live settled ha hae he u l r
  exact ⟨C, fun N => by simpa [ans] using hC N⟩

/-- **The gap cannot stay above the share of unanswered claims.** If that share is at most
`v < e`, then two honest traders force the prices closer than `e` again and again. -/
theorem honest_close {v e : ℚ} (hv : 0 ≤ v) (hve : v < e) (he : e ≤ 1) :
    ∃ L R : (ℕ → Fate) → ExprStrategy (ℕ ⊕ ℕ) ℚ, Honest L ∧ Honest R ∧
      ∀ ω P, Unit01 P → Resists (possible ω) (pair id) P (L ω) →
        Resists (possible ω) (pair id) P (R ω) →
        (∃ D : ℚ, ∀ N : ℕ, (#{n ∈ range N | ω n = .never} : ℚ) ≤ v * N + D) →
        ∃ᶠ n in atTop, |gap P id n| < e := by
  obtain ⟨L, R, hL, hR, h⟩ := honest_punish (a := (v + e) / 2) (e := e)
    (by linarith) (by linarith) he
  refine ⟨L, R, hL, hR, fun ω P u l r ⟨D, hD⟩ => ?_⟩
  obtain ⟨C, hC⟩ := h ω P u l r
  by_contra far
  obtain ⟨m, hm⟩ := eventually_atTop.mp (not_frequently.mp far)
  have many (N : ℕ) : (N : ℚ) - m ≤ #{n ∈ range N | e ≤ |gap P id n|} := by
    have : Ico m N ⊆ {n ∈ range N | e ≤ |gap P id n|} := fun n hn => by
      obtain ⟨a, b⟩ := mem_Ico.mp hn
      exact mem_filter.mpr ⟨mem_range.mpr b, not_lt.mp (hm n a)⟩
    have := card_le_card this
    rw [Nat.card_Ico] at this
    have : (N : ℚ) ≤ #{n ∈ range N | e ≤ |gap P id n|} + m := by
      exact_mod_cast (by omega : N ≤ #{n ∈ range N | e ≤ |gap P id n|} + m)
    linarith
  obtain ⟨N, hN⟩ := exists_nat_gt ((C + D + (v + e) / 2 * m) / ((e - v) / 2))
  rw [div_lt_iff₀ (by linarith)] at hN
  have := mul_le_mul_of_nonneg_left (many N) (by linarith : 0 ≤ (v + e) / 2)
  linarith [hC N, hD N]

/-! ### What the gap is about -/

/-- The price of a new claim has two parts. The chance that it will be answered yes is the same in
both markets. They differ only about claims that are never answered. -/
theorem quote_new (u s : ℚ) (ω : ℕ → Fate) (n : ℕ) :
    quote u s ω n n = odds u .yes + odds u .never * s := by
  simp [quote, odds]

/-- What a claim may say about question `k`: that it is true, or what becomes of it by the next
day. -/
inductive Claim | isTrue (k : ℕ) | seen (o : Fate) (k : ℕ)

/-- A world has the true questions and what becomes of each question. -/
abbrev Full := Set ℕ × (ℕ → Fate)

def Claim.holds (v : Full) : Set Claim :=
  {c | match c with
    | .isTrue k => k ∈ v.1
    | .seen o k => v.2 k = o}

/-- A world is possible until something is seen that contradicts it. Answers are correct. -/
def seeing (ω : ℕ → Fate) : WorldStream Full where
  atDay n := {v | (∀ k < n, v.2 k = ω k) ∧ ∀ k, (v.2 k = .yes → k ∈ v.1) ∧ (v.2 k = .no → k ∉ v.1)}
  anti _ _ h _ hv := ⟨fun k hk => hv.1 k (hk.trans_le h), hv.2⟩

/-- Whether a given answer arrives is settled by the next day, also for unanswered questions. -/
theorem seen_settles (ω : ℕ → Fate) (o : Fate) :
    Settles (seeing ω) Claim.holds (.seen o) (· + 1) ({k | ω k = .yes}, ω) where
  live n := ⟨fun _ _ => rfl, fun k => ⟨fun h => h, fun h h' => by
    have h' : ω k = .yes := h'
    exact absurd (h.symm.trans h') (by decide)⟩⟩
  late n := n.lt_succ_self
  settled n v hv := by
    have : Claim.seen o n ∈ Claim.holds v ↔
        Claim.seen o n ∈ Claim.holds ({k | ω k = .yes}, ω) := by
      change v.2 n = o ↔ ω n = o
      rw [hv.1 n n.lt_succ_self]
    by_cases h : Claim.seen o n ∈ Claim.holds v
    · simp [truth, pays, h, this.mp h]
    · have h' : Claim.seen o n ∉ Claim.holds ({k | ω k = .yes}, ω) := fun h' => h (this.mpr h')
      simp [truth, pays, h, h']

/-- **Two strong reasoners who watch each other agree on what will be seen.** Take the claims "by
tomorrow the answer to today's question is yes", or no, or has not come. The squared price
differences have a finite total, for every share of unanswered questions. The two traders who
force this are honest by `bettor_honest`. -/
theorem seen_agreement (ω : ℕ → Fate) (o : Fate) {P : Market (Claim ⊕ Claim) ℚ} (u : Unit01 P)
    (r : Watched (seeing ω) Claim.holds (.seen o) (· + 1) ({k | ω k = .yes}, ω)
      (s := fun _ => .const 1) (fun _ => Nat.zero_le _) P) :
    ∃ B, ∀ N, ∑ n ∈ range N, gap P (.seen o) n ^ 2 ≤ B :=
  prompt_agreement (seen_settles ω o) u r

end Rati.LogicalInduction.Gap

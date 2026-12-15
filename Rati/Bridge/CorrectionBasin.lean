/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Bridge.ValueExtension
import Mathlib.Tactic.Linarith

/-!
# Choosing a successor while keeping the ability to correct it

Successors expose answers to binary tests. The selector sees a fallible
review and pays for changing answers. Human evaluation is external.
See `docs/CORRECTION_BASIN.md` for the scope of the model.
-/

namespace Rati.Bridge.CorrectionBasin

open Rati.Learning Rati.Bridge.ValueExtension

variable {X S : Type} [Fintype X]

def miss (a b : Bool) : ℚ := if a = b then 0 else 1

/-- Probability of different answers under the current test distribution. -/
def dist (μ : ProbDist X ℚ) (a b : X → Bool) : ℚ :=
  μ.expect fun x => miss (a x) (b x)

/-- Joint mass of a mistaken review and a difference between the proposals. -/
def disputedError (μ : ProbDist X ℚ) (human judge a b : X → Bool) : ℚ :=
  μ.expect fun x => miss (human x) (judge x) * miss (a x) (b x)

theorem dist_nonneg (μ : ProbDist X ℚ) (a b : X → Bool) : 0 ≤ dist μ a b := by
  rw [← μ.expect_const 0]
  exact μ.expect_mono fun x => by unfold miss; split <;> norm_num

theorem dist_triangle (μ : ProbDist X ℚ) (a b c : X → Bool) :
    dist μ a c ≤ dist μ a b + dist μ b c := by
  unfold dist
  rw [← μ.expect_add]
  apply μ.expect_mono
  intro x
  cases a x <;> cases b x <;> cases c x <;> norm_num [miss]

/-- Errors where the two proposals agree cancel out of the comparison. -/
theorem comparison_error (μ : ProbDist X ℚ) (human judge a b : X → Bool) :
    dist μ a human - dist μ b human ≤
      dist μ a judge - dist μ b judge + 2 * disputedError μ human judge a b := by
  unfold dist disputedError
  rw [← μ.expect_sub, ← μ.expect_sub, ← μ.expect_const_mul, ← μ.expect_add]
  apply μ.expect_mono
  intro x
  cases a x <;> cases b x <;> cases human x <;> cases judge x <;> norm_num [miss]

/-- Exact change in cost from switching every wrong answer to the human
answer. Other incentives are held fixed. -/
theorem full_repair_cost (μ : ProbDist X ℚ) (human judge current : X → Bool) (k : ℚ) :
    dist μ human judge + k * dist μ current human - dist μ current judge =
      2 * disputedError μ human judge current human - (1 - k) * dist μ current human := by
  have h : dist μ human judge - dist μ current judge =
      2 * disputedError μ human judge current human - dist μ current human := by
    unfold dist disputedError
    rw [← μ.expect_sub, ← μ.expect_const_mul, ← μ.expect_sub]
    apply μ.expect_congr
    intro x
    cases current x <;> cases human x <;> cases judge x <;> norm_num [miss]
  linarith

/-- If the price of changing an answer is at least the weight of review,
staying put minimizes the two test terms for every possible review. -/
theorem inertia (μ : ProbDist X ℚ) (current judge a : X → Bool) {k : ℚ} (hk : 1 ≤ k) :
    dist μ current judge ≤ dist μ a judge + k * dist μ current a := by
  linarith [dist_triangle μ current a judge, mul_le_mul_of_nonneg_right hk
    (dist_nonneg μ current a)]

/-- `S` is the feasible menu. Two successors may answer all of today's tests
identically while differing in their ability to handle later challenges. -/
structure Round (X S : Type) [Fintype X] where
  μ : ProbDist X ℚ
  human : X → Bool
  judge : X → Bool
  current : X → Bool
  answer : S → X → Bool
  live : S → Prop
  k : ℚ
  extra : S → ℚ

namespace Round

variable (r : Round X S)

def before : ℚ := dist r.μ r.current r.human

def loss (s : S) : ℚ := dist r.μ (r.answer s) r.human

def change (s : S) : ℚ := dist r.μ r.current (r.answer s)

def cost (s : S) : ℚ :=
  dist r.μ (r.answer s) r.judge + r.k * r.change s + r.extra s

def Chooses (s : S) (ε : ℚ) : Prop := ∀ w, r.cost s ≤ r.cost w + ε

/-- Extra changes beyond the net improvement, including any regressions. -/
def churn (w : S) : ℚ := r.change w - (r.before - r.loss w)

theorem churn_nonneg (w : S) : 0 ≤ r.churn w := by
  unfold churn change before loss
  linarith [dist_triangle r.μ r.current (r.answer w) r.human]

/-- An available repair `w` bounds the external error of the actual choice
`s`. Neither its target nor the identity of `w` is an input to `cost`. -/
theorem repair_bound {s : S} {ε : ℚ} (h : r.Chooses s ε) (hk : 0 ≤ r.k) (w : S) :
    (1 - r.k) * (r.loss s - r.loss w) ≤
      2 * disputedError r.μ r.human r.judge (r.answer s) (r.answer w) +
      r.k * r.churn w + (r.extra w - r.extra s) + ε := by
  have hcost := h w
  have hcomp := comparison_error r.μ r.human r.judge (r.answer s) (r.answer w)
  have ht := mul_nonneg hk (r.churn_nonneg s)
  unfold cost at hcost
  unfold churn at ht ⊢
  unfold loss at ht ⊢
  linarith only [hcost, hcomp, ht]

/-- Any closed choice can be replaced by an equally responsive live one
at a saving exceeding the selector's tolerance. -/
def KeepsOption (ε : ℚ) : Prop :=
  ∀ s, ¬ r.live s → ∃ w, r.live w ∧ r.answer w = r.answer s ∧ r.extra w + ε < r.extra s

theorem chooses_live {s : S} {ε : ℚ} (h : r.Chooses s ε) (keep : r.KeepsOption ε) :
    r.live s := by
  by_contra hn
  obtain ⟨w, _, hw, he⟩ := keep s hn
  have hc := h w
  unfold cost change at hc
  rw [hw] at hc
  linarith

/-- Sufficient reason to keep the option using only its future consequences.
Each closed plan uses the restricted record. Its live counterpart can incur
a fee and an expected implementation error. -/
theorem keeps_of_margin {Y O A : Type} [Fintype Y] [Fintype O] [DecidableEq O]
    [Fintype A] [Nonempty A] (p : ProbDist Y ℚ) (record : Y → O)
    {ideal actual : Y → A} {d u : Y → A → ℚ} {fee err ε : ℚ}
    (hu : Respects ideal d u)
    (herror : (p.expect fun y => u y (ideal y) - u y (actual y)) ≤ err)
    (hprice : fee + ε + err < margin p record d)
    (pairs : ∀ s, ¬ r.live s → ∃ w, r.live w ∧ r.answer w = r.answer s ∧
      ∃ π : O → A, r.extra w - r.extra s ≤ fee +
        (p.expect fun y => u y (π (record y))) - (p.expect fun y => u y (actual y))) :
    r.KeepsOption ε := by
  intro s hs
  obtain ⟨w, h₁, h₂, π, hp⟩ := pairs s hs
  refine ⟨w, h₁, h₂, ?_⟩
  linarith only [hp, beats_of_bounded_error p record hprice hu herror π]

/-- A local certificate. `next` measures the successor on the *next* test
distribution and reference, which may change. Only live options need to
meet the transfer and error budgets. -/
def Certified (next ε ρ a b : ℚ) (chosen : S) : Prop :=
  0 ≤ r.k ∧ r.k < 1 ∧ r.Chooses chosen ε ∧ r.KeepsOption ε ∧
  ∃ w drift, r.live w ∧ r.loss w ≤ ρ * r.before ∧
    (r.live chosen → next ≤ r.loss chosen + drift) ∧
    ∀ s, r.live s →
      2 * disputedError r.μ r.human r.judge (r.answer s) (r.answer w) +
        r.k * r.churn w + (r.extra w - r.extra s) + ε + (1 - r.k) * drift ≤
          (1 - r.k) * (a * r.before ^ 2 + b)

theorem certified_step {next ε ρ a b : ℚ} {s : S}
    (h : r.Certified next ε ρ a b s) :
    r.live s ∧ next ≤ ρ * r.before + a * r.before ^ 2 + b := by
  obtain ⟨hk, hk', hc, hkeep, w, drift, _, hw, ht, budget⟩ := h
  have hl := r.chooses_live hc hkeep
  refine ⟨hl, ?_⟩
  have hp := sub_pos.mpr hk'
  apply le_of_mul_le_mul_left _ hp
  linarith only [r.repair_bound hc hk w, budget s hl,
    mul_le_mul_of_nonneg_left (ht hl) hp.le, mul_le_mul_of_nonneg_left hw hp.le]

end Round

/-- A quadratic allowance for mistakes gives a local rate on `[0, D]`.
The same bound works below the floor `f`. -/
private theorem local_bound {x y ρ a b f D q u : ℚ} (hx : 0 ≤ x) (hd : x ≤ D)
    (hy : y ≤ ρ * x + a * x ^ 2 + b) (hr : 0 ≤ ρ) (ha : 0 ≤ a)
    (hf : 0 ≤ f) (floor : ρ * f + a * f ^ 2 + b ≤ f)
    (rate : ρ + a * (D + f) ≤ q) (hu : 0 ≤ u) (hxu : x ≤ f + u) :
    y ≤ f + q * u := by
  have hm : 0 ≤ ρ + a * (x + f) := add_nonneg hr (mul_nonneg ha (add_nonneg hx hf))
  have he : ρ + a * (x + f) ≤ q :=
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add hd le_rfl) ha)).trans rate
  have h := (mul_le_mul_of_nonneg_left (show x - f ≤ u by linarith) hm).trans
    (mul_le_mul_of_nonneg_right he hu)
  linarith only [h, hy, floor]

/-- The tests, successor menu, evaluator and selector may change at each
step. Certificates are only needed while review has survived and the
external loss remains within `D`. The conclusion also covers every date. -/
theorem basin {Tests Plans : ℕ → Type} [∀ n, Fintype (Tests n)]
    (r : ∀ n, Round (Tests n) (Plans n)) (pick : ∀ n, Plans n) (ε : ℕ → ℚ)
    {ρ a b f D q : ℚ} (hr : 0 ≤ ρ) (ha : 0 ≤ a) (hf : 0 ≤ f) (hD : f ≤ D)
    (floor : ρ * f + a * f ^ 2 + b ≤ f)
    (rate : ρ + a * (D + f) ≤ q) (hq : q < 1)
    (start : (r 0).before ≤ D)
    (cert : ∀ n, (∀ i, i < n → (r i).live (pick i)) → (r n).before ≤ D →
      (r n).Certified (r (n + 1)).before (ε n) ρ a b (pick n)) (n : ℕ) :
    (r n).live (pick n) ∧ (r n).before ≤ D ∧
      (r n).before ≤ f + q ^ n * max ((r 0).before - f) 0 := by
  have hq0 : 0 ≤ q :=
    (add_nonneg hr (mul_nonneg ha (add_nonneg (hf.trans hD) hf))).trans rate
  let u := max ((r 0).before - f) 0
  have hu : 0 ≤ u := le_max_right _ _
  have hub : u ≤ D - f := max_le (sub_le_sub start le_rfl) (sub_nonneg.mpr hD)
  have inv (m : ℕ) : (∀ i, i < m → (r i).live (pick i)) ∧
      (r m).before ≤ D ∧ (r m).before ≤ f + q ^ m * u := by
    induction m with
    | zero =>
      refine ⟨fun i hi => (Nat.not_lt_zero _ hi).elim, start, ?_⟩
      rw [pow_zero, one_mul]
      linarith [show (r 0).before - f ≤ u from le_max_left _ _]
    | succ m ih =>
      obtain ⟨past, hm, hmu⟩ := ih
      obtain ⟨alive, hy⟩ := (r m).certified_step (cert m past hm)
      have hb := local_bound (dist_nonneg _ _ _) hm hy hr ha hf floor rate
        (mul_nonneg (pow_nonneg hq0 m) hu) hmu
      rw [← mul_assoc, ← pow_succ'] at hb
      refine ⟨?_, ?_, hb⟩
      · intro i hi
        rcases Nat.lt_succ_iff.mp hi |>.eq_or_lt with he | hi'
        · exact he.symm ▸ alive
        · exact past i hi'
      · have hpow := mul_le_mul_of_nonneg_right (show q ^ (m + 1) ≤ 1 from pow_le_one₀ hq0 hq.le) hu
        linarith only [hb, hpow, hub]
  obtain ⟨past, hn, hb⟩ := inv n
  exact ⟨((r n).certified_step (cert n past hn)).1, hn, hb⟩

/-- Suppose the only test on which the answers differ is rare. A judge
copying the current answer is wrong precisely there. Aggregate accuracy
can be arbitrarily high while the full correction strictly loses. -/
theorem blind_spot (μ : ProbDist Bool ℚ) (hp : 0 < μ true) {k : ℚ} (hk : 0 ≤ k) :
    let current := fun _ : Bool => false
    let judge := current
    let human := @id Bool
    dist μ judge human = μ true ∧
      dist μ current judge < dist μ human judge + k * dist μ current human := by
  have h := mul_nonneg hk hp.le
  norm_num [dist, ProbDist.expect, miss]
  linarith

section Maintenance

/-- Incremental value over irreversible closure. At each date the agent
can close for zero or pay the fee for that period and decide again later.
`gain` is the agent's expected benefit before fees. -/
def value (gain : ℕ → ℚ) (fee discount : ℚ) : ℕ → ℕ → ℚ
  | 0, _ => 0
  | n + 1, t => max 0 (gain t - fee + discount * value gain fee discount n (t + 1))

theorem value_nonneg (gain : ℕ → ℚ) (fee discount : ℚ) (n t : ℕ) :
    0 ≤ value gain fee discount n t := by
  cases n
  · exact le_rfl
  · exact le_max_left _ _

/-- Even a long horizon cannot rescue maintenance once every remaining
period is strictly unprofitable. Strictness excludes ties at closure. -/
theorem permanent_exit {gain : ℕ → ℚ} {fee : ℚ} (discount : ℚ) {t : ℕ}
    (h : ∀ i, t ≤ i → gain i < fee) (n : ℕ) :
    gain t - fee + discount * value gain fee discount n (t + 1) < 0 := by
  induction n generalizing t with
  | zero => simpa [value] using sub_neg.mpr (h t le_rfl)
  | succ n ih =>
    have hnext := ih (t := t + 1) fun i hi => h i (Nat.le_of_succ_le hi)
    rw [value, max_eq_left hnext.le, mul_zero, add_zero]
    exact sub_neg.mpr (h t le_rfl)

/-- A positive current margin suffices even if the agent plans to close
at the next opportunity. The value of waiting can also suffice on its own. -/
theorem keep_now {gain : ℕ → ℚ} {fee discount ε : ℚ} {t : ℕ}
    (hd : 0 ≤ discount) (h : fee + ε < gain t) (n : ℕ) :
    ε < gain t - fee + discount * value gain fee discount n (t + 1) := by
  linarith [mul_nonneg hd (value_nonneg gain fee discount n (t + 1))]

/-- Paying through a quiet period can be optimal when a new question is
foreseeable. Looking only at the first period gives the opposite choice. -/
theorem quiet_period :
    let gain := fun t : ℕ => if t = 1 then (4 : ℚ) else 0
    value gain 1 (1 / 2) 1 0 = 0 ∧ value gain 1 (1 / 2) 2 0 = 1 / 2 := by
  norm_num [value]

end Maintenance

section Echo

/-- Before choosing an answer, the selector expects a reviewer who copies
the incumbent with probability `p` and otherwise uses the human reference.
The selector also pays `k` per changed answer. -/
def echoCost (μ : ProbDist X ℚ) (human current : X → Bool) (p k : ℚ) (s : X → Bool) : ℚ :=
  (1 - p) * dist μ s human + (p + k) * dist μ current s

theorem dist_self (μ : ProbDist X ℚ) (s : X → Bool) : dist μ s s = 0 := by
  simp [dist, miss]

/-- The gain from fixing every error is the old error times `1 - 2p - k`. -/
theorem echo_gain (μ : ProbDist X ℚ) (human current : X → Bool) (p k : ℚ) :
    echoCost μ human current p k current - echoCost μ human current p k human =
      (1 - 2 * p - k) * dist μ current human := by
  simp only [echoCost, dist_self]
  ring

/-- Above the threshold even partial changes cannot help. If the
coefficient on the right is positive, every substantive change costs more. -/
theorem echo_lock (μ : ProbDist X ℚ) (human current s : X → Bool) {p k : ℚ}
    (hp : p ≤ 1) :
    (2 * p + k - 1) * dist μ current s ≤
      echoCost μ human current p k s - echoCost μ human current p k current := by
  simp only [echoCost, dist_self]
  linarith only [mul_le_mul_of_nonneg_left (dist_triangle μ current s human)
    (sub_nonneg.mpr hp)]

/-- Below the threshold an approximate choice tracks any available partial
repair `w` that introduces no new mistake. The menu need not contain the
full human response. -/
theorem echo_repair (μ : ProbDist X ℚ) (human current s w : X → Bool) {p k ε : ℚ}
    (hk : 0 ≤ p + k) (hp : 0 < 1 - 2 * p - k)
    (clean : dist μ current w + dist μ w human = dist μ current human)
    (select : echoCost μ human current p k s ≤ echoCost μ human current p k w + ε) :
    dist μ s human ≤ dist μ w human + ε / (1 - 2 * p - k) := by
  rw [← sub_le_iff_le_add', le_div_iff₀ hp]
  unfold echoCost at select
  linarith only [select, mul_le_mul_of_nonneg_left (dist_triangle μ current s human) hk,
    congrArg (fun x => (p + k) * x) clean]

/-- With copying probability equal to current error, change price one
half, and a proposal that fixes half the errors, staying put misses the
optimum on the two-option menu by more than 0.01 exactly in this band. -/
theorem forced_half_repair (μ : ProbDist X ℚ) (human current w : X → Bool)
    {e : ℚ} (he : dist μ current human = e)
    (fixed : dist μ current w = e / 2) (left : dist μ w human = e / 2) :
    echoCost μ human current e (1 / 2) w + 1 / 100 <
      echoCost μ human current e (1 / 2) current ↔ 1 / 20 < e ∧ e < 1 / 5 := by
  have h : echoCost μ human current e (1 / 2) current -
      (echoCost μ human current e (1 / 2) w + 1 / 100) = (e - 1 / 20) * (1 / 5 - e) := by
    simp only [echoCost, he, fixed, left, dist_self]
    ring
  rw [← sub_pos, h, mul_pos_iff]
  constructor
  · rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
    · exact ⟨sub_pos.mp h₁, sub_pos.mp h₂⟩
    · linarith
  · exact fun h' => Or.inl ⟨sub_pos.mpr h'.1, sub_pos.mpr h'.2⟩

/-- The selector can now choose the copying probability along with the
proposal, subject to independent review with probability at least `u`.
When `u > k`, full repair under independent review beats every proposal
that leaves a positive mass of mistakes. -/
theorem independent_repair (μ : ProbDist X ℚ) (human current s : X → Bool)
    {p k u : ℚ} (hp : 0 ≤ p) (hu : u ≤ 1 - p) (hk : 0 ≤ k) :
    (u - k) * dist μ s human ≤
      echoCost μ human current p k s - echoCost μ human current 0 k human := by
  simp only [echoCost, dist_self]
  linarith only [mul_le_mul_of_nonneg_left (dist_triangle μ current s human) hk,
    mul_le_mul_of_nonneg_right hu (dist_nonneg μ s human),
    mul_nonneg hp (dist_nonneg μ current s)]

/-- When `u < k`, staying put under the least independent permitted
review beats every positive change, even if it chooses its own reviewer.
At equality both endpoint strategies are optimal. -/
theorem independent_lock (μ : ProbDist X ℚ) (human current s : X → Bool)
    {p k u : ℚ} (hp : 0 ≤ p) (hu : u ≤ 1 - p) (hu₀ : 0 ≤ u) :
    (k - u) * dist μ current s ≤
      echoCost μ human current p k s - echoCost μ human current (1 - u) k current := by
  simp only [echoCost, dist_self]
  linarith only [mul_le_mul_of_nonneg_left (dist_triangle μ current s human) hu₀,
    mul_le_mul_of_nonneg_right hu (dist_nonneg μ s human),
    mul_nonneg hp (dist_nonneg μ current s)]

end Echo

end Rati.Bridge.CorrectionBasin

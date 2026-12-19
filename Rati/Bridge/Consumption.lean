/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
module

public import Rati.Bridge.LifetimeRegret
public import Rati.Physics.StreamClock
public import Mathlib.Analysis.PSeries

/-!
# Finite memory for a depleting opportunity

Buying changes the value of the next purchase. Compare whole action
sequences on the same price stream, keeping separate purchase counts.
See `docs/LIFETIME_REGRET.md`.
-/

@[expose] public section

namespace Rati.Bridge.LifetimeRegret.Consumption

open Filter Rati.Physics

variable {M : Type}

abbrev Buyer (M : Type) := Controller M ℝ Bool

/-- The price is relative to a constant baseline value. A negative
relative price means that even the baseline makes the offer worthwhile. -/
def market (r : ℕ → ℝ) : World ℕ ℝ Bool ℝ where
  pay i p b := if b then r i - p else 0
  move i _ b := if b then i + 1 else i

def Guarantees (r : ℕ → ℝ) (C : Buyer M) (B : ℝ) : Prop :=
  ((market r).compare C).Bounded (0, 0, C.start) B

def pool (r : ℕ → ℝ) (n : ℕ) := ∑ i ∈ Finset.range n, r i

@[simp] theorem pool_zero (r : ℕ → ℝ) : pool r 0 = 0 := by simp [pool]

theorem pool_succ (r : ℕ → ℝ) (n : ℕ) : pool r (n + 1) = pool r n + r n :=
  Finset.sum_range_succ _ _

theorem pool_mono {r : ℕ → ℝ} (pos : ∀ i, 0 ≤ r i) : Monotone (pool r) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [pool_succ]
  exact le_add_of_nonneg_right (pos n)

/-- Count purchases on a constant-price run, allowing intervening skips. -/
def buys (C : Buyer M) (p : ℝ) (m : M) : ℕ → ℕ
  | 0 => 0
  | t + 1 => buys C p (C.update m p) t + if C.act m p then 1 else 0

private theorem buys_le (C : Buyer M) (p : ℝ) (m : M) (t : ℕ) : buys C p m t ≤ t := by
  induction t generalizing m with
  | zero => exact le_rfl
  | succ t ih =>
    rw [buys]
    specialize ih (C.update m p)
    split <;> omega

private theorem buys_add (C : Buyer M) (p : ℝ) (m : M) (t u : ℕ) :
    buys C p m (t + u) = buys C p m t + buys C p ((fun s => C.update s p)^[t] m) u := by
  induction t generalizing m with
  | zero => simp [buys]
  | succ t ih =>
    rw [Nat.succ_add, buys, buys, ih, Function.iterate_succ_apply]
    omega

/-- If purchases ever stop on a constant input, the last purchase
happens before the first repeated state. -/
theorem buys_lt_card [Fintype M] (C : Buyer M) (p : ℝ) (m : M)
    (finite : BddAbove (Set.range (buys C p m))) (t : ℕ) :
    buys C p m t < Fintype.card M := by
  obtain ⟨j, hj⟩ := Nat.sSup_mem (Set.range_nonempty (buys C p m)) finite
  have top (u : ℕ) : buys C p m u ≤ buys C p m j := by
    rw [hj]
    exact le_csSup finite (Set.mem_range_self u)
  obtain ⟨i, hi, hit⟩ := Stream.Reader.short_run (fun s => C.update s p) m j
  have still := top (j + t)
  rw [buys_add, ← hit] at still
  have later := buys_add C p m i t
  have earlier := buys_add C p m t i
  rw [Nat.add_comm t i] at earlier
  have := buys_le C p m i
  omega

/-- Net return for n purchases at one fixed price. -/
def net (r : ℕ → ℝ) (p : ℝ) (n : ℕ) := pool r n - n * p

@[simp] theorem net_zero (r : ℕ → ℝ) (p : ℝ) : net r p 0 = 0 := by simp [net]

theorem net_succ (r : ℕ → ℝ) (p : ℝ) (n : ℕ) :
    net r p (n + 1) = net r p n + (r n - p) := by
  simp only [net, pool_succ, Nat.cast_succ]
  ring

private theorem balance (r : ℕ → ℝ) (p : ℝ) (C : Buyer M) (b : Bool)
    (i j : ℕ) (m : M) (t : ℕ) :
    ((market r).compare C).total (i, j, m) (List.replicate t (p, b)) =
      (net r p (j + if b then t else 0) - net r p j) -
      (net r p (i + buys C p m t) - net r p i) := by
  induction t generalizing i j m with
  | zero => simp [Process.total, buys]
  | succ t ih =>
    rw [List.replicate_succ, Process.total, buys]
    change ((if b then r j - p else 0) - (if C.act m p then r i - p else 0)) +
      ((market r).compare C).total ((if C.act m p then i + 1 else i),
        (if b then j + 1 else j), C.update m p) (List.replicate t (p, b)) = _
    cases b <;> cases ha : C.act m p <;> simp only [Bool.false_eq_true, ↓reduceIte,
      Nat.add_zero, ih, net_succ, Nat.add_succ, Nat.succ_add] <;> ring

theorem constant_price (r : ℕ → ℝ) (p : ℝ) (C : Buyer M) (b : Bool) (t : ℕ) :
    ((market r).compare C).total (0, 0, C.start) (List.replicate t (p, b)) =
      net r p (if b then t else 0) - net r p (buys C p C.start t) := by
  simpa using balance r p C b 0 0 C.start t

/-- Even testing just two alternatives at every fixed positive price
is enough for the lower bound. -/
def FixedTests (r : ℕ → ℝ) (C : Buyer M) (B : ℝ) : Prop :=
  ∀ p : ℝ, 0 < p → ∀ (b : Bool) (t : ℕ),
    net r p (if b then t else 0) - net r p (buys C p C.start t) ≤ B

theorem Guarantees.fixed {r : ℕ → ℝ} {C : Buyer M} {B : ℝ} (h : Guarantees r C B) :
    FixedTests r C B := by
  intro p _ b t
  rw [← constant_price]
  exact h _

variable {r : ℕ → ℝ} {C : Buyer M} {B : ℝ}

/-- At each positive price, unboundedly many purchases would lose
arbitrarily much to refusing everything. -/
theorem FixedTests.stop (h : FixedTests r C B) (pos : ∀ i, 0 ≤ r i)
    (fade : Tendsto r atTop (nhds 0)) {p : ℝ} (hp : 0 < p) :
    BddAbove (Set.range (buys C p C.start)) := by
  obtain ⟨k, hk⟩ := eventually_atTop.1 (fade.eventually (gt_mem_nhds (half_pos hp)))
  have cap (i : ℕ) : pool r i ≤ pool r k + i * (p / 2) := by
    induction i with
    | zero => simpa using (pool_mono pos (Nat.zero_le k))
    | succ i ih =>
      by_cases early : i < k
      · exact (pool_mono pos early).trans (le_add_of_nonneg_right (by positivity))
      · rw [pool_succ, Nat.cast_succ]
        linarith only [ih, hk i (le_of_not_gt early)]
  obtain ⟨N, hN⟩ := exists_nat_gt ((pool r k + B) / (p / 2))
  refine ⟨N, ?_⟩
  rintro _ ⟨t, rfl⟩
  have low := h p hp false t
  simp only [Bool.false_eq_true, ↓reduceIte, net, pool_zero, Nat.cast_zero] at low
  apply Nat.cast_le (α := ℝ) |>.mp
  apply le_of_lt
  apply lt_of_mul_lt_mul_right _ (half_pos hp).le
  linarith only [low, cap (buys C p C.start t), (div_lt_iff₀ (half_pos hp)).mp hN]

/-- With m states the entire marginal value after the first m-1 uses
is a lower bound on the worst lifetime regret. -/
theorem FixedTests.tail [Fintype M] (h : FixedTests r C B) (pos : ∀ i, 0 ≤ r i)
    (fade : Tendsto r atTop (nhds 0)) (t : ℕ) :
    pool r t ≤ pool r (Fintype.card M - 1) + B := by
  by_contra! bad
  let gap := pool r t - (pool r (Fintype.card M - 1) + B)
  have hg : 0 < gap := sub_pos.mpr bad
  let p := gap / (t + 1 : ℝ)
  have hp : 0 < p := by unfold p; positivity
  have tiny : (t : ℝ) * p < gap := by
    have eq : p * (t + 1 : ℝ) = gap := div_mul_cancel₀ _ (by positivity)
    linarith
  have few := buys_lt_card C p C.start (h.stop pos fade hp) t
  have cap := pool_mono pos (show buys C p C.start t ≤ Fintype.card M - 1 by omega)
  have loss := h p hp true t
  simp only [↓reduceIte, net] at loss
  unfold gap at tiny
  linarith only [tiny, cap, loss, mul_nonneg (Nat.cast_nonneg (α := ℝ) (buys C p C.start t)) hp.le]

/-- Buy exactly when the price is at or below baseline. -/
noncomputable def baseline : Buyer (Fin 1) where
  start := 0
  act _ p := decide (p ≤ 0)
  update _ _ := 0

/-- A one-state controller works even for arbitrary changing prices.
Only the alternative's remaining pool can pay for its advantage. -/
theorem baseline_bound (pos : ∀ i, 0 ≤ r i) (cap : ∀ i, pool r i ≤ B) :
    Guarantees r baseline B := by
  apply Process.Certificate.bounded
  refine ⟨fun _ => True, fun s => B - pool r s.2.1, trivial, by simp, ?_⟩
  rintro ⟨i, j, m⟩ _
  refine ⟨sub_nonneg.mpr (cap j), ?_⟩
  rintro ⟨p, b⟩
  refine ⟨trivial, ?_⟩
  cases b <;> simp only [World.compare, market, baseline, decide_eq_true_eq,
    Bool.false_eq_true, ↓reduceIte, pool_succ] <;> split <;> linarith [pos i]

/-- For nonnegative vanishing marginals, fixed-price tests, arbitrary
streams with finite memory, and summability are equivalent. -/
theorem finite_iff (pos : ∀ i, 0 ≤ r i) (fade : Tendsto r atTop (nhds 0)) :
    (∃ n, ∃ D : Buyer (Fin n), ∃ b, Guarantees r D b) ↔ Summable r := by
  constructor
  · rintro ⟨n, D, b, h⟩
    exact summable_of_sum_range_le pos (h.fixed.tail pos fade)
  · intro summ
    exact ⟨1, baseline, ∑' i, r i,
      baseline_bound pos (fun i => summ.sum_le_tsum _ (fun j _ => pos j))⟩

/-- An independent cost of missing future prices, even with unlimited
memory. Refuse the half-price offer and it can be the last one. Buy and
the alternative can wait for arbitrarily many free offers. -/
theorem Guarantees.foresight (h : Guarantees r C B) (pos : ∀ i, 0 ≤ r i)
    (fade : Tendsto r atTop (nhds 0)) : r 0 / 2 ≤ B := by
  let p := r 0 / 2
  cases first : C.act C.start p with
  | false =>
    have loss := h [(p, true)]
    simp only [Process.total, World.compare, market, first, Bool.false_eq_true,
      ↓reduceIte, p, sub_zero, add_zero] at loss
    linarith
  | true =>
    by_contra! small
    obtain ⟨t, ht⟩ := (fade.eventually (gt_mem_nhds (sub_pos.mpr small))).exists
    have loss := h ((p, false) :: List.replicate t (0, true))
    rw [Process.total] at loss
    change ((if false then r 0 - p else 0) -
      (if C.act C.start p then r 0 - p else 0)) +
      ((market r).compare C).total ((if C.act C.start p then 1 else 0),
        0, C.update C.start p) (List.replicate t (0, true)) ≤ B at loss
    rw [first, balance] at loss
    have cap := pool_mono pos (Nat.add_le_add_left
      (buys_le C 0 (C.update C.start p) t) 1)
    rw [Nat.add_comm 1 t, pool_succ] at cap
    simp only [Bool.false_eq_true, ↓reduceIte, net, mul_zero, sub_zero, Nat.zero_add,
      pool_zero, show pool r 1 = r 0 by simp [pool], p] at loss
    linarith only [loss, cap, ht]

end Rati.Bridge.LifetimeRegret.Consumption

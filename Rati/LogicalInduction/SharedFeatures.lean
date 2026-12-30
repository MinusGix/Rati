/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.MovingClaims
import Rati.LogicalInduction.OnlineCoherentCoTraining

/-!
# Online training from logical relationships

A shared affine readout assigns a price to each claim, possibly in an infinite
vocabulary. The learner sees a finite batch of linear inequalities each day.
It quotes before training, and updates a fixed number of rational parameters
by the sum of the traders' orders pulled back through the readout.

The price of a relationship is its weighted squared violation. A step pays
for both the loss and each individual trader's profit by reducing squared
distance to any feasible parameter. The prefix bound depends on dimension
and initialization, not on the number of different claims seen so far.
-/

namespace Rati.LogicalInduction.SharedFeatures

open MovingClaims OnlineCoherentCoTraining

variable {Φ I World : Type*} {m : ℕ}

/-- Each coordinate can be reused across many expressions. A negative
coefficient and a bias of one can represent a complementary observation. -/
structure Readout (Φ : Type*) (m : ℕ) where
  bias : Φ → ℚ
  feature : Φ → Fin (m + 1) → ℚ

abbrev Params (m : ℕ) := Fin (m + 1) → ℚ

def InBox (u : Params m) := ∀ j, 0 ≤ u j ∧ u j ≤ 1

namespace Readout

variable (A : Readout Φ m)

def predict (u : Params m) (φ : Φ) : ℚ :=
  A.bias φ + ∑ j, A.feature φ j * u j

/-- This extra condition suffices to keep the quoted prices in the unit interval.
The loss calculation itself does not require clipping the readout. -/
def Bounded : Prop := ∀ u, InBox u → ∀ φ, 0 ≤ A.predict u φ ∧ A.predict u φ ≤ 1

/-- The direction of a linear test in parameter space. -/
def axis (t : Test Φ) (j : Fin (m + 1)) : ℚ :=
  (t.terms.map fun p => p.2 * A.feature p.1 j).sum

def energy (t : Test Φ) : ℚ := ∑ j, (A.axis t j) ^ 2

/-- We fit the weight to the number of simultaneous tests and the actual
shared features. The denominator is never less than one. -/
def normalize (k : ℕ) (t : Test Φ) : Test Φ :=
  { t with weight := 1 / max 1 (k * A.energy t)
           nonneg := div_nonneg zero_le_one (le_trans zero_le_one (le_max_left ..)) }

theorem normalize_safe (k : ℕ) (t : Test Φ) :
    k * (A.normalize k t).weight * A.energy (A.normalize k t) ≤ 1 := by
  change (k : ℚ) * (1 / max 1 (k * A.energy t)) * A.energy t ≤ 1
  rw [← mul_div_assoc, mul_one, div_mul_eq_mul_div]
  exact (div_le_one (lt_of_lt_of_le zero_lt_one (le_max_left ..))).mpr (le_max_right ..)

theorem quote_sub (t : Test Φ) (u r : Params m) :
    t.quote (A.predict u) - t.quote (A.predict r) = ∑ j, A.axis t j * (u j - r j) := by
  rcases t with ⟨l, b, w, hw⟩
  induction l with
  | nil => simp [Test.quote, axis]
  | cons a l ih =>
    simp only [Test.quote, axis, List.map_cons, List.sum_cons] at ih ⊢
    rw [add_sub_add_comm, ih]
    simp only [add_mul, Finset.sum_add_distrib]
    congr 1
    unfold predict
    rw [← mul_sub, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring

/-- This is positive when moving from the current quote towards the comparator
would reduce the violation. It equals the actual day's profit when r realizes a world. -/
def gain (t : Test Φ) (u r : Params m) : ℚ :=
  t.weight * t.excess (A.predict u) * (t.quote (A.predict u) - t.quote (A.predict r))

theorem loss_le_gain (t : Test Φ) (u r : Params m) (ok : t.quote (A.predict r) ≤ t.upper) :
    t.loss (A.predict u) ≤ A.gain t u r := by
  rw [gain, Test.loss, sq, ← mul_assoc]
  by_cases h : t.quote (A.predict u) ≤ t.upper
  · simp [Test.excess, max_eq_left (sub_nonpos.mpr h)]
  · have he := sub_nonneg.mpr (le_of_not_ge h)
    rw [Test.excess, max_eq_right he]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left ok _) (mul_nonneg t.nonneg he)

def gradient (t : Test Φ) (u : Params m) (j : Fin (m + 1)) : ℚ :=
  t.weight * t.excess (A.predict u) * A.axis t j

theorem gain_eq (t : Test Φ) (u r : Params m) :
    A.gain t u r = ∑ j, A.gradient t u j * (u j - r j) := by
  rw [gain, quote_sub, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => (mul_assoc ..).symm

variable [Fintype I]

/-- A checkable sufficient step-size condition. -/
def Safe (batch : I → Test Φ) : Prop :=
  ∀ i, (Fintype.card I : ℚ) * (batch i).weight * A.energy (batch i) ≤ 1

def direction (batch : I → Test Φ) (u : Params m) (j : Fin (m + 1)) : ℚ :=
  ∑ i, A.gradient (batch i) u j

def step (batch : I → Test Φ) (u : Params m) : Params m :=
  projBox fun j => u j - A.direction batch u j

theorem direction_bound (batch : I → Test Φ) (u : Params m) (safe : A.Safe batch) :
    (∑ j, (A.direction batch u j) ^ 2) ≤ ∑ i, (batch i).loss (A.predict u) := by
  let k : ℚ := Fintype.card I
  have single (i : I) :
      k * (∑ j, (A.gradient (batch i) u j) ^ 2) ≤ (batch i).loss (A.predict u) := by
    let t := batch i
    have he : k * (∑ j, (A.gradient t u j) ^ 2) =
        k * t.weight * A.energy t * t.loss (A.predict u) := by
      unfold gradient energy Test.loss
      simp_rw [mul_pow, ← Finset.mul_sum]
      ring
    rw [he]
    exact mul_le_of_le_one_left (mul_nonneg t.nonneg (sq_nonneg _)) (safe i)
  calc
    _ ≤ ∑ j, k * ∑ i, (A.gradient (batch i) u j) ^ 2 := by
      refine Finset.sum_le_sum fun j _ => ?_
      simpa [k, direction] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun _ : I => (1 : ℚ)) (fun i => A.gradient (batch i) u j)
    _ = ∑ i, k * ∑ j, (A.gradient (batch i) u j) ^ 2 := by
      rw [← Finset.mul_sum, Finset.sum_comm, Finset.mul_sum]
    _ ≤ _ := Finset.sum_le_sum fun i _ => single i

/-- A single gradient update, including projection of the learned coordinates. -/
theorem step_bound (batch : I → Test Φ) (u r : Params m) (hr : InBox r) (safe : A.Safe batch) :
    sqDist (A.step batch u) r + 2 * ∑ i, A.gain (batch i) u r ≤
      sqDist u r + ∑ i, (batch i).loss (A.predict u) := by
  have dot : (∑ i, A.gain (batch i) u r) = ∑ j, A.direction batch u j * (u j - r j) := by
    simp_rw [gain_eq, direction, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [dot]
  refine le_trans (add_le_add_left (sqDist_projBox_le _ r hr) _) ?_
  refine le_trans ?_ (add_le_add_right (A.direction_bound batch u safe) (sqDist u r))
  unfold sqDist
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ => le_of_eq (by ring)

/-- Certified decrease due to one term. For a feasible comparator it covers
the profit, which covers the loss. -/
def decrease (t : Test Φ) (u r : Params m) : ℚ :=
  2 * A.gain t u r - t.loss (A.predict u)

theorem gain_le_decrease (t : Test Φ) (u r : Params m)
    (ok : t.quote (A.predict r) ≤ t.upper) :
    A.gain t u r ≤ A.decrease t u r := by
  unfold decrease
  linarith [A.loss_le_gain t u r ok]

/-- Approximation error is charged only on the particular tests selected. -/
theorem compare (t : Test Φ) (u r : Params m) :
    t.loss (A.predict u) ≤ 2 * A.decrease t u r + 4 * t.loss (A.predict r) := by
  let e := t.excess (A.predict u)
  let d := t.excess (A.predict r)
  have h : t.weight * e * (e - d) ≤ A.gain t u r := by
    by_cases h : t.quote (A.predict u) ≤ t.upper
    · simp [e, gain, Test.excess, max_eq_left (sub_nonpos.mpr h)]
    · have he : e = t.quote (A.predict u) - t.upper :=
        max_eq_right (sub_nonneg.mpr (le_of_not_ge h))
      have hd : t.quote (A.predict r) - t.upper ≤ d := le_max_right ..
      exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg t.nonneg (le_max_left ..))
  change t.weight * e ^ 2 ≤
    2 * (2 * A.gain t u r - t.weight * e ^ 2) + 4 * (t.weight * d ^ 2)
  linarith only [h, mul_nonneg t.nonneg (sq_nonneg (e - 2 * d))]

variable (init : Params m) (tests : ℕ → I → Test Φ)

/-- Day n uses updates strictly before n. -/
def state : ℕ → Params m
  | 0 => projBox init
  | n + 1 => A.step (tests n) (state n)

def prices : Market Φ ℚ := fun n => A.predict (A.state init tests n)

theorem state_mem (n : ℕ) : InBox (A.state init tests n) := by
  cases n with
  | zero => exact projBox_mem_unit _
  | succ n => exact projBox_mem_unit _

theorem prices_unit (hA : A.Bounded) (n : ℕ) (φ : Φ) :
    0 ≤ A.prices init tests n φ ∧ A.prices init tests n φ ≤ 1 :=
  hA _ (A.state_mem init tests n) φ

theorem telescope (safe : ∀ n, A.Safe (tests n)) (r : Params m) (hr : InBox r) (N : ℕ) :
    (∑ n ∈ Finset.range N, ∑ i, A.decrease (tests n i) (A.state init tests n) r) ≤
      sqDist (projBox init) r - sqDist (A.state init tests N) r := by
  induction N with
  | zero => simp [state]
  | succ n ih =>
    rw [Finset.sum_range_succ, state]
    simp only [decrease, Finset.sum_sub_distrib, ← Finset.mul_sum] at ih ⊢
    linarith only [ih, A.step_bound (tests n) (A.state init tests n) r hr (safe n)]

/-- A single comparator for the prefix can have positive loss. No world or
survival assumptions are needed for this inequality. -/
theorem approximate_loss (safe : ∀ n, A.Safe (tests n)) (r : Params m) (hr : InBox r) (N : ℕ) :
    (∑ n ∈ Finset.range N, ∑ i, (tests n i).loss (A.prices init tests n)) ≤
      2 * sqDist (projBox init) r +
        4 * ∑ n ∈ Finset.range N, ∑ i, (tests n i).loss (A.predict r) := by
  have h := A.telescope init tests safe r hr N
  refine le_trans ?_ (add_le_add_left
    (mul_le_mul_of_nonneg_left (h.trans (sub_le_self _ (sqDist_nonneg ..)))
      (by norm_num : (0 : ℚ) ≤ 2))
      (4 * ∑ n ∈ Finset.range N, ∑ i, (tests n i).loss (A.predict r)))
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun n _ => Finset.sum_le_sum fun i _ =>
    A.compare (tests n i) (A.state init tests n) r

/-- Learning from fully consistent relationships costs at most the initial
squared parameter error over the entire prefix. -/
theorem exact_loss (safe : ∀ n, A.Safe (tests n)) (r : Params m) (hr : InBox r) (N : ℕ)
    (valid : ∀ n < N, ∀ i, (tests n i).quote (A.predict r) ≤ (tests n i).upper) :
    (∑ n ∈ Finset.range N, ∑ i, (tests n i).loss (A.prices init tests n)) ≤
      sqDist (projBox init) r - sqDist (A.state init tests N) r := by
  refine le_trans (Finset.sum_le_sum fun n hn => Finset.sum_le_sum fun i _ => ?_)
    (A.telescope init tests safe r hr N)
  have ok := valid n (Finset.mem_range.mp hn) i
  exact (A.loss_le_gain _ _ _ ok).trans (A.gain_le_decrease _ _ _ ok)

/-- For the market guarantee it is enough to fit the linear tests from below.
The comparator may depend on the horizon and on the plausible world. -/
def FitsThrough (v : Φ → ℚ) (N : ℕ) (r : Params m) : Prop :=
  InBox r ∧ ∀ n ≤ N, ∀ i, (tests n i).quote (A.predict r) ≤ (tests n i).quote v

/-- Each realized test trader has an explicit upper bound on cumulative wealth.
Only validity through the horizon and a comparator for that prefix are used. -/
theorem profit_bound (safe : ∀ n, A.Safe (tests n)) (eval : World → Φ → ℚ)
    (w : World) (N : ℕ) (r : Params m) (fit : A.FitsThrough tests (eval w) N r)
    (valid : ∀ n ≤ N, ∀ i, (tests n i).quote (eval w) ≤ (tests n i).upper) (i : I) :
    worldProfit (A.prices init tests) eval
      ((Test.strategy (fun n => tests n i)).toTrader (A.prices init tests)) w N ≤
      sqDist (projBox init) r := by
  have h := A.telescope init tests safe r fit.1 (N + 1)
  refine le_trans ?_ (h.trans (sub_le_self _ (sqDist_nonneg ..)))
  refine Finset.sum_le_sum fun n hn => ?_
  have hn' := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
  have ok (j : I) : (tests n j).quote (A.predict r) ≤ (tests n j).upper :=
    (fit.2 n hn' j).trans (valid n hn' j)
  have nonneg (j : I) (_ : j ∈ Finset.univ) :
      0 ≤ A.decrease (tests n j) (A.state init tests n) r :=
    le_trans (mul_nonneg (tests n j).nonneg (sq_nonneg _))
      ((A.loss_le_gain _ _ _ (ok j)).trans (A.gain_le_decrease _ _ _ (ok j)))
  refine le_trans ?_ (Finset.single_le_sum nonneg (Finset.mem_univ i))
  refine le_trans ?_ (A.gain_le_decrease _ _ _ (ok i))
  rw [Test.profit]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left (fit.2 n hn' i) _)
    (mul_nonneg (tests n i).nonneg (le_max_left ..))

/-- Executable training protects against the given test bank. There is no
implicit quantification over competitors outside that bank. -/
theorem bank_li (safe : ∀ n, A.Safe (tests n)) {W : WorldStream World}
    {eval : World → Φ → ℚ}
    (fit : ∀ N, ∀ w ∈ W.atDay N, ∃ r, A.FitsThrough tests (eval w) N r)
    (valid : ∀ n, ∀ w ∈ W.atDay n, ∀ i, (tests n i).quote (eval w) ≤ (tests n i).upper) :
    IsLogicalInductorStream W eval
      (Set.range fun i => (Test.strategy (fun n => tests n i)).toTrader (A.prices init tests))
      (A.prices init tests) := by
  rintro T ⟨i, rfl⟩ ⟨_, hi⟩
  obtain ⟨N, w, hw, big⟩ := hi (m + 1)
  obtain ⟨r, hr⟩ := fit N w hw
  exact big.not_ge ((A.profit_bound init tests safe eval w N r hr
    (fun n hn => valid n w (W.anti hn hw)) i).trans
      (sqDist_le_dim _ _ (projBox_mem_unit _) hr.1))

/-- When the parameter update lies inside the box, this dot product
determines exactly how much an unseen claim moves. -/
theorem transfer (batch : I → Test Φ) (u : Params m) (φ : Φ)
    (inside : InBox fun j => u j - A.direction batch u j) :
    A.predict (A.step batch u) φ =
      A.predict u φ - ∑ j, A.feature φ j * A.direction batch u j := by
  have h (j) : A.step batch u j = u j - A.direction batch u j := by
    unfold step projBox clamp01
    rw [min_eq_right (inside j).2, max_eq_right (inside j).1]
  unfold predict
  simp_rw [h, mul_sub]
  rw [Finset.sum_sub_distrib, add_sub_assoc]

end Readout

end Rati.LogicalInduction.SharedFeatures

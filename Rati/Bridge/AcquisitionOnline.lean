/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Bridge.AcquisitionHorizon
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A purchase with no announcement of the stopping date

The gross gains on the full path are known, but only a prefix will arrive.
The buyer learns that each request has arrived before acting, and nothing
about future arrivals. The same private randomness can therefore be used
on every prefix. A plan is the distribution of the first purchase date
along the full path. Setup is paid once and all subsequent gains are taken.
Negative gross increments can be skipped, so the modeled gains are nonnegative.

Requests and nonempty horizons are numbered from 1 through n. Purchase
date n + 1 means never. The minimax certificate uses a lottery on horizons
independent of the plan's randomization. A separate adaptive opponent can
stop as soon as it observes a purchase.
-/

@[expose] public section

namespace Rati.Bridge.AcquisitionOnline

open Finset

variable (c : ℚ) (g F mass : ℕ → ℚ) (n : ℕ)

def Gains := ∀ i ∈ range n, 0 ≤ g (i + 1)

def CDF := F 0 = 0 ∧ ∀ i ∈ range n, F i ≤ F (i + 1) ∧ F (i + 1) ≤ 1

def Prior := (∀ i ∈ range n, 0 ≤ mass (i + 1)) ∧ (∑ i ∈ range n, mass (i + 1)) = 1

def average (v : ℕ → ℚ) := ∑ i ∈ range n, mass (i + 1) * v (i + 1)

def total (t : ℕ) := ∑ i ∈ range t, g (i + 1)

def receipts (t : ℕ) := ∑ i ∈ range t, g (i + 1) * F (i + 1)

def oracle (t : ℕ) := max 0 (total g t - c)

def net (t : ℕ) := receipts g F t - c * F t

/-- Expected regret at an independently chosen prefix length t. -/
def regret (t : ℕ) := oracle c g t - net c g F t

/-- If the horizon arrives first, the buyer has neither earned nor paid. -/
def dateNet (j t : ℕ) := if j ≤ t then total g t - total g (j - 1) - c else 0

def dateRegret (j t : ℕ) := oracle c g t - dateNet c g j t

/-- Convert cumulative purchase probabilities into a lottery, including
any unspent probability at the date reserved for never buying. -/
def dates (j : ℕ) := if j ≤ n then F j - F (j - 1) else 1 - F n

section Lottery

variable {F mass : ℕ → ℚ} {n : ℕ}

theorem CDF.mono (h : CDF F n) {s t : ℕ} (st : s ≤ t) (tn : t ≤ n) : F s ≤ F t := by
  induction t, st using Nat.le_induction with
  | base => exact le_rfl
  | succ t _ ih => exact (ih (by omega)).trans (h.2 t (mem_range.mpr tn)).1

theorem CDF.bounds (h : CDF F n) {t : ℕ} (tn : t ≤ n) : 0 ≤ F t ∧ F t ≤ 1 := by
  refine ⟨h.1.symm.le.trans (h.mono (Nat.zero_le _) tn), ?_⟩
  cases t with
  | zero => simp [h.1]
  | succ t => exact (h.2 t (mem_range.mpr tn)).2

theorem CDF.cumulative (h : CDF F n) {t : ℕ} (tn : t ≤ n) :
    ∑ j ∈ range t, dates F n (j + 1) = F t := by
  calc
    _ = ∑ j ∈ range t, (F (j + 1) - F j) := by
      refine sum_congr rfl fun j hj => ?_
      have jn : j + 1 ≤ n := (mem_range.mp hj).trans_le tn
      rw [dates, ite_eq_left jn, Nat.add_sub_cancel]
    _ = F t := by rw [sum_range_sub, h.1, sub_zero]

theorem CDF.prior (h : CDF F n) : Prior (dates F n) (n + 1) := by
  constructor
  · intro j _
    rw [dates, Nat.add_sub_cancel]
    split
    · exact sub_nonneg.mpr (h.2 j (mem_range.mpr ‹j + 1 ≤ n›)).1
    · exact sub_nonneg.mpr (h.bounds le_rfl).2
  · rw [sum_range_succ, h.cumulative le_rfl, dates, ite_eq_right (Nat.not_succ_le_self _)]
    ring

/-- Conversely, every purchase-date lottery has a CDF, including
lotteries assigning positive mass to never buying. -/
theorem Prior.realize (h : Prior mass (n + 1)) :
    ∃ G, CDF G n ∧ ∀ i ∈ range (n + 1), dates G n (i + 1) = mass (i + 1) := by
  let G := fun t => ∑ i ∈ range t, mass (i + 1)
  have step (t : ℕ) : G (t + 1) = G t + mass (t + 1) := sum_range_succ _ _
  have one : G (n + 1) = 1 := h.2
  refine ⟨G, ⟨by simp [G], fun i hi => ?_⟩, fun i hi => ?_⟩
  · refine ⟨?_, ?_⟩
    · rw [step]
      exact le_add_of_nonneg_right (h.1 i (range_mono (Nat.le_succ n) hi))
    refine le_trans ?_ one.le
    exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ (mem_range.mp hi).le))
      (fun j hj _ => h.1 j hj)
  · rw [dates, Nat.add_sub_cancel]
    split
    · rw [step, add_sub_cancel_left]
    · have : i = n := by rw [mem_range] at hi; omega
      rw [this, ← one, step, add_sub_cancel_left]

private theorem early (h : CDF F n) {t : ℕ} (tn : t ≤ n) :
    ∑ j ∈ range t, dates F n (j + 1) * (total g t - total g j - c) = net c g F t := by
  unfold net
  induction t with
  | zero => simp [receipts, h.1]
  | succ t ih =>
    have step : total g (t + 1) = total g t + g (t + 1) := sum_range_succ _ _
    have prev : t ≤ n := by omega
    have shift :
        ∑ j ∈ range t, dates F n (j + 1) * (total g (t + 1) - total g j - c) =
          (∑ j ∈ range t, dates F n (j + 1) * (total g t - total g j - c)) +
            F t * g (t + 1) := by
      rw [← h.cumulative prev, sum_mul, ← sum_add_distrib]
      exact sum_congr rfl fun j _ => by rw [step]; ring
    have last : dates F n (t + 1) = F (t + 1) - F t := by
      rw [dates, ite_eq_left tn, Nat.add_sub_cancel]
    rw [sum_range_succ, shift, ih prev, last, step, receipts, receipts, sum_range_succ]
    ring

/-- A lottery on purchase dates and the online receipt formula give
exactly the same payoff on every prefix, with a single setup payment. -/
theorem net_eq_average (h : CDF F n) {t : ℕ} (tn : t ≤ n) :
    net c g F t = average (dates F n) (n + 1) (fun j => dateNet c g j t) := by
  rw [← early c g h tn, average, ← sum_subset (range_mono (show t ≤ n + 1 by omega))
    (f := fun j => dates F n (j + 1) * dateNet c g (j + 1) t)]
  · refine sum_congr rfl fun j hj => ?_
    rw [dateNet, ite_eq_left (show j + 1 ≤ t from mem_range.mp hj), Nat.add_sub_cancel]
  · intro j _ hj
    rw [dateNet, ite_eq_right (show ¬ j + 1 ≤ t from mt mem_range.mpr hj), mul_zero]

theorem regret_eq_average (h : CDF F n) {t : ℕ} (tn : t ≤ n) :
    regret c g F t = average (dates F n) (n + 1) (fun j => dateRegret c g j t) := by
  rw [regret, net_eq_average c g h tn]
  simp only [average, dateRegret, mul_sub, sum_sub_distrib, ← sum_mul, h.prior.2, one_mul]

theorem Prior.lower (h : Prior mass n) {v : ℕ → ℚ} {R : ℚ}
    (lo : ∀ i ∈ range n, R ≤ v (i + 1)) : R ≤ average mass n v := by
  have le := sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (lo i hi) (h.1 i hi)
  rw [← sum_mul, h.2, one_mul] at le
  exact le

theorem Prior.upper (h : Prior mass n) {v : ℕ → ℚ} {R : ℚ}
    (hi : ∀ i ∈ range n, v (i + 1) ≤ R) : average mass n v ≤ R := by
  have le := sum_le_sum fun i hi' => mul_le_mul_of_nonneg_left (hi i hi') (h.1 i hi')
  rw [← sum_mul, h.2, one_mul] at le
  exact le

end Lottery

/-- The plan controls every pure stopping date. -/
def Caps (R : ℚ) := ∀ i ∈ range n, regret c g F (i + 1) ≤ R

/-- The same horizon lottery challenges every pure purchase date. -/
def Challenges (R : ℚ) :=
  ∀ j ∈ range (n + 1), R ≤ average mass n (dateRegret c g (j + 1))

def Valid (R : ℚ) : Prop :=
  0 < c ∧ Gains g n ∧ CDF F n ∧ Prior mass n ∧ Caps c g F n R ∧ Challenges c g mass n R

instance (R : ℚ) : Decidable (Valid c g F mass n R) := by
  unfold Valid Gains CDF Prior Caps Challenges
  infer_instance

def check (R : ℚ) : Bool := decide (Valid c g F mass n R)

section Minimax

variable {c : ℚ} {g F mass : ℕ → ℚ} {n : ℕ} {R : ℚ}

/-- Interchange two finite averages. No stopping decision in this
lower bound can exploit the realization of the buyer's private coin. -/
theorem lower_bound (challenge : Challenges c g mass n R)
    (plan : CDF F n) : R ≤ average mass n (regret c g F) := by
  refine (plan.prior.lower (v := fun j => average mass n (dateRegret c g j)) challenge).trans_eq ?_
  unfold average
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [regret_eq_average c g plan (show i + 1 ≤ n from mem_range.mp hi), average, mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem minimax (plan : CDF F n) (prior : Prior mass n) (upper : Caps c g F n R)
    (challenge : Challenges c g mass n R) :
    IsLeast {r | ∃ G, CDF G n ∧ Caps c g G n r} R := by
  refine ⟨⟨F, plan, upper⟩, ?_⟩
  rintro _ ⟨G, valid, bound⟩
  exact (lower_bound challenge valid).trans (prior.upper bound)

end Minimax

theorem check_sound (R : ℚ) (ok : check c g F mass n R = true) :
    IsLeast {r | ∃ G, CDF G n ∧ Caps c g G n r} R := by
  obtain ⟨_, _, plan, prior, upper, challenge⟩ := of_decide_eq_true ok
  exact minimax plan prior upper challenge

/-- The exhibited pair is a saddle point. Neither side benefits by a
unilateral change of its distribution. -/
theorem check_saddle (R : ℚ) (ok : check c g F mass n R = true) :
    CDF F n ∧ Prior mass n ∧ average mass n (regret c g F) = R ∧
    (∀ q, Prior q n → average q n (regret c g F) ≤ R) ∧
    ∀ G, CDF G n → R ≤ average mass n (regret c g G) := by
  obtain ⟨_, _, plan, prior, upper, challenge⟩ := of_decide_eq_true ok
  exact ⟨plan, prior, le_antisymm (prior.upper upper) (lower_bound challenge plan),
    fun _ hq => hq.upper upper, fun _ hg => lower_bound challenge hg⟩

section Adaptive

variable {c : ℚ} {g : ℕ → ℚ} {n : ℕ}

theorem Gains.mono (h : Gains g n) {s t : ℕ} (st : s ≤ t) (tn : t ≤ n) :
    total g s ≤ total g t :=
  sum_le_sum_of_subset_of_nonneg (range_mono st)
    fun i hi _ => h i (range_mono tn hi)

theorem Gains.nonneg (h : Gains g n) {t : ℕ} (tn : t ≤ n) : 0 ≤ total g t :=
  sum_nonneg fun i hi => h i (range_mono tn hi)

private theorem after_purchase (c : ℚ) (g : ℕ → ℚ) {j t : ℕ} (jt : j ≤ t) :
    dateRegret c g j t = total g (j - 1) + max 0 (c - total g t) := by
  rw [dateRegret, dateNet, ite_eq_left jt, oracle]
  rcases le_total (total g t) c with h | h
  · rw [max_eq_left (sub_nonpos.mpr h), max_eq_right (sub_nonneg.mpr h)]
    ring
  · rw [max_eq_right (sub_nonneg.mpr h), max_eq_left (sub_nonpos.mpr h)]
    ring

/-- A single rule extracts the worst pathwise regret for every purchase
date. Stop when a purchase occurs, or at the end if none occurs. -/
theorem pure_worst (hc : 0 ≤ c) (hg : Gains g n) (j t : ℕ) (tn : t ≤ n) :
    dateRegret c g j t ≤ dateRegret c g j (min j n) := by
  rcases le_or_gt j n with jn | nj
  · rw [min_eq_left jn, after_purchase c g le_rfl]
    by_cases jt : j ≤ t
    · rw [after_purchase c g jt]
      exact add_le_add le_rfl (max_le_max le_rfl (sub_le_sub_left (hg.mono jt tn) _))
    · have before := hg.mono (show t ≤ j - 1 by omega) (by omega)
      rw [dateRegret, dateNet, ite_eq_right jt, sub_zero, oracle]
      exact (max_le (hg.nonneg (t := j - 1) (by omega)) ((sub_le_self _ hc).trans before)).trans
        (le_add_of_nonneg_right (le_max_left _ _))
  · have tj := tn.trans_lt nj
    rw [min_eq_right nj.le, dateRegret, dateRegret, dateNet, dateNet, ite_eq_right tj.not_ge,
      ite_eq_right nj.not_ge, sub_zero, sub_zero, oracle, oracle]
    exact max_le_max le_rfl (sub_le_sub_right (hg.mono tn le_rfl) _)

/-- Expected regret against the stopping rule of `pure_worst`. -/
def adaptive (c : ℚ) (g F : ℕ → ℚ) (n : ℕ) :=
  average (dates F n) (n + 1) (fun j => dateRegret c g j (min j n))

def buyAt (j t : ℕ) : ℚ := if j ≤ t then 1 else 0

theorem buyAt_cdf (j n : ℕ) : CDF (buyAt (j + 1)) n := by
  refine ⟨by simp [buyAt], fun i _ => ?_⟩
  unfold buyAt
  split_ifs <;> first | omega | simp

theorem buyAt_average (v : ℕ → ℚ) (j : ℕ) (jn : j ≤ n) :
    average (dates (buyAt (j + 1)) n) (n + 1) v = v (j + 1) := by
  have atom (i : ℕ) (hi : i ∈ range (n + 1)) :
      dates (buyAt (j + 1)) n (i + 1) = if i = j then 1 else 0 := by
    rw [mem_range] at hi
    unfold dates buyAt
    split_ifs <;> first | omega | ring
  rw [average, sum_eq_single_of_mem j (mem_range.mpr (show j < n + 1 by omega))]
  · rw [atom j (mem_range.mpr (by omega)), ite_eq_left rfl, one_mul]
  · intro i hi ne
    rw [atom i hi, ite_eq_right ne, zero_mul]

/-- Against the adaptive rule, the minimum expected loss equals the
smallest pure peak. Buying at the minimizing date achieves it. -/
theorem adaptive_minimax (hc : 0 ≤ c) (hg : Gains g n) :
    ∃ j ∈ range (n + 1), CDF (buyAt (j + 1)) n ∧
      adaptive c g (buyAt (j + 1)) n = dateRegret c g (j + 1) (min (j + 1) n) ∧
      (∀ t, t ≤ n → dateRegret c g (j + 1) t ≤ dateRegret c g (j + 1) (min (j + 1) n)) ∧
      ∀ G, CDF G n → dateRegret c g (j + 1) (min (j + 1) n) ≤ adaptive c g G n := by
  let peak := fun j => dateRegret c g j (min j n)
  obtain ⟨j, hj, least⟩ := exists_min_image (range (n + 1)) (fun i => peak (i + 1))
    ⟨0, mem_range.mpr (by omega)⟩
  exact ⟨j, hj, buyAt_cdf j n, buyAt_average peak j (Nat.le_of_lt_succ (mem_range.mp hj)),
    pure_worst hc hg (j + 1), fun _ plan => plan.prior.lower (v := peak) least⟩

end Adaptive

section Ambiguity

variable {c : ℚ} {g F : ℕ → ℚ} {n t : ℕ}

private theorem receipts_le (hg : Gains g n) (h : CDF F n) (tn : t ≤ n) :
    receipts g F t ≤ total g t * F t := by
  rw [total, sum_mul]
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
    (h.mono (show i + 1 ≤ t from mem_range.mp hi) tn) (hg i (range_mono tn hi))

private theorem tail_le (hg : Gains g n) (h : CDF F n) (tn : t ≤ n) :
    receipts g F n - receipts g F t ≤ (total g n - total g t) * F n := by
  rw [receipts, receipts, total, total, ← sum_sdiff_eq_sub (range_mono tn),
    ← sum_sdiff_eq_sub (range_mono tn), sum_mul]
  refine sum_le_sum fun i hi => ?_
  have hin := (mem_sdiff.mp hi).1
  exact mul_le_mul_of_nonneg_left (h.mono (show i + 1 ≤ n from mem_range.mp hin) le_rfl)
    (hg i hin)

theorem regret_nonneg (c : ℚ) (hg : Gains g n) (h : CDF F n) (tn : t ≤ n) :
    0 ≤ regret c g F t := by
  rw [regret, sub_nonneg, net, oracle]
  refine (sub_le_sub_right (receipts_le hg h tn) _).trans ?_
  rw [← sub_mul]
  rcases le_total (total g t - c) 0 with neg | pos
  · exact (mul_nonpos_of_nonpos_of_nonneg neg (h.bounds tn).1).trans (le_max_left _ _)
  · exact (mul_le_of_le_one_right pos (h.bounds tn).2).trans (le_max_right _ _)

/-- After setup breaks even, every further request adds the missed
gain on unowned paths and the setup bill on newly owned ones. -/
theorem post_crossing (hc : 0 ≤ c) (hg : Gains g n) (h : CDF F n)
    (tn : t < n) (cross : c ≤ total g t) :
    regret c g F t ≤ regret c g F (t + 1) := by
  have step : total g (t + 1) = total g t + g (t + 1) := sum_range_succ _ _
  have next := cross.trans (hg.mono (Nat.le_succ t) tn)
  rw [regret, regret, oracle, oracle, max_eq_right (sub_nonneg.mpr cross),
    max_eq_right (sub_nonneg.mpr next), step, net, net, receipts, receipts, sum_range_succ]
  have gain := hg t (mem_range.mpr tn)
  obtain ⟨up, unit⟩ := h.2 t (mem_range.mpr tn)
  linarith only [mul_le_of_le_one_right gain unit, mul_le_mul_of_nonneg_left up hc]

/-- Compare two possible horizons t and n. Even allowing the buyer
to collect *all* prefix gains if it buys by t and revealing the tail
at that point leaves the earlier two-horizon lower bound. -/
theorem prefix_bound (hc : 0 ≤ c) (hg : Gains g n) (h : CDF F n) (tn : t ≤ n) :
    AcquisitionHorizon.risk (total g t - c) (min (total g t) (total g n - c)) ≤
      max (regret c g F t) (regret c g F n) := by
  have early := receipts_le hg h tn
  have tail := tail_le hg h tn
  have ordered := le_min (sub_le_self (total g t) hc) (sub_le_sub_right (hg.mono tn le_rfl) c)
  refine (AcquisitionHorizon.minimax _ _ (F t) ordered (h.bounds tn).1
    (h.bounds tn).2).trans (max_le_max ?_ ?_)
  · rcases le_total c (total g t) with hi | lo
    · rw [max_eq_left (neg_nonpos.mpr (sub_nonneg.mpr hi)), mul_zero]
      exact regret_nonneg c hg h tn
    · rw [max_eq_right (neg_nonneg.mpr (sub_nonpos.mpr lo)), regret, oracle,
        max_eq_left (sub_nonpos.mpr lo), net]
      linarith only [early]
  · rcases le_total (total g n) c with lo | hi
    · rw [max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr lo)), mul_zero]
      exact regret_nonneg c hg h le_rfl
    rw [max_eq_right (le_min (hg.nonneg tn) (sub_nonneg.mpr hi)), regret, oracle,
      max_eq_right (sub_nonneg.mpr hi), net]
    rcases le_total (total g t) (total g n - c) with short | long
    · rw [min_eq_left short]
      have pos : 0 ≤ total g n - total g t - c := by linarith only [short]
      linarith only [early, tail, mul_le_of_le_one_right pos (h.bounds le_rfl).2]
    · rw [min_eq_right long]
      have neg : total g n - total g t - c ≤ 0 := by linarith only [long]
      linarith only [early, tail, mul_le_mul_of_nonpos_left (h.mono tn le_rfl) neg]

/-- Zero risk is possible precisely when the whole stream never pays
back setup, or the first strictly positive gain already covers setup.
Leading zeros and the empty stream cause no difficulty. -/
theorem zero_iff (hc : 0 < c) (hg : Gains g n) :
    (∃ F, CDF F n ∧ Caps c g F n 0) ↔
      total g n ≤ c ∨ ∀ i ∈ range n, 0 < g (i + 1) → c ≤ total g (i + 1) := by
  constructor
  · rintro ⟨G, plan, cap⟩
    by_cases short : total g n ≤ c
    · exact Or.inl short
    right
    intro i hi pos
    have it : i + 1 ≤ n := mem_range.mp hi
    have early : 0 < total g (i + 1) := pos.trans_le
      (single_le_sum (fun j hj => hg j (range_mono it hj)) (mem_range.mpr (Nat.lt_succ_self i)))
    have last := cap (n - 1) (mem_range.mpr (by omega))
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at last
    by_contra! small
    have bound := prefix_bound hc.le hg plan it
    exact (AcquisitionHorizon.risk_pos_iff _ _ |>.mpr
      ⟨sub_neg.mpr small, lt_min early (sub_pos.mpr (lt_of_not_ge short))⟩).not_ge
        (bound.trans (max_le (cap i hi) last))
  · rintro (short | enough)
    · refine ⟨fun _ => 0, ⟨rfl, fun _ _ => ⟨le_rfl, zero_le_one⟩⟩, fun i hi => ?_⟩
      have stop := (hg.mono (show i + 1 ≤ n from mem_range.mp hi) le_rfl).trans short
      simp [regret, oracle, max_eq_left (sub_nonpos.mpr stop), net, receipts]
    let G : ℕ → ℚ := fun k => if c ≤ total g k then 1 else 0
    have plan : CDF G n := by
      refine ⟨by simp [G, total, hc.not_ge], fun i hi => ?_⟩
      have mono := hg.mono (Nat.le_succ i) (show i + 1 ≤ n from mem_range.mp hi)
      by_cases reached : c ≤ total g i
      · simp [G, reached, reached.trans mono]
      · simp only [G, ite_eq_right reached]
        split <;> simp
    refine ⟨G, plan, fun i hi => ?_⟩
    have earned : receipts g G (i + 1) = total g (i + 1) := by
      refine sum_congr rfl fun k hk => ?_
      have kn := range_mono (show i + 1 ≤ n from mem_range.mp hi) hk
      rcases (hg k kn).eq_or_lt with zero | pos
      · rw [← zero, zero_mul]
      · simp [G, enough k kn pos]
    rw [regret, oracle, net, earned]
    rcases le_or_gt c (total g (i + 1)) with yes | no
    · simp [G, yes]
    · rw [max_eq_left (sub_nonpos.mpr no.le)]
      simp [G, no.not_ge, hg.nonneg (show i + 1 ≤ n from mem_range.mp hi)]

end Ambiguity

end Rati.Bridge.AcquisitionOnline

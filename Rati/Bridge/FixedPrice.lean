/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
module

public import Rati.Bridge.Consumption

/-!
# Sharp lifetime regret at a fixed price

At a constant positive relative price an exact counter is optimal
at every horizon. With n+1 states the optimal uniform budget equals
the remaining marginal value after n purchases.
-/

@[expose] public section

namespace Rati.Bridge.LifetimeRegret.Consumption

open Filter

variable {M : Type} {r : ℕ → ℝ} {C : Buyer M} {B : ℝ}

/-- The price is observed and held fixed over one lifetime. Every
alternative buying k times has the same net return, in any order. -/
def Fixed (r : ℕ → ℝ) (C : Buyer M) (B : ℝ) : Prop :=
  ∀ p : ℝ, 0 < p → ∀ t k : ℕ, k ≤ t →
    net r p k - net r p (buys C p C.start t) ≤ B

theorem Fixed.tests (h : Fixed r C B) : FixedTests r C B := by
  intro p hp b t
  exact h p hp t _ (by split <;> omega)

/-- The counter may stop after n purchases. Before then, buy whenever
profitable. A purchase must always be profitable and advance the counter. -/
private theorem greedy_bound (dec : Antitone r) (C : Buyer M) (idx : M → ℕ) (n : ℕ)
    (yes : ∀ m p, C.act m p = true → p ≤ r (idx m) ∧ idx (C.update m p) = idx m + 1)
    (no : ∀ m p, C.act m p = false → C.update m p = m ∧ (idx m < n → r (idx m) ≤ p))
    (p : ℝ) (m : M) (t k : ℕ) (len : k ≤ t) (cap : k = 0 ∨ idx m + k ≤ n) :
    net r p (idx m + k) ≤ net r p (idx m + buys C p m t) := by
  induction t generalizing m k with
  | zero => simp [buys, show k = 0 by omega]
  | succ t ih =>
    rw [buys]
    cases h : C.act m p with
    | false =>
      obtain ⟨stay, high⟩ := no m p h
      simp only [stay, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      by_cases short : k ≤ t
      · exact ih m k short cap
      · have eq : k = t + 1 := by omega
        rw [eq, ← Nat.add_assoc, net_succ]
        have loss := (dec (Nat.le_add_right (idx m) t)).trans (high (by omega))
        exact (add_le_of_nonpos_right (sub_nonpos.mpr loss)).trans (ih m t le_rfl (by omega))
    | true =>
      obtain ⟨low, next⟩ := yes m p h
      simp only [↓reduceIte]
      have best := ih (C.update m p) (k - 1) (by omega) (by omega)
      rw [next, show idx m + 1 + buys C p (C.update m p) t =
        idx m + (buys C p (C.update m p) t + 1) by omega] at best
      apply le_trans _ best
      cases k with
      | zero => simpa [net_succ] using
          (le_add_of_nonneg_right (a := net r p (idx m)) (sub_nonneg.mpr low))
      | succ k => exact le_of_eq (congrArg (net r p) (by omega))

/-- An exact, unbounded counter. -/
noncomputable def counter (r : ℕ → ℝ) : Buyer ℕ where
  start := 0
  act i p := decide (p < r i)
  update i p := if p < r i then i + 1 else i

theorem counter_exact (dec : Antitone r) : Fixed r (counter r) 0 := by
  intro p _ t k len
  apply sub_nonpos.mpr
  have best := greedy_bound dec (counter r) id k
    (by
      intro m q a
      simp only [counter, decide_eq_true_eq] at a
      exact ⟨a.le, by simp [counter, a]⟩)
    (by
      intro m q a
      simp only [counter, decide_eq_false_iff_not] at a
      exact ⟨by simp [counter, a], fun _ => le_of_not_gt a⟩) p 0 t k len (by simp)
  simpa [counter] using best

/-- Keep n uses of memory and stop buying when the register saturates. -/
noncomputable def capped (r : ℕ → ℝ) (n : ℕ) : Buyer (Fin (n + 1)) where
  start := 0
  act i p := decide (i.val < n ∧ p < r i.val)
  update i p := if h : i.val < n ∧ p < r i.val then ⟨i.val + 1, Nat.succ_lt_succ h.1⟩ else i

theorem capped_bound (dec : Antitone r) (n : ℕ) (tail : ∀ j, pool r j ≤ pool r n + B) :
    Fixed r (capped r n) B := by
  intro p hp t k len
  have best := greedy_bound dec (capped r n) Fin.val n
    (by
      intro m q a
      simp only [capped, decide_eq_true_eq] at a
      exact ⟨a.2.le, by simp [capped, a]⟩)
    (by
      intro m q a
      simp only [capped, decide_eq_false_iff_not] at a
      exact ⟨by simp [capped, a], fun lt => le_of_not_gt (fun l => a ⟨lt, l⟩)⟩)
    p 0 t (min n k) (by omega) (by simp)
  simp only [Fin.val_zero, Nat.zero_add] at best
  change net r p k - net r p (buys (capped r n) p 0 t) ≤ B
  rcases le_total k n with le | le
  · rw [min_eq_right le] at best
    linarith only [best, tail n]
  · rw [min_eq_left le] at best
    have cost := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr le) hp.le
    unfold net at *
    linarith only [best, cost, tail k]

theorem fixed_iff (pos : ∀ i, 0 ≤ r i) (dec : Antitone r)
    (fade : Tendsto r atTop (nhds 0)) (n : ℕ) :
    (∃ D : Buyer (Fin (n + 1)), Fixed r D B) ↔ ∀ t, pool r t ≤ pool r n + B := by
  constructor
  · rintro ⟨D, h⟩
    simpa using h.tests.tail pos fade
  · exact fun bound => ⟨_, capped_bound dec n bound⟩

/-- One lifetime at a positive price and an arbitrary stopping time.
Only the price is visible during the run. -/
structure Episode where
  price : ℝ
  positive : 0 < price
  length : ℕ
  alternative : ℕ
  valid : alternative ≤ length

/-- Both worlds get a fresh supply. The register may carry information
between episodes and sees the reset signal. -/
def renew (r : ℕ → ℝ) (C : Buyer M) (reset : M → M) : Process M Episode ℝ where
  step m e := reset ((fun s => C.update s e.price)^[e.length] m)
  charge m e := net r e.price e.alternative - net r e.price (buys C e.price m e.length)

/-- A minimum of the potential over admissible register states cannot
spend any budget. Starting there must solve every single episode exactly. -/
theorem renewal_exact [Finite M] {reset : M → M}
    (h : (renew r C reset).Bounded C.start B) :
    ∃ m, Fixed r { C with start := m } 0 := by
  obtain ⟨keep, V, start, _, step⟩ := (Process.bounded_iff _ _ _).mp h
  obtain ⟨m, hm, least⟩ := Set.exists_min_image {m | keep m} V (Set.toFinite _) ⟨_, start⟩
  refine ⟨m, ?_⟩
  intro p hp t k len
  let e : Episode := ⟨p, hp, t, k, len⟩
  obtain ⟨next, pay⟩ := (step m hm).2 e
  have same (s : M) (u : ℕ) : buys { C with start := m } p s u = buys C p s u := by
    induction u generalizing s with
    | zero => rfl
    | succ u ih => simp only [buys, ih]
  rw [same]
  change (renew r C reset).charge m e ≤ 0
  linarith only [pay, least _ next]

/-- Unlimited renewals turn a tail budget into a strict cutoff.
Even arbitrary deterministic memory updates on a reset cannot help. -/
theorem renewal_iff (pos : ∀ i, 0 ≤ r i) (dec : Antitone r)
    (fade : Tendsto r atTop (nhds 0)) (n : ℕ) :
    (∃ D : Buyer (Fin (n + 1)), ∃ reset b, (renew r D reset).Bounded D.start b) ↔
      r n = 0 := by
  constructor
  · rintro ⟨D, reset, b, h⟩
    obtain ⟨m, exactAt⟩ := renewal_exact h
    have tail := (fixed_iff pos dec fade n).mp ⟨_, exactAt⟩ (n + 1)
    rw [pool_succ] at tail
    linarith [pos n]
  · intro last
    have tail (j : ℕ) : pool r j ≤ pool r n + 0 := by
      induction j with
      | zero => simpa using pool_mono pos (Nat.zero_le n)
      | succ j ih =>
        by_cases early : j < n
        · simpa using pool_mono pos (show j + 1 ≤ n from early)
        · rw [pool_succ]
          linarith only [ih, last, dec (le_of_not_gt early)]
    obtain ⟨D, ok⟩ := (fixed_iff pos dec fade n).mpr tail
    refine ⟨D, fun _ => D.start, 0, Process.Certificate.bounded _ ?_⟩
    refine ⟨fun m => m = D.start, fun _ => 0, rfl, le_rfl, ?_⟩
    rintro _ rfl
    refine ⟨le_rfl, fun e => ⟨rfl, ?_⟩⟩
    rw [add_zero]
    exact ok e.price e.positive e.length e.alternative e.valid

end Rati.Bridge.LifetimeRegret.Consumption

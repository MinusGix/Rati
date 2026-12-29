/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveReader

/-!
# Trading at selected dates

A strictly increasing clock may wait arbitrarily long for confirmation.
A reader on the sampled stream can run on the whole stream by ignoring
other dates. After an order, unselected days only remove possible worlds.
Thus exploitation transfers exactly in both directions.
-/

namespace Rati.LogicalInduction.Universal.Effective.Reader

variable {ι Φ World : Type*} {test : ι → ℚ → Bool} {claim : ℕ → Φ}
  {W : WorldStream World} {eval : World → Φ → ℚ}
  {P Q : Market Φ ℚ} {p : Φ → ℚ} {c : ℚ}

open Finset

namespace Clock

variable {t : ℕ → ℕ} {m n : ℕ}

def stream (W : WorldStream World) (inc : StrictMono t) : WorldStream World where
  atDay k := W.atDay (t k)
  anti _ _ le := W.anti (inc.monotone le)

def feature (t : ℕ → ℕ) : ExpressibleFeature Φ ℚ → ExpressibleFeature Φ ℚ
  | .const x => .const x
  | .price i j => .price (t i) j
  | .add f g => .add (feature t f) (feature t g)
  | .mul f g => .mul (feature t f) (feature t g)
  | .max f g => .max (feature t f) (feature t g)
  | .safeInv f => .safeInv (feature t f)

theorem rank (inc : StrictMono t) (f : ExpressibleFeature Φ ℚ) :
    (feature t f).rank ≤ t f.rank := by
  induction f with
  | const => exact Nat.zero_le _
  | price => exact le_rfl
  | add _ _ a b | mul _ _ a b | max _ _ a b =>
    exact max_le (a.trans (inc.monotone (le_max_left ..)))
      (b.trans (inc.monotone (le_max_right ..)))
  | safeInv _ h => exact h

theorem value (t : ℕ → ℕ) (P : Market Φ ℚ) (f : ExpressibleFeature Φ ℚ) :
    (feature t f).eval P = f.eval (P ∘ t) := by
  induction f <;> simp [feature, ExpressibleFeature.eval, *]

def shift (t : ℕ → ℕ) (s : DayStrategy Φ ℚ) : DayStrategy Φ ℚ :=
  ⟨s.orders.map fun o => (o.1, feature t o.2)⟩

theorem shift_rank (inc : StrictMono t) (s : DayStrategy Φ ℚ) :
    (shift t s).rank ≤ t s.rank := by
  obtain ⟨l⟩ := s
  unfold shift DayStrategy.rank
  induction l with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    exact max_le ((rank inc a.2).trans (inc.monotone (le_max_left ..)))
      (ih.trans (inc.monotone (le_max_right ..)))

theorem shift_eq (t : ℕ → ℕ) (P : Market Φ ℚ) (s : DayStrategy Φ ℚ) :
    (shift t s).toPortfolio P = s.toPortfolio (P ∘ t) := by
  obtain ⟨l⟩ := s
  unfold shift DayStrategy.toPortfolio
  induction l <;> simp [value, *]

/-- Pull back the public vectors along the clock. The zero case is
irrelevant at a selected date by strict monotonicity. -/
def past (t : ℕ → ℕ) (h : Fin n → Φ → ℚ) (k : ℕ) (i : Fin k) : Φ → ℚ :=
  if hi : t i.val < n then h ⟨_, hi⟩ else 0

noncomputable def delay (inc : StrictMono t) (r : Reader ι Φ) : Reader ι Φ where
  ask n h := let k := Function.invFun t n
    if t k = n then r.ask k (past t h k) else ∅
  orders n h b := let k := Function.invFun t n
    if t k = n then shift t (r.orders k (past t h k) b) else ⟨[]⟩
  rank n h b := by
    dsimp only
    split
    · next eq =>
      exact (shift_rank inc _).trans ((inc.monotone (r.rank ..)).trans eq.le)
    exact Nat.zero_le _

theorem at_tick (inc : StrictMono t) (r : Reader ι Φ) (test : ι → ℚ → Bool)
    (claim : ℕ → Φ) (P : Market Φ ℚ) (k : ℕ) :
    (delay inc r).trade test claim P (t k) =
      r.trade test (claim ∘ t) (P ∘ t) k := by
  have eq : past t (fun i : Fin (t k) => P i.val) k = fun j => P (t j.val) := by
    funext j
    simp [past, inc j.isLt]
  have back : Function.invFun t (t k) = k := Function.leftInverse_invFun inc.injective k
  simp only [trade, choose, delay]
  rw [back, eq, ite_eq_left rfl, ite_eq_left rfl, shift_eq]
  rfl

theorem between (inc : StrictMono t) (r : Reader ι Φ) (test : ι → ℚ → Bool)
    (claim : ℕ → Φ) (P : Market Φ ℚ) (miss : ∀ k, t k ≠ n) :
    (delay inc r).trade test claim P n = 0 := by
  simp [trade, choose, delay, miss, DayStrategy.toPortfolio]

private theorem count_before (inc : StrictMono t) {T U : Trader Φ ℚ}
    (tick : ∀ k, T (t k) = U k) (skip : ∀ n, (∀ k, t k ≠ n) → T n = 0)
    (P : Market Φ ℚ) (eval : World → Φ → ℚ) (N : ℕ) :
    ∃ m, (∀ k, t k < N ↔ k < m) ∧ ∀ w,
      ∑ i ∈ range N, dayProfit P eval T w i =
        ∑ j ∈ range m, dayProfit (P ∘ t) eval U w j := by
  induction N with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨m, prior, eq⟩ := ih
    have lower : n ≤ t m := le_of_not_gt (by rw [prior]; exact lt_irrefl _)
    rcases lower.eq_or_lt with hit | wait
    · subst n
      refine ⟨m+1, fun k => ?_, fun w => ?_⟩
      · simpa only [Nat.lt_succ_iff] using
          (inc.le_iff_le : t k ≤ t m ↔ k ≤ m)
      rw [sum_range_succ, sum_range_succ, eq]
      simp only [dayProfit, tick]
      rfl
    have miss (k) : t k ≠ n := by
      intro h
      have ge : m ≤ k := le_of_not_gt (by rw [← prior, h]; exact lt_irrefl _)
      exact h.not_gt (wait.trans_le (inc.monotone ge))
    refine ⟨m, fun k => ?_, fun w => ?_⟩
    · rw [← prior]
      have := miss k
      omega
    rw [sum_range_succ, eq]
    simp [dayProfit, skip n miss, portfolioProfit]

theorem profit_at (inc : StrictMono t) {T U : Trader Φ ℚ}
    (tick : ∀ k, T (t k) = U k) (skip : ∀ n, (∀ k, t k ≠ n) → T n = 0)
    (P : Market Φ ℚ) (eval : World → Φ → ℚ) (w : World) (n : ℕ) :
    worldProfit P eval T w (t n) =
      worldProfit (P ∘ t) eval U w n := by
  obtain ⟨m, spec, eq⟩ := count_before inc tick skip P eval (t n + 1)
  have lower := (spec n).mp (Nat.lt_succ_self _)
  have next : m ≤ n+1 := le_of_not_gt (fun h =>
    (spec (n+1)).not.mp (not_lt.mpr (inc (Nat.lt_succ_self n))) h)
  obtain rfl : m = n+1 := by omega
  exact eq w

private theorem snapshot (inc : StrictMono t) {T U : Trader Φ ℚ}
    (tick : ∀ k, T (t k) = U k) (skip : ∀ n, (∀ k, t k ≠ n) → T n = 0)
    (P : Market Φ ℚ) (eval : World → Φ → ℚ) (w : World) (N : ℕ) :
    worldProfit P eval T w N = 0 ∨
    ∃ k, t k ≤ N ∧ worldProfit P eval T w N =
      worldProfit (P ∘ t) eval U w k := by
  obtain ⟨m, spec, eq⟩ := count_before inc tick skip P eval (N+1)
  cases m with
  | zero => left; simpa only [worldProfit, range_zero, sum_empty] using eq w
  | succ k => exact .inr ⟨k, Nat.le_of_lt_succ ((spec k).mpr (Nat.lt_succ_self _)), eq w⟩

/-- Trading only at the selected dates preserves the entire exploitation test. -/
theorem exploits_on_clock (inc : StrictMono t) {T U : Trader Φ ℚ}
    (tick : ∀ k, T (t k) = U k) (skip : ∀ n, (∀ k, t k ≠ n) → T n = 0)
    (P : Market Φ ℚ) (W : WorldStream World) (eval : World → Φ → ℚ) :
    ExploitsStream W eval P T ↔
      ExploitsStream (stream W inc) eval (P ∘ t) U := by
  constructor
  · rintro ⟨⟨B, low⟩, high⟩
    constructor
    · exact ⟨B, fun n w hw => (low (t n) w hw).trans_eq (profit_at inc tick skip P eval _ _)⟩
    intro M
    obtain ⟨n, w, hw, big⟩ := high (max 0 M)
    rcases snapshot inc tick skip P eval w n with flat | ⟨k, le, eq⟩
    · exact ((le_max_left ..).not_gt (big.trans_eq flat)).elim
    exact ⟨k, w, W.anti le hw, ((le_max_right ..).trans_lt big).trans_eq eq⟩
  rintro ⟨⟨B, low⟩, high⟩
  constructor
  · refine ⟨max 0 B, fun n w hw => ?_⟩
    rcases snapshot inc tick skip P eval w n with flat | ⟨k, le, eq⟩
    · exact (neg_nonpos.mpr (le_max_left 0 B)).trans_eq flat.symm
    exact (neg_le_neg (le_max_right 0 B)).trans ((low k w (W.anti le hw)).trans_eq eq.symm)
  intro M
  obtain ⟨k, w, hw, big⟩ := high M
  exact ⟨t k, w, hw, big.trans_eq (profit_at inc tick skip P eval _ _).symm⟩

theorem exploits_iff (inc : StrictMono t) (r : Reader ι Φ) (test : ι → ℚ → Bool)
    (claim : ℕ → Φ) (P : Market Φ ℚ) (W : WorldStream World) (eval : World → Φ → ℚ) :
    ExploitsStream W eval P ((delay inc r).trade test claim P) ↔
      ExploitsStream (stream W inc) eval (P ∘ t) (r.trade test (claim ∘ t) (P ∘ t)) := by
  exact exploits_on_clock inc (at_tick inc r test claim P)
    (fun _ => between inc r test claim P) P W eval

end Clock

end Rati.LogicalInduction.Universal.Effective.Reader

/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EndogenousDiagonal

/-!
# Registering continuous diagonal traders

One account trades the signed discrepancy. Further accounts ignore a
positive margin shrinking to zero. Each account checks earlier open volume
before issuing a continuous order. All of them can be registered before
the price path and settlement answers have been constructed.
-/

namespace Rati.LogicalInduction.Endogenous

open Adaptive OpenFrontier

namespace Diagonal

open Bits Delay

variable (D : Diagonal) (P : Prices) {τ r : ℚ}

private def pad {n : ℕ} (h : Fin n → ℕ → ℚ) : Prices :=
  fun i => if hi : i < n then h ⟨i, hi⟩ else fun _ => 0

private def ticket (τ p : ℚ) (i : ℕ) : DayStrategy ℕ ℚ :=
  ⟨[(i, .sub
    (.max (.const 0) (.sub (.sub (.const p) (.price i i)) (.const τ)))
    (.max (.const 0) (.sub (.sub (.price i i) (.const p)) (.const τ))))]⟩

/-- The gate and threshold are chosen from the strict past. Only `ticket`
reads the candidate quote, by arithmetic and maxima. -/
def policy (τ : ℚ) : Policy ℕ where
  day i h :=
    let H := pad h
    if D.clock.openVolume (D.request H τ) i i < 1 then ticket τ (D.level H i) i else ⟨[]⟩
  causal i h := by
    dsimp only
    split <;> simp [DayStrategy.rank, ticket, ExpressibleFeature.rank]

/-- The order list evaluates to the desired quantity with precisely the
exposure gate used in the preceding accounting proof. -/
theorem policy_eq (τ : ℚ) :
    (D.policy τ).toTrader P = D.clock.trader (D.request P τ) := by
  funext n
  let H := pad (n := n) (fun d => P d.val)
  have earlier (i : ℕ) (hi : i < n) : H i = P i := dite_eq_left hi
  have same := D.clock.past (q := D.request H τ) (r := D.request P τ) n
    (fun i hi => D.request_past τ i (fun d hd => earlier d (hd.trans_lt hi)))
  unfold Policy.toTrader policy
  dsimp only
  rw [D.level_past n earlier, same]
  unfold trader fill
  split <;> simp [ticket, DayStrategy.toPortfolio, ExpressibleFeature.eval, request]

/-- Account zero trades the full discrepancy. -/
def radius : ℕ → ℚ
  | 0 => 0
  | i+1 => 1 / ((i : ℚ)+1)

theorem small_radius {ε : ℚ} (pos : 0 < ε) :
    ∃ k, 0 < radius k ∧ radius k < ε := by
  obtain ⟨i, hi⟩ := exists_nat_gt (1/ε)
  refine ⟨i+1, by rw [radius]; positivity, ?_⟩
  rw [radius, div_lt_iff₀ (by positivity : 0 < (i : ℚ)+1)]
  linarith [(div_lt_iff₀ pos).mp hi]

variable (base : ℕ → Policy ℕ)

/-- Interleave a completely arbitrary bank of other adaptive policies. -/
def bank (i : ℕ) : Policy ℕ :=
  if i % 2 = 0 then D.policy (radius (i / 2)) else base (i / 2)

theorem even (k : ℕ) : D.bank base (2*k) = D.policy (radius k) := by
  simp [bank]

theorem odd (k : ℕ) : D.bank base (2*k+1) = base k := by
  rw [bank, ite_eq_right (by omega), show (2*k+1)/2 = k by omega]

noncomputable def registered : Set (Trader ℕ ℚ) := Set.range (fun i => (D.bank base i).toTrader P)

theorem member (k : ℕ) :
    D.clock.trader (D.request P (radius k)) ∈ D.registered P base :=
  ⟨2*k, by simp only [D.even, D.policy_eq]⟩

theorem base_member (k : ℕ) : (base k).toTrader P ∈ D.registered P base :=
  ⟨2*k+1, by simp only [D.odd]⟩

def Protected : Prop :=
  IsLogicalInductorStream (D.bits.stream P) bitPayoff (D.registered P base) P

/-- An interior target needs only the first account. The bound includes
all dates when its order was skipped, even with unbounded delays. -/
theorem absolute_of_first (hp : Priced P) (pos : 0 < r) (inside : D.Interior P r)
    (safe : ¬ ExploitsStream (D.bits.stream P) bitPayoff P ((D.policy 0).toTrader P)) :
    FiniteVolume (fun i => P i i - D.level P i) := by
  rw [D.policy_eq] at safe
  have h := D.bits.volume P _ hp (D.request_unit P hp le_rfl) pos (D.interior_gain P inside) safe
  simpa only [FiniteVolume, D.request_size P le_rfl, sub_zero, max_eq_right (abs_nonneg (_ : ℚ))]
    using h

/-- With arbitrary unit-interval targets the positive-margin accounts force
tracking. Today's target may be unrelated to yesterday's. -/
theorem tracks (hp : Priced P) (safe : D.Protected P base) {ε : ℚ} (pos : 0 < ε) :
    ∃ s, ∀ i ≥ s, |P i i - D.level P i| < ε := by
  obtain ⟨k, hk, small⟩ := small_radius (half_pos pos)
  have h := D.bits.volume P _ hp (D.request_unit P hp hk.le) hk
    (D.margin_gain P hk.le) (safe _ (D.member P base k))
  obtain ⟨s, hs⟩ := h.vanish (half_pos pos)
  refine ⟨s, fun i hi => ?_⟩
  have bound := hs i hi
  rw [D.request_size P hk.le] at bound
  linarith [(max_lt_iff.mp bound).2]

theorem excludes_hard (hp : Priced P) (safe : D.Protected P base)
    (pos : 0 < r) (inside : D.Interior P r) :
    D.clock.trader (D.hard P) ∉ D.registered P base :=
  fun mem => safe _ mem (D.hard_exploits P hp pos inside)

end Diagonal

end Rati.LogicalInduction.Endogenous

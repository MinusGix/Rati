/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveSpreadBound
import Rati.LogicalInduction.EffectiveSpreadStage

/-!
# Two separate readers of one price each

Both policies can reconstruct a shared stage from strictly earlier
prices. Neither order list can use the other policy's current signal.
Each hedge has bounded losses. If one policy sells at full size on
every stage change, with the identity of the seller free to vary,
at least one of the two has unbounded peaks.
-/

namespace Rati.LogicalInduction.Universal.Effective.Spread

open Adaptive

variable {σ Φ World : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {s : ℕ → ℚ → σ} {claim : ℕ → Φ} {pin : ℕ → Bool}

open Finset Reader

variable {τ : Type*} {f : ℚ → σ} {g : ℚ → τ}
  {P Q : Market (Option Φ) ℚ} {v : World} {j : ℕ → Option Φ}

/-- The signal is a function of the quote itself. -/
noncomputable def read (f : ℚ → σ) (j : ℕ → Option Φ) (r : σ → Policy (Option Φ))
    (P : Market (Option Φ) ℚ) : Trader (Option Φ) ℚ :=
  fun n => (r (f (P n (j n)))).toTrader P n

def priceGap (claim : ℕ → Φ) (P : Market (Option Φ) ℚ) (n : ℕ) :=
  P n none - P n (some (claim n))

structure Orders (σ Φ : Type*) where
  size : ℕ → ℕ → σ → ExpressibleFeature (Option Φ) ℚ
  rank : ∀ n k b, (size n k b).rank ≤ n

namespace Orders

variable (r : Orders σ Φ)

def atPrice (f : ℚ → σ) (j : ℕ → Option Φ) (P : Market (Option Φ) ℚ) (n k : ℕ) : ℚ :=
  (r.size n k (f (P n (j n)))).eval P

theorem agree (f : ℚ → σ) (j : ℕ → Option Φ) (n : ℕ) (same : ∀ i ≤ n, P i = Q i) :
    r.atPrice f j P n = r.atPrice f j Q n := by
  funext k
  rw [atPrice, atPrice, same n le_rfl]
  exact (r.size _ _ _).eval_causal (fun i hi => same i (hi.trans (r.rank ..)))

variable (claim : ℕ → Φ) (hit : Market (Option Φ) ℚ → ℕ → ℕ → Bool)

private def fill {n : ℕ} (h : Fin n → Option Φ → ℚ) : Market (Option Φ) ℚ :=
  fun t => if ht : t < n then h ⟨t, ht⟩ else 0

def policy : σ → Policy (Option Φ) :=
  fun b => {
    day n h :=
      let z := r.size n (Stage.count (hit (fill h)) n) b
      ⟨[(some (claim n), z), (none, .neg z)]⟩
    causal n h := by simp [DayStrategy.rank, r.rank] }

/-- The stage used to select today's expression is fixed before the signal arrives. -/
theorem policy_day (n : ℕ) (h : Fin n → Option Φ → ℚ) :
    ∃ k, ∀ b, (r.policy claim hit b).day n h =
      ⟨[(some (claim n), r.size n k b), (none, .neg (r.size n k b))]⟩ :=
  ⟨Stage.count (hit (fill h)) n, fun _ => rfl⟩

def qty (f : ℚ → σ) (j : ℕ → Option Φ) (P : Market (Option Φ) ℚ) (n : ℕ) :=
  r.atPrice f j P n (Stage.count (hit P) n)

def Prior (hit : Market (Option Φ) ℚ → ℕ → ℕ → Bool) : Prop :=
  ∀ P Q n, (∀ i ≤ n, P i = Q i) → hit P n = hit Q n

/-- Along a realized path the policy uses the actual count of earlier sales. -/
theorem policy_eq (prior : Prior hit) (P : Market (Option Φ) ℚ) (n : ℕ) (b : σ) :
    (r.policy claim hit b).day n (fun i => P i.val) =
      let z := r.size n (Stage.count (hit P) n) b
      ⟨[(some (claim n), z), (none, .neg z)]⟩ := by
  have past : Stage.count (hit (fill fun i : Fin n => P i.val)) n = Stage.count (hit P) n :=
    Stage.past n fun _ hi => prior _ _ _ fun _ le => dite_eq_left (le.trans_lt hi)
  simp only [policy, past]

theorem step (prior : Prior hit) (f : ℚ → σ) (j : ℕ → Option Φ)
    (P : Market (Option Φ) ℚ) (eval : World → Φ → ℚ) (w : Option World) (n : ℕ) :
    dayProfit P (pay eval) (read f j (r.policy claim hit) P) w n =
      r.qty hit f j P n * priceGap claim P n -
      r.qty hit f j P n * (pay eval w none - pay eval w (some (claim n))) := by
  simp only [dayProfit, read, Policy.toTrader, policy_eq r claim hit prior, DayStrategy.toPortfolio,
    List.foldr_cons, List.foldr_nil, portfolioProfit_add, portfolioProfit_single,
    portfolioProfit_zero, ExpressibleFeature.eval_neg, qty, atPrice, priceGap]
  ring

variable {r claim hit}
  (prior : Prior hit) (play : Stage.Plays (hit P) (priceGap claim P) (r.qty hit f j P))

include prior play

theorem risk (cap : BoundedLoss W eval claim)
    (unit : ∀ w ∈ W.atDay 0, ∀ i, 0 ≤ eval w i ∧ eval w i ≤ 1) :
    BoundedBelowStream (worlds W) (pay eval) P (read f j (r.policy claim hit) P) := by
  obtain ⟨L, pos, le⟩ := cap
  refine ⟨1 + L, fun n w hw => ?_⟩
  simp only [worldProfit, step _ _ _ prior, sum_sub_distrib]
  have cash := play.reserve (n + 1)
  suffices fee : (∑ i ∈ range (n + 1), r.qty hit f j P i *
      (pay eval w none - pay eval w (some (claim i)))) ≤ L by
    linarith only [cash, fee]
  cases w with
  | none => simpa [pay] using pos.le
  | some w =>
    have h := some_mem.mp hw
    refine (sum_le_sum ?_).trans (le n w h)
    exact fun i _ => mul_le_of_le_one_left
      (sub_nonneg.mpr (unit w (W.anti (Nat.zero_le _) h) _).2) (play.bounds i).2

theorem rises {k : ℕ} (cap : ∀ n, Stage.count (hit P) n ≤ k) (M : ℚ) :
    ∃ n, ∃ w ∈ (worlds W).atDay n,
      M < worldProfit P (pay eval) (read f j (r.policy claim hit) P) w n := by
  obtain ⟨n, large⟩ := play.rise cap M
  refine ⟨n, none, bottom_mem W n, ?_⟩
  simpa only [worldProfit, step _ _ _ prior, pay, sub_self, mul_zero, sub_zero] using large

theorem sale {L : ℚ}
    (cap : ∀ n, ∀ w ∈ W.atDay n, ∑ i ∈ range (n + 1), (1 - eval w (claim i)) ≤ L)
    (unit : ∀ w ∈ W.atDay 0, ∀ i, 0 ≤ eval w i ∧ eval w i ≤ 1)
    (zero : ∀ n, ∃ w ∈ W.atDay n, eval w (claim n) = 0)
    (n : ℕ) (full : r.qty hit f j P n = -((Stage.count (hit P) n : ℚ) + 1)) :
    ∃ w ∈ (worlds W).atDay n, (Stage.count (hit P) n : ℚ) - L ≤
        worldProfit P (pay eval) (read f j (r.policy claim hit) P) w n := by
  obtain ⟨w, hw, bot⟩ := zero n
  refine ⟨some w, some_mem.mpr hw, ?_⟩
  have bound := cap n w hw
  rw [sum_range_succ, bot] at bound
  have loss : (∑ i ∈ range n, r.qty hit f j P i *
      (1 - eval w (claim i))) ≤ ∑ i ∈ range n, (1 - eval w (claim i)) :=
    sum_le_sum fun i _ => mul_le_of_le_one_left
      (sub_nonneg.mpr (unit w (W.anti (Nat.zero_le _) hw) _).2) (play.bounds i).2
  have cash := play.reserve (n + 1)
  simp only [worldProfit, step _ _ _ prior, pay, sum_sub_distrib]
  rw [sum_range_succ (fun i => r.qty hit f j P i * (1 - eval w (claim i))),
    full, bot]
  linarith only [loss, bound, cash]

end Orders

end Rati.LogicalInduction.Universal.Effective.Spread

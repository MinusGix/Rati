/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactAnnouncementChainAdverse

/-!
# Exact test for predetermined schedules

Subtract the portfolio already held at a late starting date. Its value
on every later live world has a common bound. A deposit covers this
bound and the trader's risk. Spend an additional geometric reserve on
the difference between the actual prices and the worst prices.
A later large profit then gives a finite path from any positive stake.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Announcement

open BooleanFrontier
open Barrier (Solvent Family)
open Game (Funded Defeats Delayed Strategy High)
open Adaptive (Policy)
open Universal (FiniteUpside)

variable {Φ World C V I : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {D : ℕ → Set (Φ → ℚ)} {P Q H : Market Φ ℚ} {s : Set World}
  {p : Φ → ℚ} {a b : Gamble Φ ℚ} {n m i : ℕ} {c d K ε : ℚ}

namespace Chain

open Game (capital)
open Game.Replay (Request)
open Universal (blockRisk blockRisk_pos)
open Mixtures (gain)

variable {E : ℕ → Set (Φ → ℚ)} {A B : Set (Φ → ℚ)}
  {x y : (Φ → ℚ) → ℚ} {L M : Request Φ} {z : Strategy Φ} {f : Family Φ}

open Barrier (balance amount)
variable {T : Trader Φ ℚ}

theorem path_of_sequence (b : ℕ → Gamble Φ ℚ) (le : n ≤ m)
    (sol : ∀ j, n ≤ j → j ≤ m → Solvent W eval (j + 1) (b (j + 1)))
    (cheap : ∀ j, n ≤ j → j ≤ m → ∀ p ∈ D (j + 1), value (b (j + 1)) p ≤ value (b j) p)
    (hit : High W eval (m + 1) (b (m + 1))) :
    Path W eval D (n + 1) (b n) := by
  suffices ∀ i, i ≤ m → n ≤ i → Path W eval D (i + 1) (b i) from this n le le_rfl
  intro i hi
  induction hi using Nat.decreasingInduction with
  | self => intro h; exact .last (sol _ h le_rfl) (cheap _ h le_rfl) hit
  | of_succ j late ih =>
    intro h
    have le := (Nat.le_succ j).trans late
    exact .next (sol _ h le) (cheap _ h le) (ih (h.trans (Nat.le_succ _)))

noncomputable def restart (P : Market Φ ℚ) (T : Trader Φ ℚ) (K d : ℚ) (k i : ℕ) :=
  d • (((K + blockRisk i, 0) : Gamble Φ ℚ) + balance 0 P T i +
    (-1 : ℚ) • balance 0 P T k)

theorem restart_value (P : Market Φ ℚ) (T : Trader Φ ℚ) (K d : ℚ) (k i : ℕ)
    (eval : World → Φ → ℚ) (w : World) :
    value (restart P T K d k i) (eval w) =
      d * (K + blockRisk i + worldProfit P eval T w i - worldProfit P eval T w k) := by
  simp only [restart, value_scale, value_add, amount, value_cash, zero_add, neg_one_mul,
    sub_eq_add_neg]

theorem price (P : Market Φ ℚ) (T : Trader Φ ℚ) (K d : ℚ) (k i : ℕ) (p : Φ → ℚ) :
    value (restart P T K d k i) p =
      d * (K + blockRisk i + worldProfit P id T p i - worldProfit P id T p k) :=
  restart_value P T K d k i id p

theorem affordable (h : Worst D P T (i + 1)) (K : ℚ) (dp : 0 < d) (k : ℕ) :
    ∀ p ∈ D (i + 1), value (restart P T K d k (i + 1)) p ≤ value (restart P T K d k i) p := by
  intro p hp
  rw [price P T _ _ _ _ p, price P T _ _ _ _ p, worldProfit_succ,
    dayProfit, Universal.profit_value]
  apply mul_le_mul_of_nonneg_left _ dp.le
  have diff : blockRisk i = blockRisk (i + 1) + (blockRisk (i + 1) : ℚ) := by
    rw [blockRisk, blockRisk, pow_succ _ (i + 1)]
    ring
  simp only [id_eq]
  linarith only [diff, h p hp]

theorem paths_of_worst (cap : ∀ j, FiniteUpside (W.atDay j) eval Set.univ)
    (charge : ∀ j ≥ i, (W.atDay j).Nonempty → Worst D P T j)
    (hit : ExploitsStream W eval P T) (n : ℕ) (pos : 0 < c) : Path W eval D n (c, 0) := by
  obtain ⟨⟨B, low⟩, high⟩ := hit
  let k := max n i
  obtain ⟨C, nn, prefixCap⟩ := Universal.upper_prefix (allowed := fun _ => Set.univ) cap
    (fun _ => trivial) low k
  let K := C + |B|
  let d := c / (K + blockRisk k)
  have kp : 0 < K + (blockRisk k : ℚ) :=
    add_pos_of_nonneg_of_pos (add_nonneg nn (abs_nonneg _)) (blockRisk_pos k)
  have dp : 0 < d := div_pos pos kp
  obtain ⟨t, w, live, big⟩ := high (C + 1 / d)
  have after : k < t := lt_of_not_ge fun le =>
    (not_lt_of_ge (prefixCap _ le _ live).2)
      ((lt_add_of_pos_right _ (by positivity : 0 < 1 / d)).trans big)
  obtain ⟨m, rfl⟩ : ∃ m, t = m + 1 := ⟨t-1, by omega⟩
  have le : k ≤ m := by omega
  let b := restart P T K d k
  have capK v hv := (prefixCap k le_rfl v hv).2
  have path : Path W eval D (k+1) (b k) := by
    apply path_of_sequence b le
    · intro j start _ v hv
      unfold b
      rw [restart_value]
      refine mul_nonneg dp.le ?_
      unfold K
      linarith only [le_abs_self B, low _ v hv, capK v (W.anti (start.trans (Nat.le_succ _)) hv),
        blockRisk_pos (R := ℚ) (j+1)]
    · intro j start endAt
      exact affordable (charge _ (((le_max_right ..).trans start).trans (Nat.le_succ _))
        ⟨w, W.anti (Nat.succ_le_succ endAt) live⟩) K dp k
    refine ⟨w, live, ?_⟩
    unfold b
    rw [restart_value, ← div_lt_iff₀' dp]
    unfold K
    linarith only [big, capK w (W.anti after.le live), abs_nonneg B, nn,
      blockRisk_pos (R := ℚ) (m+1)]
  apply Path.wait (m := k+1) _ (fun _ _ => by simpa using pos.le)
    ((le_max_left ..).trans (Nat.le_succ _))
  refine path.afford fun p _ => ?_
  unfold b
  rw [price P T _ _ _ _ p, add_sub_cancel_right, value_cash]
  exact (div_mul_cancel₀ c kp.ne').le

theorem Test.openLoop (h : Test W eval D) : OpenLoop W eval D := by
  obtain ⟨full, cap, n, c, pos, stop⟩ := h
  intro T
  obtain ⟨P, fit, charge⟩ := adverse full W eval T
  refine ⟨P, fit, fun hit => ?_⟩
  obtain ⟨i, worst⟩ := charge hit.1
  exact stop (paths_of_worst cap worst hit n pos)

theorem open_iff : OpenLoop W eval D ↔ Test W eval D :=
  ⟨test_of_open, Test.openLoop⟩

end Chain

end Announcement

end Rati.LogicalInduction.Compact

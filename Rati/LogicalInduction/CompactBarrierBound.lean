/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactBarrierAccounts

/-!
# A barrier controls the whole family

The excess over the barrier grows by at most the allocation for
the new account. A uniform depth bound converts the resulting
capital bound into an upper bound on every live mark.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Barrier

open BooleanFrontier
open Universal (Centered)

variable {Φ World C V : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {D : ℕ → Set (Φ → ℚ)} {P Q : Market Φ ℚ} {T : Trader Φ ℚ} {f g : Family Φ}
  {n i m : ℕ} {p : Φ → ℚ} {K : ℚ} {a : Gamble Φ ℚ}

variable {b : ℕ → (Φ → ℚ) → ℚ} {r : Rule Φ}

theorem invariant (h : Interior W eval D K)
    (rule : Admits W eval D b r) (initial : P 0 ∈ D 0) (room : 1 / 2 ≤ b 0 (P 0))
    (step : ∀ n, P (n + 1) = r n (P n) (pool W eval f P n)) (n) :
    P n ∈ D n ∧ value (pool W eval f P n) (P n) - b n (P n) ≤
      (∑ i ∈ range (n + 1), weight i) - 1 / 2 := by
  induction n with
  | zero =>
    refine ⟨initial, ?_⟩
    simp only [pool, zero_add, sum_range_one]
    exact sub_le_sub (entry _) room
  | succ n ih =>
    have enough := sub_nonpos.mp (ih.2.trans (sub_nonpos.mpr (allocation n)))
    have after := rule n _ _ ih.1 (solvent_pool W eval f P n) enough
    rw [← step n] at after
    refine ⟨after.1, ?_⟩
    rw [sum_range_succ]
    linarith only [pool_step (f := f) h after.1, after.2, ih.2]

theorem account_bound (h : Interior W eval D K)
    (inside : P n ∈ D n) (cap : value (pool W eval f P n) (P n) ≤ 1) (late : i ≤ n)
    (live : Active W eval f P i n) (w) (hw : w ∈ W.atDay n) :
    worldProfit P eval (f i.unpair.1 P) w n ≤ (K+1) / share f P i - deposit i := by
  have under : value (account W eval f P i n) (P n) ≤ 1 := by
    rw [pool, value_sum] at cap
    apply le_trans _ cap
    exact single_le_sum (fun j _ => h.quote inside (solvent W eval f P j n))
      (mem_range.mpr (Nat.lt_succ_of_le late))
  have top := (h.compare inside (solvent W eval f P i n) w hw).trans
    (mul_le_mul_of_nonneg_left under (by linarith only [h.nn]))
  rw [account, ite_eq_left live, value_scale, book, amount, mul_one] at top
  rw [le_sub_iff_add_le, le_div_iff₀ (share_pos ..), add_comm, mul_comm]
  exact top

theorem protected_by_pool (h : Interior W eval D K) (fit : Panel.Fits D P)
    (cap : ∀ n, value (pool W eval f P n) (P n) ≤ 1) :
    Protects W eval f P := by
  apply protects_iff.mpr
  rintro k ⟨⟨B, risk⟩, above⟩
  obtain ⟨m, high⟩ := exists_nat_gt B
  let i := Nat.pair k m
  have index : i.unpair.1 = k := by simp [i]
  have cover : B ≤ deposit i := by simp [deposit, i]; linarith
  have on (n) : Active W eval f P i n := by
    intro t _ w hw
    rw [book, amount, index]
    linarith only [risk t w hw, cover]
  have localCap (t) : Universal.FiniteUpside (W.atDay t) eval Set.univ :=
    (h.center t (P t) (fit t)).finiteUpside
  obtain ⟨A, _, earlyCap⟩ := Universal.upper_prefix (allowed := fun _ => Set.univ) localCap
    (fun _ => trivial) risk i
  obtain ⟨n, w, hw, gain⟩ := above (max A ((K+1) / share f P i - deposit i))
  rcases le_total n i with early | late
  · exact gain.not_ge ((earlyCap n early w hw).2.trans (le_max_left ..))
  have le := account_bound h (fit n) (cap n) late (on n) w hw
  rw [index] at le
  exact gain.not_ge (le.trans (le_max_right ..))

theorem safe (c : Certificate W eval D b) (h : Interior W eval D K)
    (rule : Admits W eval D b r) (initial : P 0 ∈ D 0) (room : 1 / 2 ≤ b 0 (P 0))
    (step : ∀ n, P (n + 1) = r n (P n) (pool W eval f P n)) :
    Panel.Fits D P ∧ Protects W eval f P := by
  have cap := invariant h rule initial room step
  have fit : Panel.Fits D P := fun n => (cap n).1
  refine ⟨fit, protected_by_pool h fit fun n => ?_⟩
  exact (sub_nonpos.mp ((cap n).2.trans (sub_nonpos.mpr (allocation n)))).trans
    (c.limit n _ (fit n))

end Barrier

end Rati.LogicalInduction.Compact

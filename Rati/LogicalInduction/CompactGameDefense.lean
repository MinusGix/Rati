/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactGameCash

/-!
# Defending the joint book controls all actual marks

Each move protects a carried book costing strictly less than the
previous one. This directly bounds the marked value of every active
account, without a common bound on the depth of permitted quotes.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Game

open BooleanFrontier
open Barrier (Family Solvent)
open Universal (FiniteUpside)

variable {Φ World C V : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {D : ℕ → Set (Φ → ℚ)} {P Q : Market Φ ℚ} {T : Trader Φ ℚ} {f g : Family Φ}
  {n i m : ℕ} {p : Φ → ℚ} {K : ℚ} {a : Gamble Φ ℚ}
  {c : ℚ}

open Barrier (weight pool account share book)

variable {r : Rule Φ}

def Holds (W : WorldStream World) (eval : World → Φ → ℚ) (D : ℕ → Set (Φ → ℚ))
    (f : Family Φ) (P : Market Φ ℚ) (c : ℚ) (n : ℕ) :=
  P n ∈ D n ∧ (∀ w ∈ W.atDay n, value (carry c n (pool W eval f P n)) (eval w) ≤ 1) ∧
    ¬ Wins W eval D (n + 1) (carry c n (pool W eval f P n))

theorem holds (live : ∀ n, (W.atDay n).Nonempty)
    (defense : Defense W eval D r) (cp : 0 < c) (ok : ¬ Wins W eval D m (c, 0))
    (start : P m = r m (c, 0))
    (step : ∀ n ≥ m, P (n + 1) = r (n + 1) (carry c n (pool W eval (delay m f) P n))) :
    ∀ n ≥ m, Holds W eval D (delay m f) P c n := by
  intro n late
  induction n, late using Nat.le_induction with
  | base =>
    have safe := defense _ _ ok
    rw [← start] at safe
    exact ⟨safe.1, safe.2 _ (enough cp _) (first cp)⟩
  | succ n late ih =>
    have safe := defense _ _ ih.2.2
    rw [← step n late] at safe
    have fair := fun b (h : Barrier.Solvent W eval (n + 1) b) => safe.nonneg (live _) h
    exact ⟨safe.1, safe.2 _ (enough cp _) (next cp fair)⟩

theorem pool_upper
    (bound : ∀ w ∈ W.atDay n, value (carry c n (pool W eval f P n)) (eval w) ≤ 1)
    (cp : 0 < c) (le : i ≤ n)
    (on : Barrier.Active W eval f P i n) (w) (hw : w ∈ W.atDay n) :
    worldProfit P eval (f i.unpair.1 P) w n ≤ (1 / c) / share f P i - Barrier.deposit i := by
  have paid := bound w hw
  rw [carry_value, pool, value_sum, mul_comm, ← le_div_iff₀ cp] at paid
  have partialSum : value (account W eval f P i n) (eval w) ≤ 1/c :=
    (single_le_sum (f := fun j => value (account W eval f P j n) (eval w))
      (fun j _ => Barrier.solvent W eval f P j n w hw)
      (mem_range.mpr (Nat.lt_succ_of_le le))).trans
        ((le_add_of_nonneg_right (save_pos n).le).trans paid)
  rw [account, ite_eq_left on, value_scale, book, Barrier.amount] at partialSum
  rw [le_sub_iff_add_le, le_div_iff₀ (Barrier.share_pos ..), add_comm, mul_comm]
  exact partialSum

theorem pool_protect (cap : ∀ n, FiniteUpside (W.atDay n) eval Set.univ)
    (cp : 0 < c) (bound : ∀ n ≥ m, ∀ w ∈ W.atDay n,
      value (carry c n (pool W eval (delay m f) P n)) (eval w) ≤ 1) :
    Protects W eval f P := by
  apply protects_iff.mpr
  rintro k ⟨⟨B, risk⟩, above⟩
  obtain ⟨j, high⟩ := exists_nat_gt B
  let i := Nat.pair (m+k) j
  have eq : delay m f i.unpair.1 = f k := by simp [delay, i]
  have cover : B ≤ Barrier.deposit i := by simp [Barrier.deposit, i]; linarith
  have on (n) : Barrier.Active W eval (delay m f) P i n := by
    intro t _ w hw
    rw [book, Barrier.amount, eq]
    linarith only [risk t w hw, cover]
  obtain ⟨A, _, earlyCap⟩ := Universal.upper_prefix (allowed := fun _ => Set.univ) cap
    (fun _ => trivial) risk (max m i)
  obtain ⟨n, w, hw, gain⟩ := above
    (max A ((1 / c) / share (delay m f) P i - Barrier.deposit i))
  rcases le_total n (max m i) with early | late
  · exact gain.not_ge ((earlyCap n early w hw).2.trans (le_max_left ..))
  have le := pool_upper (bound n ((le_max_left ..).trans late)) cp
    ((le_max_right ..).trans late) (on n) w hw
  rw [eq] at le
  exact gain.not_ge (le.trans (le_max_right ..))

theorem protect (cap : ∀ n, FiniteUpside (W.atDay n) eval Set.univ)
    (cp : 0 < c) (bound : ∀ n ≥ m, Holds W eval D (delay m f) P c n) :
    Protects W eval f P :=
  pool_protect cap cp (m := m) fun n late => (bound n late).2.1

end Game

end Rati.LogicalInduction.Compact

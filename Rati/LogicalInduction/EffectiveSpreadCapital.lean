/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveSpread
import Rati.LogicalInduction.EffectiveMovingTransfer

/-!
# Two permanent balances protect the price of a common claim

A portfolio has two reference marks, one for success and one for
failure of everything. Their difference tracks the outstanding
exposure to changing the common price. A fixed mixture of both
references and any queried world retains at least three quarters
of the average reference balance.
-/

namespace Rati.LogicalInduction.Universal.Effective.Spread

open Adaptive

variable {σ Φ World : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {s : ℕ → ℚ → σ} {claim : ℕ → Φ} {pin : ℕ → Bool}

variable {P : Market Φ ℚ} {Y : Market (Option Φ) ℚ}
  {T : Trader (Option Φ) ℚ} {U : Trader Φ ℚ} {v w : World} {a : ℕ → ℚ} {B : ℚ}

def center (v : World) (B : ℚ) (g : Option World → ℚ) : ℚ :=
  B + (g none + g (some v)) / 2

def mix (v w : World) (B : ℚ) (g : Option World → ℚ) : ℚ :=
  B + 1/2 * g none + 3/8 * g (some v) + 1/8 * g (some w)

def held (v : World) (g : Option World → ℚ) : ℚ :=
  g (some v) - g none

def Liquid (v : World) (B : ℚ) (g : Option World → ℚ) : Prop :=
  -B ≤ g none ∧ -B ≤ g (some v)

variable {g h : Option World → ℚ}

theorem Liquid.nn (ok : Liquid v B g) : 0 ≤ center v B g := by
  unfold center
  linarith only [ok.1, ok.2]

theorem Liquid.low (ok : Liquid v B g) (lw : -B ≤ g (some w)) :
    3/4 * center v B g ≤ mix v w B g := by
  unfold mix center
  linarith only [lw, ok.1]

theorem Liquid.peak (ok : Liquid v B g) (lw : -B ≤ g (some w)) :
    B + g (some w) ≤ 8 * mix v w B g ∧ B + g none ≤ 8 * mix v w B g := by
  unfold mix
  constructor <;> linarith only [lw, ok.1, ok.2]

theorem Liquid.change (before : Liquid v B g) (after : Liquid v B h) {d : ℚ} (nn : 0 ≤ d) :
    -(2 * d * (center v B h + center v B g)) ≤ d * (held v h - held v g) := by
  rw [mul_assoc, mul_left_comm, ← mul_neg]
  apply mul_le_mul_of_nonneg_left _ nn
  unfold center held
  linarith only [before.1, after.2]

noncomputable def amounts (eval : World → Φ → ℚ) (Y : Market (Option Φ) ℚ)
    (T : Trader (Option Φ) ℚ) (n : ℕ) (w : Option World) : ℚ :=
  worldProfit Y (pay eval) T w n

noncomputable def balance (v : World) (B : ℚ) (eval : World → Φ → ℚ)
    (Y : Market (Option Φ) ℚ) (T : Trader (Option Φ) ℚ) (n : ℕ) :=
  center v B (amounts eval Y T n)

def Tracks (v : World) (eval : World → Φ → ℚ) (P : Market Φ ℚ)
    (Y : Market (Option Φ) ℚ) (T : Trader (Option Φ) ℚ)
    (a : ℕ → ℚ) (U : Trader Φ ℚ) : Prop :=
  ∀ w n, let f := fun z => dayProfit Y (pay eval) T z n
         dayProfit P eval U w n =
           1/2 * f none + 3/8 * f (some v) + 1/8 * f (some w) +
             a n * (f (some v) - f none)

def Risk (W : WorldStream World) (eval : World → Φ → ℚ) (Y : Market (Option Φ) ℚ)
    (T : Trader (Option Φ) ℚ) (B : ℚ) : Prop :=
  ∀ n, ∀ w ∈ (worlds W).atDay n, -B ≤ amounts eval Y T n w

theorem Risk.liquid (risk : Risk W eval Y T B) (live : v ∈ W.limit) (n : ℕ) :
    Liquid v B (amounts eval Y T n) :=
  ⟨risk n none (bottom_mem W n), risk n _ (some_mem.mpr (Set.mem_iInter.mp live n))⟩

theorem Tracks.first (track : Tracks v eval P Y T a U) (w : World)
    (ok : Liquid v B (amounts eval Y T 0)) (start : 0 ≤ B) (nn : 0 ≤ a 0)
    {f : ℕ → ℚ} (pos : 0 < f 0) :
    f 0 * (mix v w B (amounts eval Y T 0) - B - 2 * a 0 * (balance v B eval Y T 0 + B)) ≤
      worldProfit P eval (Moving.weighted f U) w 0 := by
  rw [worldProfit_zero, dayProfit, Moving.weighted, portfolioProfit_smul]
  apply mul_le_mul_of_nonneg_left _ pos.le
  have initial : Liquid v B (fun _ => 0) := ⟨neg_nonpos.mpr start, neg_nonpos.mpr start⟩
  have diff := initial.change ok nn
  have step := track w 0
  unfold balance mix
  simp only [center, held, amounts, worldProfit_zero, dayProfit] at diff step ⊢
  linarith only [diff, step]

theorem Tracks.next (track : Tracks v eval P Y T a U) (w : World) (n : ℕ)
    (ok : ∀ i, Liquid v B (amounts eval Y T i))
    (nn : 0 ≤ a (n + 1)) {f : ℕ → ℚ} (pos : 0 < f (n + 1)) :
    f (n + 1) * (mix v w B (amounts eval Y T (n + 1)) - mix v w B (amounts eval Y T n)
      - 2 * a (n + 1) * (balance v B eval Y T (n + 1) + balance v B eval Y T n)) ≤
      worldProfit P eval (Moving.weighted f U) w (n + 1) -
        worldProfit P eval (Moving.weighted f U) w n := by
  rw [worldProfit_succ, add_sub_cancel_left, dayProfit, Moving.weighted, portfolioProfit_smul]
  apply mul_le_mul_of_nonneg_left _ pos.le
  have diff := (ok n).change (ok (n + 1)) nn
  have step := track w (n + 1)
  unfold balance mix
  simp only [center, held, amounts, worldProfit_succ, dayProfit] at diff step ⊢
  linarith only [diff, step]

end Rati.LogicalInduction.Universal.Effective.Spread

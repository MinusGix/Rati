/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveSpreadCapital
import Rati.LogicalInduction.EffectiveSpreadReserve

/-!
# Transferring a profitable strategy with one exact quote

Reprice the common risk by a summable amount each day. The common
position is controlled by the actual pair of reference balances. As
their average raises its record, reduce the stake for the next trade.
A bounded simulated profit forces the total banked credits to be
bounded, which keeps the stake above a positive constant.
-/

namespace Rati.LogicalInduction.Universal.Effective.Spread

open Adaptive

variable {σ Φ World : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {s : ℕ → ℚ → σ} {claim : ℕ → Φ} {pin : ℕ → Bool}

open Finset

variable {P : Market Φ ℚ} {Y : Market (Option Φ) ℚ}
  {T : Trader (Option Φ) ℚ} {U : Trader Φ ℚ} {v w : World} {a : ℕ → ℚ} {B : ℚ}

theorem Tracks.exploits (track : Tracks v eval P Y T a U) (live : v ∈ W.limit)
    (small : ∀ i, 0 ≤ a i ∧ a i ≤ 1 / 8) (cost : FiniteCost a)
    (start : 1 ≤ B) (risk : Risk W eval Y T B)
    (high : UnboundedAboveStream (worlds W) (pay eval) Y T) :
    ExploitsStream W eval P (Moving.weighted (fraction (balance v B eval Y T)) U) := by
  let E := balance v B eval Y T
  let f := fraction E
  let V (z : World) (n : ℕ) := mix v z B (amounts eval Y T n)
  let G (z : World) (n : ℕ) := worldProfit P eval (Moving.weighted f U) z n
  let credit (i : ℕ) := (f i - f (i + 1)) * E i
  have ok := risk.liquid live
  have nn (i : ℕ) : 0 ≤ E i := (ok i).nn
  have cn : ∀ i, 0 ≤ credit i := credit_nn E nn
  have pos (i) : 0 < f i := fraction_pos E i
  have init := zero_le_one.trans start
  have low (n : ℕ) (z : World) (hz : z ∈ W.atDay n) : 3/4 * E n ≤ V z n :=
    (ok n).low (risk _ _ (some_mem.mpr hz))
  have vn (n : ℕ) (z : World) (hz : z ∈ W.atDay n) : 0 ≤ V z n :=
    (mul_nonneg (by norm_num) (nn n)).trans (low n z hz)
  obtain ⟨C, cap⟩ := cost.2
  let M := B + 2 * (1 + B) * C
  have control (n : ℕ) (z : World) (hz : z ∈ W.atDay n) :
      f (n + 1) * V z n + 1/2 * (∑ i ∈ range (n + 1), credit i) ≤ G z n + M := by
    have bound := account (U := G z) (V := V z) nn n
      (fun i hi => low i z (W.anti hi hz)) small start
      (track.first z (ok 0) init (small 0).1 (pos 0))
      (fun i => track.next z i ok (small _).1 (pos (i + 1)))
    unfold M
    rw [← add_assoc]
    exact bound.trans (add_le_add_right
      (mul_le_mul_of_nonneg_left (cap _) (by positivity)) _)
  have both (n : ℕ) (z : World) (hz : z ∈ W.atDay n) :
      f (n + 1) * V z n ≤ G z n + M ∧
      1/2 * (∑ i ∈ range (n + 1), credit i) ≤ G z n + M := by
    have bound := control n z hz
    exact ⟨(le_add_of_nonneg_right (mul_nonneg (by norm_num)
      (sum_nonneg fun i _ => cn i))).trans bound,
      (le_add_of_nonneg_left (mul_nonneg (pos _).le (vn n z hz))).trans bound⟩
  refine ⟨⟨M, fun n z hz => ?_⟩, ?_⟩
  · have bound := (mul_nonneg (pos _).le (vn n z hz)).trans (both n z hz).1
    exact neg_le_iff_add_nonneg.mpr bound
  change ∀ K, ∃ n, ∃ z ∈ W.atDay n, K < G z n
  intro K
  by_contra! bounded
  have paid : FiniteCost credit := by
    refine ⟨cn, max 0 (2 * (K + M)), ?_⟩
    rintro (_ | n)
    · simp
    have hv := Set.mem_iInter.mp live n
    apply le_trans _ (le_max_right ..)
    linarith only [(both n v hv).2, bounded n v hv]
  obtain ⟨c, cp, floor⟩ := fraction_lower nn paid
  have upper (n : ℕ) (z : World) (hz : z ∈ W.atDay n) :
      V z n ≤ (K + M) / c := by
    rw [le_div_iff₀' cp]
    exact (mul_le_mul_of_nonneg_right (floor _) (vn n z hz)).trans
      ((both n z hz).1.trans (add_le_add_left (bounded _ _ hz) _))
  obtain ⟨n, z, hz, big⟩ := high (8 * ((K + M) / c) - B)
  change _ < amounts eval Y T n z at big
  have bound (w) (hw : w ∈ W.atDay n) :
      B + amounts eval Y T n (some w) ≤ 8 * ((K + M) / c) ∧
        B + amounts eval Y T n none ≤ 8 * ((K + M) / c) := by
    have pair := (ok n).peak (risk n _ (some_mem.mpr hw))
    have cap := mul_le_mul_of_nonneg_left (upper n w hw) (by norm_num : (0 : ℚ) ≤ 8)
    exact ⟨pair.1.trans cap, pair.2.trans cap⟩
  cases z with
  | none => linarith only [big, (bound v (Set.mem_iInter.mp live n)).2]
  | some z => linarith only [big, (bound z (some_mem.mp hz)).1]

end Rati.LogicalInduction.Universal.Effective.Spread

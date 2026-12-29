/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveRelay
import Rati.LogicalInduction.EffectiveSpreadThreshold

/-!
# Coordinating two private digit answers with a later copy

For each possible pair of answers, prepare a continuous order on the
current copy which is exact when those two answers occur. The reader
of the current price interpolates between the two candidate orders for
its own answer using the gap on the later copy. Wherever this selects
the wrong endpoint or neither endpoint, the reference reader must
already be taking a full position on that later copy.
-/

namespace Rati.LogicalInduction.Universal.Effective.Corner.Relay

open Reader

private abbrev Feature := ExpressibleFeature Claim ℚ

/-- Use the later gap to switch from one order to the other. -/
private def ramp (p : ℚ) (n j : ℕ) (l u : ℚ) (a b : Feature) : Feature :=
  let e : Feature := .mul (.const p) (.sub (.price n none) (.price n (some j)))
  let r : Feature := .ctsIndGtFeature (u - l) e (.const l)
  .add (.mul (.sub (.const 1) r) a) (.mul r b)

private theorem ramp_rank (p : ℚ) {n : ℕ} (j : ℕ) (l u : ℚ) {a b : Feature}
    (ha : a.rank ≤ n) (hb : b.rank ≤ n) : (ramp p n j l u a b).rank ≤ n := by
  simp [ramp, ExpressibleFeature.rank, ExpressibleFeature.rank_ctsIndGtFeature, ha, hb]

private structure Switch (e l u a b x : ℚ) : Prop where
  bounds {L U : ℚ} : L ≤ a ∧ a ≤ U → L ≤ b ∧ b ≤ U → L ≤ x ∧ x ≤ U
  low : e ≤ l → x = a
  high : u ≤ e → x = b

private theorem ramp_spec (p : ℚ) (P : Prices) (n j : ℕ) {l u : ℚ} (lt : l < u) (a b : Feature) :
    Switch (p * gap P n j) l u (a.eval P) (b.eval P) ((ramp p n j l u a b).eval P) := by
  let r := ctsIndGt (u - l) (p * gap P n j) l
  have val : (ramp p n j l u a b).eval P = (1 - r) * a.eval P + r * b.eval P := by
    simp [ramp, r, gap, ExpressibleFeature.eval]
  rw [val]
  constructor
  · intro L U ha hb
    have nn : 0 ≤ r := ctsIndGt_nonneg ..
    have rest : 0 ≤ 1 - r := sub_nonneg.mpr (ctsIndGt_le_one ..)
    constructor
    · exact (show L = (1 - r) * L + r * L by ring).trans_le
        (add_le_add (mul_le_mul_of_nonneg_left ha.1 rest) (mul_le_mul_of_nonneg_left hb.1 nn))
    exact (add_le_add (mul_le_mul_of_nonneg_left ha.2 rest)
      (mul_le_mul_of_nonneg_left hb.2 nn)).trans_eq (by ring)
  · intro le
    simp [r, ctsIndGt_eq_zero_of_le (sub_pos.mpr lt) le]
  intro le
  have on : r = 1 := ctsIndGt_eq_one_of_ge (sub_pos.mpr lt) (by rwa [add_sub_cancel])
  simp [on]

/-- Downside of a short position that switches off at the upper threshold,
with no positive purchase at negative gaps. -/
private theorem loss {w m x d : ℚ} (wp : 0 < w) (mp : 0 < m) (bound : -m ≤ x)
    (low : d ≤ 0 → x ≤ 0) (high : w ≤ d → 0 ≤ x) : -(m * w) ≤ x * d := by
  have nn := neg_nonpos.mpr (mul_pos mp wp).le
  rcases le_total d 0 with neg | pos
  · exact nn.trans (mul_nonneg_of_nonpos_of_nonpos (low neg) neg)
  rcases le_total w d with large | small
  · exact nn.trans (mul_nonneg (high large) pos)
  rw [← neg_mul]
  exact (mul_le_mul_of_nonpos_left small (neg_nonpos.mpr mp.le)).trans
    (mul_le_mul_of_nonneg_right bound pos)

/-- The three transition intervals touch only at endpoints. If the later
position is not full, the current order must be the one for the actual
reference bit `z`. -/
private theorem settle {k : ℕ} {t e d y : ℚ} (pos : 0 < t) (z : Bool)
    (x r : Bool → ℚ)
    (buy : Switch e (8 * stake k * t) (16 * stake k * t) 0 1 (x false))
    (sell : Switch e (32 * stake k * t) (64 * stake k * t) (-lot k) 0 (x true))
    (select : Switch e (16 * stake k * t) (32 * stake k * t) (r false) (r true) y)
    (bound : ∀ c, -stake k ≤ r c ∧ r c ≤ 1)
    (below : ∀ c, d ≤ t → r c = -stake k)
    (above : ∀ c, 2 * t ≤ d → r c = 1)
    (exactOn : r z = -stake k ∨ r z = 1) : Step k t e d (x z) y := by
  have mp := stake_pos k
  have lp := lot_pos k
  have rb := select.bounds (bound false) (bound true)
  have fixed {v : ℚ} (eq : ∀ c, r c = v) : y = v := by
    have both (c) : v ≤ r c ∧ r c ≤ v := ⟨(eq c).ge, (eq c).le⟩
    exact le_antisymm (select.bounds (both false) (both true)).2
      (select.bounds (both false) (both true)).1
  have off (le : d ≤ t) : y = -stake k := fixed fun c => below c le
  have rcost : -(2 * stake k * t) ≤ y * d := by
    rw [show 2 * stake k * t = stake k * (2 * t) by ring]
    apply loss (by positivity) mp rb.1
    · intro neg
      rw [off (neg.trans pos.le)]
      exact neg_nonpos.mpr mp.le
    intro big
    exact zero_le_one.trans_eq (fixed (fun c => above c big)).symm
  have rgain (eq : y = 1) : t ≤ y * d := by
    have lt : t < d := lt_of_not_ge fun le => by linarith only [mp, off le, eq]
    simpa [eq] using lt.le
  cases z
  · have xb := buy.bounds (L := 0) (U := 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    refine ⟨⟨(neg_nonpos.mpr lp.le).trans xb.1, xb.2⟩, rb, ?_, rcost, rgain, ?_, ?_, off,
      fun le => fixed fun c => above c le⟩
    · have nn : 0 ≤ x false * e := by
        rcases le_total e 0 with neg | nn
        · rw [buy.low (neg.trans (by positivity)), zero_mul]
        exact mul_nonneg xb.1 nn
      exact (by linarith only [pos] : -t / 8 ≤ 0).trans nn
    · intro eq
      have lt : 8 * stake k * t < e := lt_of_not_ge fun le => by
        linarith only [buy.low le, eq]
      simpa [eq] using lt.le
    rcases le_total e (16 * stake k * t) with low | high
    · rw [select.low low]
      exact exactOn.imp_right Or.inl
    exact .inr (.inr (.inl (buy.high high)))
  have xb := sell.bounds (L := -lot k) (U := 0)
    ⟨le_rfl, neg_nonpos.mpr lp.le⟩ ⟨neg_nonpos.mpr lp.le, le_rfl⟩
  refine ⟨⟨xb.1, xb.2.trans zero_le_one⟩, rb, ?_, rcost, rgain, ?_, ?_, off,
      fun le => fixed fun c => above c le⟩
  · have bill : -t / 8 = -(lot k * (64 * stake k * t)) := by
      unfold lot
      field_simp
      ring
    rw [bill]
    exact loss (by positivity) lp xb.1 (fun _ => xb.2) (fun le => (sell.high le).ge)
  · intro eq
    linarith only [eq, xb.2]
  rcases le_total (32 * stake k * t) e with high | low
  · rw [select.high high]
    exact exactOn.imp_right Or.inl
  exact .inr (.inr (.inr (sell.low low)))

/-- The later gap may be expressed in units of a different position size. -/
structure ScaledChoice (p : ℚ) (n j k : ℕ) (t : ℚ) (a b : ℕ) where
  left : Bool → ExpressibleFeature Claim ℚ
  right : Bool → ExpressibleFeature Claim ℚ
  rankLeft : ∀ z, (left z).rank ≤ n
  rankRight : ∀ z, (right z).rank ≤ n
  valid : ∀ P : Prices, UnitPrices P →
    Step k t (p * gap P n j) (gap P n n)
      ((left (digit a (P n none))).eval P) ((right (digit b (P n (some n)))).eval P)

/-- Only the current transition width determines the digit precision. -/
theorem scaled_uniform {t : ℚ} (pos : 0 < t) :
    ∃ M : ℕ, ∀ (p : ℚ) (k n j a b : ℕ), M ≤ a → M ≤ b →
      Nonempty (ScaledChoice p n j k t a b) := by
  have lt : t < 2 * t := by simpa only [two_mul] using lt_add_of_pos_right t pos
  obtain ⟨N, np, small⟩ := Spread.resolution (show 0 < (2 * t - t) / 8 by
    exact div_pos (sub_pos.mpr lt) (by norm_num))
  obtain ⟨M, large⟩ := pow_unbounded_of_one_lt (4 * N) one_lt_two
  have fine (a) (ha : M ≤ a) : 4 * N ≤ 2 ^ (a + 1) :=
    large.le.trans (pow_le_pow_right₀ one_le_two (Nat.le_succ_of_le ha))
  refine ⟨M, fun p k n j a b ha hb => ?_⟩
  let menu (z w : Bool) := Classical.choice
    (Spread.Threshold.decision_of_gaps (id : ℕ → ℕ) np
      (Spread.Digit.holes np (fine a ha) z) (Spread.Digit.holes np (fine b hb) w) n k lt small)
  let left : Bool → Feature
    | false => ramp p n j (8 * stake k * t) (16 * stake k * t) (.const 0) (.const 1)
    | true => ramp p n j (32 * stake k * t) (64 * stake k * t) (.const (-lot k)) (.const 0)
  let right (w : Bool) := ramp p n j (16 * stake k * t) (32 * stake k * t)
    (menu false w).feature (menu true w).feature
  refine ⟨⟨left, right, ?_, fun w => ramp_rank p _ _ _ (menu false w).rank (menu true w).rank, ?_⟩⟩
  · intro z
    cases z <;> exact ramp_rank p _ _ _ (Nat.zero_le _) (Nat.zero_le _)
  intro P unit
  let z := digit a (P n none)
  let w := digit b (P n (some n))
  have inc {i j : ℚ} (less : i < j) : i * stake k * t < j * stake k * t :=
    mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right less (stake_pos k)) pos
  refine settle pos z (fun c => (left c).eval P) (fun c => (menu c w).feature.eval P)
    ?_ ?_ ?_ (fun c => (menu c w).bounds P unit) (fun c => (menu c w).sell P unit)
    (fun c => (menu c w).buy P unit) ((menu z w).precise P unit rfl rfl)
  · exact ramp_spec p P n j (inc (by norm_num : (8 : ℚ) < 16)) (.const 0) (.const 1)
  · exact ramp_spec p P n j (inc (by norm_num : (32 : ℚ) < 64)) (.const (-lot k)) (.const 0)
  exact ramp_spec p P n j (inc (by norm_num : (16 : ℚ) < 32))
    (menu false w).feature (menu true w).feature

/-- Both digit positions can be chosen independently above a common
threshold. Only the transition width determines how fine they must be. -/
theorem choice_uniform {t : ℚ} (pos : 0 < t) :
    ∃ M : ℕ, ∀ k n j a b : ℕ, M ≤ a → M ≤ b → Nonempty (Choice n j k t a b) := by
  obtain ⟨M, works⟩ := scaled_uniform pos
  refine ⟨M, fun k n j a b ha hb => ?_⟩
  obtain ⟨c⟩ := works 1 k n j a b ha hb
  exact ⟨⟨c.left, c.right, c.rankLeft, c.rankRight, fun P unit => by
    simpa only [one_mul] using c.valid P unit⟩⟩

/-- At a fixed stake a single digit bound works for every trading date
and every choice of the other copy. -/
theorem choice (k : ℕ) {t : ℚ} (pos : 0 < t) :
    ∃ M : ℕ, ∀ n j a b : ℕ, M ≤ a → M ≤ b → Nonempty (Choice n j k t a b) := by
  obtain ⟨M, works⟩ := choice_uniform pos
  exact ⟨M, works k⟩

end Rati.LogicalInduction.Universal.Effective.Corner.Relay

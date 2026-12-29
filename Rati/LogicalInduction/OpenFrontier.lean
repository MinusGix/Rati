/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.Timely

/-!
# An open frontier rules out unrestricted trading

Suppose each day's claim could still pay zero but is eventually verified.
Sequential buyers force prices toward one. A causal seller can then risk
successively smaller amounts on ever larger short positions. Its upside
uses a different plausible world on each sale day. No single limit world
need witness that upside. The sale threshold is discontinuous.
-/

namespace Rati.LogicalInduction.OpenFrontier

variable {Φ World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Number of sales strictly before day n. Sale k (counting from one)
risks at most 2⁻ᵏ, independently of when the previous sales settle. -/
def sales (φ : ℕ → Φ) (P : Market Φ R) : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
    let k := sales φ P n
    if (k + 1 : R) * (1 - P n (φ n)) ≤ (1 / 2 : R) ^ (k + 1) then k + 1 else k

noncomputable def seller (φ : ℕ → Φ) (P : Market Φ R) : Trader Φ R :=
  fun n =>
    let k := sales φ P n
    if (k + 1 : R) * (1 - P n (φ n)) ≤ (1 / 2 : R) ^ (k + 1) then
      Finsupp.single (φ n) (-(k + 1 : R))
    else 0

omit [IsStrictOrderedRing R] in
theorem seller_causal (φ : ℕ → Φ) : IsCausal (seller (R := R) φ) := by
  intro P Q n h
  have e : sales φ P n = sales φ Q n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [sales, ih (fun i hi => h i (by omega)), h n (by omega)]
  simp only [seller, e, h n le_rfl]

variable {W : WorldStream World} {eval : World → Φ → R} {P : Market Φ R} {φ : ℕ → Φ}

/-- Every order eventually fires if prices approach one from below or exceed it. -/
theorem sale_day
    (high : ∀ ε : R, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, 1 - ε < P n (φ n))
    (k : ℕ) : ∃ n, sales φ P n = k ∧
      (k + 1 : R) * (1 - P n (φ n)) ≤ (1 / 2 : R) ^ (k + 1) := by
  suffices fire : ∀ j m, sales φ P m = j → ∃ n, sales φ P n = j ∧
      (j + 1 : R) * (1 - P n (φ n)) ≤ (1 / 2 : R) ^ (j + 1) by
    induction k with
    | zero => exact fire 0 0 rfl
    | succ k ih =>
      obtain ⟨n, hn, hp⟩ := ih
      exact fire (k + 1) (n + 1) (by simp only [sales, hn, ite_eq_left hp])
  clear k
  intro k m hm
  by_contra! never
  have frozen : ∀ n ≥ m, sales φ P n = k := by
    intro n hn
    induction hn with
    | refl => exact hm
    | @step n _ ih => simp only [sales, ih, ite_eq_right (never n ih).not_ge]
  have hk : 0 < (k + 1 : R) := by positivity
  obtain ⟨N, hN⟩ := high ((1 / 2 : R) ^ (k + 1) / (k + 1 : R)) (by positivity)
  have hp := hN (max N m) (le_max_left _ _)
  have h := never _ (frozen (max N m) (le_max_right _ _))
  rw [mul_comm, ← div_lt_iff₀ hk] at h
  linarith

/-- The unspent fraction of the unit budget after a prefix of trades. -/
theorem reserve (upper : ∀ n, ∀ w ∈ W.atDay n, eval w (φ n) ≤ 1)
    (P : Market Φ R) (N : ℕ) (w : World) (hw : ∀ n < N, w ∈ W.atDay n) :
    (1 / 2 : R) ^ sales φ P N - 1 ≤ ∑ n ∈ Finset.range N, dayProfit P eval (seller φ P) w n := by
  let r := fun n => (1 / 2 : R) ^ sales φ P n
  calc
    _ = ∑ n ∈ Finset.range N, (r (n + 1) - r n) := by
      rw [Finset.sum_range_sub]
      simp [r, sales]
    _ ≤ _ := by
      refine Finset.sum_le_sum fun n hn => ?_
      have h := upper n w (hw n (Finset.mem_range.mp hn))
      have hk : 0 < (sales φ P n + 1 : R) := by positivity
      simp only [r, sales, dayProfit, seller]
      split_ifs with hp
      · rw [portfolioProfit_single]
        rw [pow_succ] at hp ⊢
        linarith [mul_le_mul_of_nonneg_left h hk.le]
      · simp

/-- A moving witness for the upside suffices. The seller need never profit
in the limit worlds. -/
theorem seller_exploits [Archimedean R]
    (upper : ∀ n, ∀ w ∈ W.atDay n, eval w (φ n) ≤ 1)
    (openDay : ∀ n, ∃ w ∈ W.atDay n, eval w (φ n) = 0)
    (high : ∀ ε : R, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, 1 - ε < P n (φ n)) :
    ExploitsStream W eval P (seller φ P) := by
  constructor
  · refine ⟨1, fun N w hw => ?_⟩
    apply le_trans _ (reserve upper P (N + 1) w (fun n hn => W.anti (by omega) hw))
    linarith [show 0 < (1 / 2 : R) ^ sales φ P (N + 1) by positivity]
  · intro M
    obtain ⟨k, hk⟩ := exists_nat_gt M
    obtain ⟨n, hn, hp⟩ := sale_day high k
    obtain ⟨w, hw, hz⟩ := openDay n
    refine ⟨n, w, hw, ?_⟩
    have h := reserve upper P n w (fun i hi => W.anti hi.le hw)
    rw [hn] at h
    rw [worldProfit, Finset.sum_range_succ]
    conv_rhs =>
      rhs
      simp only [dayProfit, seller, hn, ite_eq_left hp, portfolioProfit_single, hz]
    rw [pow_succ] at hp
    linarith [show 0 < (1 / 2 : R) ^ k by positivity]

/-- It already suffices to admit the seller and the timely threshold buyers. -/
theorem impossible [Archimedean R] (hW : W.limit.Nonempty)
    (φ : ℕ → Φ) (reveal : ℕ → ℕ)
    (unit : ∀ n, ∀ w ∈ W.atDay n, 0 ≤ eval w (φ n) ∧ eval w (φ n) ≤ 1)
    (openDay : ∀ n, ∃ w ∈ W.atDay n, eval w (φ n) = 0)
    (proven : ∀ n, ∀ w ∈ W.atDay (reveal n), eval w (φ n) = 1)
    {𝒯 : Set (Trader Φ R)}
    (sell : seller φ P ∈ 𝒯)
    (buy : ∀ ε : R, 0 < ε → timelyBuyTrader P φ reveal (1 - ε) ∈ 𝒯) :
    ¬ IsLogicalInductorStream W eval 𝒯 P := by
  intro li
  exact li _ sell (seller_exploits (fun n w hw => (unit n w hw).2) openDay
    (fun ε hε => timely_provability_induction hW li φ reveal
      (fun n w hw => (unit n w hw).1) proven hε (buy ε hε)))

theorem no_unrestricted_market [Archimedean R] (hW : W.limit.Nonempty)
    (φ : ℕ → Φ) (reveal : ℕ → ℕ)
    (unit : ∀ n, ∀ w ∈ W.atDay n, 0 ≤ eval w (φ n) ∧ eval w (φ n) ≤ 1)
    (openDay : ∀ n, ∃ w ∈ W.atDay n, eval w (φ n) = 0)
    (proven : ∀ n, ∀ w ∈ W.atDay (reveal n), eval w (φ n) = 1)
    (P : Market Φ R) : ¬ IsLogicalInductorStream W eval Set.univ P :=
  impossible hW φ reveal unit openDay proven (Set.mem_univ _) (fun _ _ => Set.mem_univ _)

/-- On day n all earlier bits have been certified true. -/
def bits : WorldStream (ℕ → Bool) where
  atDay n := {w | ∀ i < n, w i = true}
  anti _ _ h _ hw i hi := hw i (hi.trans_le h)

def bitPayoff (w : ℕ → Bool) (n : ℕ) : ℚ := if w n then 1 else 0

/-- Even with a one-day delay and a unique surviving sequence, unrestricted
trading precludes logical induction. -/
theorem bits_impossible (P : Market ℕ ℚ) :
    ¬ IsLogicalInductorStream bits bitPayoff Set.univ P := by
  refine no_unrestricted_market ?_ id Nat.succ ?_ ?_ ?_ P
  · exact ⟨fun _ => true, Set.mem_iInter.mpr (fun _ _ _ => rfl)⟩
  · intro n w _
    unfold bitPayoff
    split <;> norm_num
  · intro n
    refine ⟨fun i => decide (i < n), fun i hi => by simp [hi], ?_⟩
    simp [bitPayoff]
  · intro n w hw
    simp [bitPayoff, hw n (Nat.lt_succ_self n)]

end Rati.LogicalInduction.OpenFrontier

/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalComparison

/-!
# A safe price path need only be approximated on executed orders

The error can have both a fixed part and a part proportional to the
range of today's order. Other portfolios need not be approximated,
even those that are exactly constant. The theorem applies to arbitrary
ordered Archimedean fields and has no boundedness assumption on claims.
-/

namespace Rati.LogicalInduction.Universal

open Finset

variable {Φ World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {W : WorldStream World} {eval : World → Φ → R} {P Q : Market Φ R}
  {K B V d : R} {L m n t : ℕ} {T : Trader Φ R}

variable {g : ℕ → R} {s : Set World} {p r : Φ → R} {q : Portfolio Φ R} {ε : R}

/-- Accept a fixed absolute tolerance even for a zero-spread order.
The condition concerns the actual quantity traded. -/
def Slippage (s : Set World) (eval : World → Φ → R) (p r : Φ → R)
    (ε : R) (q : Portfolio Φ R) :=
  ∀ d : R, 0 < d → Spread s eval q d → |value p q - value r q| ≤ ε * (d + 1)

theorem Slippage.zero (nn : 0 ≤ ε) : Slippage s eval p r ε 0 := by
  intro d pos _
  simpa using mul_nonneg nn (show 0 ≤ d + 1 by positivity)

theorem Slippage.scale (ok : Slippage s eval p r ε q)
    (nn : 0 ≤ ε) {a : R} (low : 0 ≤ a) (high : a ≤ 1) :
    Slippage s eval p r ε (a • q) := by
  rcases low.eq_or_lt with eq | pos
  · rw [← eq, zero_smul]
    exact .zero nn
  intro d dp wide
  have width : Spread s eval q (d/a) := by
    simpa only [inv_smul_smul₀ pos.ne', inv_mul_eq_div] using wide.smul a⁻¹ (by positivity)
  rw [value_smul, value_smul, ← mul_sub, abs_mul, abs_of_pos pos]
  refine (mul_le_mul_of_nonneg_left (ok _ (div_pos dp pos) width) pos.le).trans ?_
  rw [mul_left_comm, mul_add, mul_div_cancel₀ _ pos.ne', mul_one]
  exact mul_le_mul_of_nonneg_left (by gcongr) nn

namespace Slippage

variable (P Q T)

def cost (i : ℕ) := |value (P i) (T i) - value (Q i) (T i)|

def total (n : ℕ) := ∑ i ∈ range (n+1), cost P Q T i

theorem total_nn (n : ℕ) : 0 ≤ total P Q T n :=
  sum_nonneg fun _ _ => abs_nonneg _

theorem compare {i : ℕ} (le : i ≤ n) (eval : World → Φ → R) (w : World) :
    |worldProfit P eval T w i - worldProfit Q eval T w i| ≤ total P Q T n := by
  rw [worldProfit, worldProfit, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (s := range (i+1))
    (range_mono (Nat.succ_le_succ le)) (f := cost P Q T) (fun _ _ _ => abs_nonneg _))
  refine le_of_eq (sum_congr rfl fun j _ => ?_)
  rw [dayProfit, dayProfit, profit_value, profit_value, sub_sub_sub_cancel_left, abs_sub_comm]
  rfl

variable {P Q T}

/-- Revalue all trades on the reference path. Increasing the allowance
by the total price error gives a floor on every prefix, hence a ceiling. -/
theorem revalue (bound : WealthAt W eval Q m K) (late : ∀ i < m, T i = 0)
    (risk : ∀ j ≤ n, ∀ w ∈ W.atDay j, -1 ≤ worldProfit P eval T w j) :
    ∀ i ≤ n, ∀ w ∈ W.atDay i, -(1 + total P Q T n) ≤ worldProfit Q eval T w i ∧
      worldProfit Q eval T w i ≤ K * (1 + total P Q T n) := by
  let a := 1 + total P Q T n
  have pos : 0 < a := add_pos_of_pos_of_nonneg one_pos (total_nn ..)
  have low (j) (hj : j ≤ n) (w) (hw : w ∈ W.atDay j) : -a ≤ worldProfit Q eval T w j := by
    unfold a
    linarith only [risk j hj w hw, (abs_le.mp (compare P Q T hj eval w)).2]
  intro i hi w hw
  refine ⟨low i hi w hw, ?_⟩
  have cap := bound (fun j => a⁻¹ • T j) (fun j hj => by rw [late j hj, smul_zero]) i
    (fun j hj v hv => by
      rw [worldProfit_smul, inv_mul_eq_div, le_div_iff₀ pos, neg_one_mul]
      exact low j (hj.trans hi) v hv) w hw
  rwa [worldProfit_smul, inv_mul_eq_div, div_le_iff₀ pos] at cap

theorem spread {a : R} (nn : 0 ≤ a) (hk : 0 ≤ K)
    (marks : ∀ i ≤ n, ∀ w ∈ W.atDay i, -a ≤ worldProfit Q eval T w i ∧
      worldProfit Q eval T w i ≤ K * a) (i) (hi : i ≤ n) :
    Spread (W.atDay i) eval (T i) (2 * (K+1) * a) := by
  intro w hw v hv
  have u := marks i hi w hw
  have l := marks i hi v hv
  cases i with
  | zero =>
    simp only [worldProfit_zero, dayProfit, profit_value] at u l
    linarith only [u.2, l.1, mul_nonneg hk nn, nn]
  | succ i =>
    have pw := marks i (Nat.le_of_succ_le hi) w (W.anti (Nat.le_succ i) hw)
    have pv := marks i (Nat.le_of_succ_le hi) v (W.anti (Nat.le_succ i) hv)
    simp only [worldProfit_succ, dayProfit, profit_value] at u l
    linarith only [u.2, l.1, pw.1, pv.2]

end Slippage

/-- On a cheap enough tail the total absolute error of any trader
risking one is at most one. The argument pays for the error itself
inside the allowance and then absorbs half of the enlarged account. -/
theorem Slippage.budget (bound : WealthAt W eval Q m K) (hk : 0 ≤ K)
    (nn : ∀ i, 0 ≤ g i) (small : ∀ i ≥ m, ∑ j ∈ Ico m i, g j ≤ 1 / (2 * (2 * (K + 1) + 1)))
    (late : ∀ i < m, T i = 0)
    (ok : ∀ i ≥ m, Slippage (W.atDay i) eval (P i) (Q i) (g i) (T i))
    (risk : ∀ j ≤ n, ∀ w ∈ W.atDay j, -1 ≤ worldProfit P eval T w j) :
    total P Q T n ≤ 1 := by
  have idle (i) (hi : i ∈ range m) : cost P Q T i = 0 := by
    simp [cost, late i (mem_range.mp hi)]
  rcases lt_or_ge (n+1) m with early | after
  · rw [total, sum_eq_zero (fun i hi => idle i (range_mono early.le hi))]
    exact zero_le_one
  let a := 1 + total P Q T n
  have one : 1 ≤ a := le_add_of_nonneg_right (total_nn ..)
  have ap := one_pos.trans_le one
  let D := 2 * (K + 1) + 1
  have dp : 0 < D := by unfold D; positivity
  have width := spread ap.le hk (revalue bound late risk)
  have half : total P Q T n ≤ a / 2 := by
    calc
      _ = ∑ j ∈ Ico m (n+1), cost P Q T j := by
        rw [total, ← sum_range_add_sum_Ico _ after, sum_eq_zero idle, zero_add]
      _ ≤ ∑ j ∈ Ico m (n+1), g j * (D * a) := by
        refine sum_le_sum fun i hi => ?_
        obtain ⟨mi, lt⟩ := mem_Ico.mp hi
        apply (ok i mi _ (by positivity) (width i (Nat.le_of_lt_succ lt))).trans
        exact mul_le_mul_of_nonneg_left (by unfold D; linarith only [one]) (nn i)
      _ ≤ 1 / (2*D) * (D * a) := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (small _ after) (by positivity)
      _ = a / 2 := by field_simp
  unfold a at half
  linarith

/-- Only the actual orders need to track an unrestricted safe market.
We impose neither uniform depth on the new path nor any hypothesis
about its prices on untraded claims. -/
theorem Slippage.protects [Archimedean R]
    (safe : IsLogicalInductorStream W eval Set.univ Q) (budget : FiniteCost g)
    (agree : ∀ i ≥ t, Slippage (W.atDay i) eval (P i) (Q i) (g i) (T i)) :
    ¬ ExploitsStream W eval P T := by
  let A (i) := {q | t ≤ i → Slippage (W.atDay i) eval (P i) (Q i) (g i) q}
  have localCap (i) : FiniteUpside (W.atDay i) eval (A i) :=
    fun q _ => (unrestricted_iff.mp safe).1 i q trivial
  apply li_of_local_tail (fun i _ => Slippage.zero (budget.1 i))
    (fun i _ ok _ nn le late => (ok late).scale (budget.1 i) nn le) localCap _
    T (fun i => agree i)
  obtain ⟨a, K, one, cap⟩ := tail_bound (allowed := fun _ => Set.univ)
    (fun _ => trivial) (fun _ _ _ _ _ _ => trivial) (W := W) (eval := eval) (P := Q)
    (fun U _ => safe U trivial)
  have hk := zero_le_one.trans one
  obtain ⟨_, paid⟩ := budget.2
  obtain ⟨m, start, tiny⟩ := quiet_tail budget.1 paid (max a t)
    (show 0 < (1 : R) / (2 * (2 * (K + 1) + 1)) by positivity)
  have ref : WealthAt W eval Q m K :=
    fun U late => cap U (fun _ => trivial) (fun i hi =>
      late i (hi.trans_le (max_le_iff.mp start).1))
  refine ⟨m, 2*K + 1, by linarith, fun U good late n risk w hw => ?_⟩
  have error := Slippage.budget ref hk budget.1 (tiny m le_rfl) late
    (fun i hi => good i ((max_le_iff.mp start).2.trans hi)) risk
  have high := (Slippage.revalue ref late risk n le_rfl w hw).2
  have diff := (abs_le.mp (Slippage.compare P Q U (le_refl n) eval w)).2
  linarith only [error, high, diff, mul_le_mul_of_nonneg_left error hk]

end Rati.LogicalInduction.Universal

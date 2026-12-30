/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.Market

/-!
# Wealth under conditioning on a shrinking set of worlds

The capital of a trader with downside B is B plus its cumulative profit.
Pricing at the conditional mean preserves the sum of prior-weighted capital
over today's models. Removing models can only decrease that sum. This gives
a uniform wealth bound even when the claim language is infinite and the
trader need not be computable.
-/

namespace Rati.LogicalInduction.FinitePosterior

variable {Φ World : Type*} [Finite World] (W : WorldStream World)
  (eval : World → Φ → ℚ) (P : Market Φ ℚ) (μ : World → ℚ)

noncomputable def live (n : ℕ) : Finset World := (Set.toFinite (W.atDay n)).toFinset

@[simp] theorem mem_live {W : WorldStream World} {w : World} {n : ℕ} :
    w ∈ live W n ↔ w ∈ W.atDay n :=
  Set.Finite.mem_toFinset _

/-- The unnormalized equation also makes sense on an empty day. -/
def Fair : Prop := ∀ n φ, ∑ w ∈ live W n, μ w * (eval w φ - P n φ) = 0

variable {W eval P μ} (fair : Fair W eval P μ) (T : Trader Φ ℚ)

include fair

theorem zero_sum (n : ℕ) :
    ∑ w ∈ live W n, μ w * dayProfit P eval T w n = 0 := by
  unfold dayProfit portfolioProfit Finsupp.sum
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun φ _ => ?_
  simp_rw [mul_left_comm (μ _) (T n φ), ← Finset.mul_sum, fair n φ, mul_zero]

theorem capital (pos : ∀ w ∈ W.atDay 0, 0 < μ w) (B : ℚ)
    (risk : ∀ n, ∀ w ∈ W.atDay n, -B ≤ worldProfit P eval T w n) (N : ℕ) :
    ∑ w ∈ live W N, μ w * (B + worldProfit P eval T w N) ≤
      (∑ w ∈ live W 0, μ w) * B := by
  induction N with
  | zero =>
    simp_rw [worldProfit_zero, mul_add, Finset.sum_add_distrib, zero_sum fair T, add_zero,
      Finset.sum_mul]
    exact le_rfl
  | succ N ih =>
    simp_rw [worldProfit_succ, ← add_assoc, mul_add (μ _) (B + _),
      Finset.sum_add_distrib, zero_sum fair T, add_zero]
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_) ih
    · exact fun w hw => mem_live.mpr (W.anti (Nat.le_succ N) (mem_live.mp hw))
    · intro w hw _
      exact mul_nonneg (pos w (W.anti (Nat.zero_le N) (mem_live.mp hw))).le
        (by linarith [risk N w (mem_live.mp hw)])

/-- A single plausible world's capital cannot exceed the initial capital
divided by its prior probability conditional on the initial models. -/
theorem wealth (pos : ∀ w ∈ W.atDay 0, 0 < μ w) (B : ℚ)
    (risk : ∀ n, ∀ w ∈ W.atDay n, -B ≤ worldProfit P eval T w n)
    (N : ℕ) (w : World) (hw : w ∈ W.atDay N) :
    B + worldProfit P eval T w N ≤ ((∑ v ∈ live W 0, μ v) * B) / μ w := by
  rw [le_div_iff₀ (pos w (W.anti (Nat.zero_le N) hw)), mul_comm]
  refine le_trans (Finset.single_le_sum (f := fun v => μ v * (B + worldProfit P eval T v N))
    ?_ (mem_live.mpr hw)) (capital fair T pos B risk N)
  intro v hv
  exact mul_nonneg (pos v (W.anti (Nat.zero_le N) (mem_live.mp hv))).le
    (by linarith [risk N v (mem_live.mp hv)])

theorem all_traders (pos : ∀ w ∈ W.atDay 0, 0 < μ w) :
    IsLogicalInductorStream W eval Set.univ P := by
  classical
  intro U _ exploit
  obtain ⟨⟨B, risk⟩, big⟩ := exploit
  let cap (w : World) := ((∑ v ∈ live W 0, μ v) * B) / μ w
  obtain ⟨N, w, hw, gain⟩ := big ((∑ v ∈ live W 0, |cap v|) - B)
  have h : B + worldProfit P eval U w N ≤ ∑ v ∈ live W 0, |cap v| :=
    (wealth fair U pos B risk N w hw).trans ((le_abs_self _).trans
      (Finset.single_le_sum (fun v _ => abs_nonneg (cap v))
        (mem_live.mpr (W.anti (Nat.zero_le N) hw))))
  linarith

omit fair in
/-- Uniform conditioning. An empty set of models yields zero by the field's
division convention, and imposes no profit constraints. -/
noncomputable def uniform (W : WorldStream World) (eval : World → Φ → ℚ) : Market Φ ℚ :=
  fun n φ => (∑ w ∈ live W n, eval w φ) / (live W n).card

omit fair in
theorem uniform_fair (W : WorldStream World) (eval : World → Φ → ℚ) :
    Fair W eval (uniform W eval) (fun _ => 1) := by
  intro n φ
  simp only [one_mul, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, uniform]
  by_cases h : live W n = ∅
  · simp [h]
  · rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr
      (Finset.nonempty_iff_ne_empty.mpr h))), sub_self]

end Rati.LogicalInduction.FinitePosterior

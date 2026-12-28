/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.PointwiseRate

/-!
# Sharp pointwise classification on a finite alphabet

For any positive integer `m`, eventually beating `1/(m+1)` at
each parameter is equivalent to closed lists of multiplicity at
most `m`, and also to exhaustion by finite overlap models. In
that case `1/m` can be approached at any prescribed subexponential
rate. The time after which the bound holds may depend on the
parameter.
-/

noncomputable section
namespace Rati.Learning.Classification
open Function Set Filter Topology

variable {Θ E A : Type*} [Fintype E] {m : ℕ} {K : Channel Θ E ℝ} {f : Θ → A}

/-- Prescribe the exponent in the error estimate. -/
def rate (E : Type*) [Fintype E] (g : ℕ → ℝ) (N : ℕ) :=
  Fintype.card E * (2 * Real.exp (-g N))

theorem rate_tendsto (E : Type*) [Fintype E] {g : ℕ → ℝ}
    (hg : Tendsto g atTop atTop) : Tendsto (rate E g) atTop (𝓝 0) := by
  have ht := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hg)
  unfold rate
  simpa [Function.comp_def] using (ht.const_mul 2).const_mul (Fintype.card E : ℝ)

theorem Exhaustible.attains_rate (h : Exhaustible K f m) (hm : 0 < m) {g : ℕ → ℝ}
    (hg : Tendsto (fun n => g n / (n : ℝ)) atTop (𝓝 0)) :
    Attains K f m (rate E g) := by
  apply h.attains hm
  intro r hr
  have hp := hr.1
  have hi : 0 < r^2 / 4 := by positivity
  filter_upwards [hg.eventually (Iio_mem_nhds hi),eventually_gt_atTop 0] with n hn hn'
  have hle := (div_lt_iff₀ (Nat.cast_pos.mpr hn')).mp hn
  unfold errorBound rate
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact Real.exp_le_exp.mpr (by linarith only [hle])

theorem sqrt_sublinear :
    Tendsto (fun n : ℕ => Real.sqrt n / (n : ℝ)) atTop (𝓝 0) := by
  have ht := tendsto_inv_atTop_zero.comp
    (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  change (Real.sqrt n)⁻¹ = _
  have hp : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hs := Real.sqrt_pos.mpr hp
  rw [inv_eq_one_div,div_eq_div_iff hs.ne' hp.ne',one_mul,Real.mul_self_sqrt hp.le]

theorem Exhaustible.beats (h : Exhaustible K f m) (hm : 0 < m) :
    Beats K f m :=
  (h.attains_rate hm sqrt_sublinear).beats hm
    (rate_tendsto E (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))

/-- The criterion only constrains overlaps at actual laws. -/
theorem pointwise_iff (K : Channel Θ E ℝ) (f : Θ → A) (hm : 0 < m) :
    Beats K f m ↔ ClosedLists K f m :=
  ⟨Beats.closedLists,fun h => h.exhaustible.beats hm⟩

/-- Pointwise learning is precisely uniform learning on a growing
cover, at the same list size. -/
theorem pointwise_iff_exhaustible (K : Channel Θ E ℝ) (f : Θ → A) (hm : 0 < m) :
    Beats K f m ↔ Exhaustible K f m :=
  ⟨fun h => h.closedLists.exhaustible,fun h => h.beats hm⟩

theorem pointwise_iff_rate (K : Channel Θ E ℝ) (f : Θ → A) (hm : 0 < m)
    {g : ℕ → ℝ} (hinf : Tendsto g atTop atTop)
    (hsub : Tendsto (fun n => g n / (n : ℝ)) atTop (𝓝 0)) :
    Beats K f m ↔ Attains K f m (rate E g) :=
  ⟨fun h => h.closedLists.exhaustible.attains_rate hm hsub,
    fun h => h.beats hm (rate_tendsto E hinf)⟩

end Rati.Learning.Classification

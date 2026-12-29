/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.MeasureTheory.Function.Egorov
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# A common deterministic tolerance for finitely many almost sure limits
-/

public section
namespace Rati.Math

open Filter MeasureTheory
open scoped ENNReal Topology

/-- There is a single nonrandom tolerance tending to zero that eventually
dominates each error almost surely. Neither a rate nor a stopping rule
is required as input. The exceptional sets can differ between the laws. -/
theorem ae_eventual_tolerance {ι Ω E : Type*} [Finite ι] [MeasurableSpace Ω]
    [PseudoMetricSpace E] {μ : ι → Measure Ω} [∀ i, IsFiniteMeasure (μ i)]
    {f : ι → ℕ → Ω → E} {g : ι → Ω → E}
    (m : ∀ i n, AEStronglyMeasurable (f i n) (μ i))
    (a : ∀ i, ∀ᵐ s ∂μ i, Tendsto (fun n => f i n s) atTop (𝓝 (g i s))) :
    ∃ t : ℕ → ℝ, (∀ n, 0 < t n) ∧ Tendsto t atTop (𝓝 0) ∧
      ∀ i, ∀ᵐ s ∂μ i, ∀ᶠ n in atTop, dist (g i s) (f i n s) < t n := by
  classical
  let r (k : ℕ) := 1 / ((k : ℝ) + 1)
  have rp (k) : 0 < r k := by unfold r; positivity
  have h (i : ι) (k : ℕ) := tendstoUniformlyOn_of_ae_tendsto' (m i) (a i)
    (show (0 : ℝ≥0∞) < (2⁻¹) ^ k from pos_iff_ne_zero.mpr (pow_ne_zero k (by norm_num)))
  choose T _ b u using h
  have l (k : ℕ) : ∀ᶠ n in atTop, ∀ i, ∀ s ∈ (T i k)ᶜ, dist (g i s) (f i n s) < r k :=
    eventually_all.mpr fun i => (Metric.tendstoUniformlyOn_iff.mp (u i k)) _ (rp k)
  choose N v using fun k => eventually_atTop.1 (l k)
  let j (n) := Nat.findGreatest (fun k => N k ≤ n) n
  have t : Tendsto j atTop atTop := by
    apply tendsto_atTop.2
    intro k
    filter_upwards [eventually_ge_atTop k, eventually_ge_atTop (N k)] with n h₁ h₂
    exact Nat.le_findGreatest h₁ h₂
  refine ⟨fun n => r (j n), fun n => rp _, tendsto_one_div_add_atTop_nhds_zero_nat.comp t,
    fun i => ?_⟩
  have h' : ∑' k, μ i (T i k) ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [ENNReal.tsum_geometric_two]; norm_num)
      (tsum_le_tsum (g := fun k : ℕ => (2⁻¹ : ℝ≥0∞) ^ k) (b i))
  filter_upwards [ae_eventually_notMem h'] with s hs
  filter_upwards [t.eventually hs, eventually_ge_atTop (N 0)] with n hn p
  exact v (j n) n (Nat.findGreatest_spec (P := fun k => N k ≤ n) (Nat.zero_le n) p) i s hn

end Rati.Math

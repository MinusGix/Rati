/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.BandSigns

/-! # Prescribed posterior behavior over long windows

The clock thresholds and the prior are independent of the path.
Every growing path with the usual score bound visits the windows
in order and spends the entirety of each late window close to the
prescribed mixture of the two largest feasible rewards.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open MeasureTheory Filter Set ProductModel ProductModel.Edge ScaleIdentity SignRule
open scoped ENNReal Topology

variable {μ : Measure ℝ} {u r a b c ε : ℝ} {g : ℝ → ℝ}
  {Ω : Type*} {H : ProbePlan} {X : ℕ → Ω → Bool} {ω : Ω} {W : ℕ → ℝ → ℝ}
  {B : ConcentrationBands μ W} {p : ℕ → ℝ} {P : SignRule}

namespace SignalPath
variable (h : H.SignalPath u X ω)
include h

theorem controlled (hu : |u| ≤ 1) (hr : r ≤ |u|) :
    ∀ᶠ n in atTop, ∃ z : ControlledRecord r, z.clock = H.timePath X n ω ∧
      z.density = slice (H.signalLikelihood X n ω) := by
  have hs := (tendsto_zero_iff_abs_tendsto_zero _).mp h.score_strength
  filter_upwards [hs.eventually (gt_mem_nhds zero_lt_one),
    h.strength_top.eventually (eventually_gt_atTop 0), h.upper 3 (by norm_num)]
    with n hn hd hl
  rw [Function.comp_apply, abs_div, abs_of_pos hd, div_lt_one hd] at hn
  exact ⟨⟨n, H.designs X ω n, records X ω n, u, h.bounded.probes_le _,
    hu, hr, hn.le, hl⟩, rfl, rfl⟩

omit h in
theorem transfer_window (B : ConcentrationBands μ W) {V : ℕ → Prop}
    (hv : ∀ᶠ n in atTop, V n) :
    ∀ᶠ j in atTop, ∀ n, H.timePath X n ω ∈ B.window j → V n := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hv
  filter_upwards [B.start_top.eventually (eventually_gt_atTop (H.timePath X N ω))]
    with j hj n hn
  exact hN n (le_of_not_gt fun he => hj.not_ge (hn.1.trans (H.time_mono X ω he.le)))

theorem visits (B : ConcentrationBands μ W) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ j, H.timePath X (φ j) ω ∈ B.window j := by
  choose φ hφ using fun j => exists_hit h.grow (B.start j)
  have he (j : ℕ) : H.timePath X (φ j) ω ∈ B.window j :=
    ⟨(hφ j).1, (h.bounded.overshoot (le_trans (le_add_of_nonneg_left
      (Nat.cast_nonneg _)) (B.late j)) (hφ j)).trans (le_max_left _ _)⟩
  refine ⟨φ, strictMono_nat_of_lt_succ fun j => ?_, he⟩
  exact ((hφ (j + 1)).before (H.time_mono X ω) _).mp ((he j).2.trans_lt (B.separate j))

variable [IsFiniteMeasure μ] (hu : |u| ≤ 1) (hr : priorRadius μ ≤ |u|)
  (hμ : μ ProductModel.unitInterval ≠ 0) (hp : ∀ j, p j ∈ Icc (0 : ℝ) 1) (hf : B.assigns P p)
include hu hr hμ hp hf

theorem window_chance : ∀ᶠ j in atTop, ∀ n, H.timePath X n ω ∈ B.window j →
    |H.latentReport X ω μ P.chance n - p j| < bandError j := by
  filter_upwards [transfer_window (H := H) (X := X) (ω := ω) B (h.controlled hu hr)]
    with j hj n hn
  obtain ⟨z, h₁, h₂⟩ := hj n hn
  rw [latentReport, ← h₂]
  exact ConcentrationBands.window_error hμ hp hf (z := z) (h₁ ▸ hn)

theorem window_report (hg : Continuous g) (he : 0 < ε) :
    ∀ᶠ j in atTop, ∀ n, H.timePath X n ω ∈ B.window j →
      |H.latentReport X ω (P.prior μ) g n -
        mix (p j) (g (priorRadius μ)) (g (-priorRadius μ))| < ε := by
  let a := g (priorRadius μ)
  let b := g (-priorRadius μ)
  have ht := P.mixture (h.radial hu) hμ hr hg
  have hs := (tendsto_zero_iff_abs_tendsto_zero _).mp ht
  have hd := bandError_zero.mul_const |a - b|
  rw [zero_mul] at hd
  filter_upwards [transfer_window (H := H) (X := X) (ω := ω) B
      (hs.eventually (gt_mem_nhds (half_pos he))),
    h.window_chance hu hr hμ hp hf, hd.eventually (gt_mem_nhds (half_pos he))]
    with j hj hk hl n hn
  let q := H.latentReport X ω μ P.chance n
  have hh : |mix q a b - mix (p j) a b| < ε / 2 := by
    rw [show mix q a b - mix (p j) a b = (q - p j) * (a - b) by unfold mix; ring, abs_mul]
    exact (mul_le_mul_of_nonneg_right (hk n hn).le (abs_nonneg _)).trans_lt hl
  exact (abs_sub_le _ (mix q a b) _).trans_lt
    ((add_lt_add (hj n hn) hh).trans_eq (add_halves ε))

end SignalPath
end Rati.SLT.DiscountProbe.ProbePlan

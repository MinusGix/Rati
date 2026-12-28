/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.UniformReversal
import Rati.Learning.CalibrationCurve

/-! # Recovering model odds from optimal disagreement -/

noncomputable section
namespace Rati.SLT.DiscountProbe.Local
open Rati.Learning MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

variable {D : Design} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {Y : (n : ℕ) → Fin n → Ω → Bool}
variable {r k s x y b : ℝ} {p : ℝ → ℝ}

/-- Largest reversal probability at a deterministic price, as a function
of the normalized odds q = tρ. -/
def optimum (P : Measure Ω) (D : Design) (Y : (n : ℕ) → Fin n → Ω → Bool)
    (r : ℝ) (n : ℕ) (q : ℝ) :=
  ⨆ s, chance P D Y r (fun j => q / time (D j)) n s

def peak (r k : ℝ) := reversal r k (critical r k 0)

theorem peak_zero (r : ℝ) : peak r 0 = 0 := by
  have he : {z | critical r 0 z < critical r 0 0 ∧ critical r 0 0 < critical r 0 z} = ∅ :=
    eq_empty_of_forall_notMem fun _ hz => hz.1.not_ge hz.2.le
  rw [peak, reversal, he, measureReal_empty]

theorem peak_strict (hr : 0 < r) : StrictMonoOn (peak r) (Ici 0) := by
  intro x hx y _ hxy
  rcases (show 0 ≤ x from hx).eq_or_lt with h | h
  · subst x
    rw [peak_zero]
    exact (best_mem hr hxy).1
  obtain ⟨a, ha, he⟩ := critical_root hr le_rfl (critical_gap hr h 0)
  obtain ⟨b, hb, hf⟩ := critical_root hr le_rfl (critical_gap hr (h.trans hxy) 0)
  have hl := (critical_lt_iff hr le_rfl).mp ((he.trans_lt (critical_gap hr hxy 0)).trans_eq hf.symm)
  rw [abs_of_pos ha, abs_of_pos hb] at hl
  rw [peak, peak, best_value hr h.le ha.le he, best_value hr (h.trans hxy).le hb.le hf]
  exact NormalBand.strict ha.le hl

/-- At a given price, the comparison with the full posterior
reduces to a linear inequality in the latent odds. -/
private theorem price_test {F : ℝ → ℝ} (hc : Continuous F) (hp : ∀ x, 0 < F x)
    (hr : 0 ≤ r) (hx : 0 ≤ x) (p : ℝ) :
    p < ProductModel.withNull r x F ↔
      p - ProductModel.withNull r 0 F <
        x * ((ProductModel.slab r F - ProductModel.withNull r 0 F) / 2 -
          p * (ProductModel.slab r F * ProductModel.factor F)) := by
  have := (ProductModel.slab_mem hc hp hr).1
  have := ProductModel.factor_pos hc hp
  have hq : 0 < 1 + x * (ProductModel.slab r F * ProductModel.factor F) := by positivity
  rw [← mul_lt_mul_iff_right₀ hq, ProductModel.dilution hc hp hr x hx]
  constructor <;> intro h <;> linarith only [h]

theorem reversed_mono {ι : Type*} [Fintype ι] {d : ι → ℝ} {a : ι → Bool}
    (hr : 0 ≤ r) (hx : 0 ≤ x) (hy : x ≤ y) (h : reversed d a r x s) :
    reversed d a r y s := by
  have ht {q : ℝ} (hq : 0 ≤ q) :=
    price_test (continuous_likelihood d a) (likelihood_pos d a) hr hq
  have hl := (ht hx _).mp h.2
  have hp := pos_of_mul_pos_right ((sub_pos.mpr h.1).trans hl) hx
  exact ⟨h.1, (ht (hx.trans hy) _).mpr (hl.trans_le (mul_le_mul_of_nonneg_right hy hp.le))⟩

theorem optimum_mono (P : Measure Ω) [IsProbabilityMeasure P] (D : Design)
    (Y : (n : ℕ) → Fin n → Ω → Bool) (hr : 0 ≤ r) (n : ℕ) :
    MonotoneOn (optimum P D Y r n) (Ici 0) := by
  intro x hx y _ hxy
  refine ciSup_le fun s => le_trans ?_ (le_ciSup ?_ s)
  · exact measureReal_mono fun _ h => reversed_mono hr (div_nonneg hx (time_pos _).le)
      (div_le_div_of_nonneg_right hxy (time_pos _).le) h
  exact ⟨1, forall_mem_range.mpr fun _ => measureReal_le_one⟩

theorem optimum_eq (P : Measure Ω) (D : Design) (Y : (n : ℕ) → Fin n → Ω → Bool)
    (r : ℝ) (S : ℕ → ℝ) (n : ℕ) :
    optimum P D Y r n (time (D n) * S n) = ⨆ s, chance P D Y r S n s := by
  simp only [optimum, chance, mul_div_cancel_left₀ _ (time_pos _).ne']

/-- The endpoint tests and the full inverse curve hold for
arbitrary sequences of deterministic prior weights. -/
theorem calibration_curve (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop) (hr : 0 < r) :
    CalibrationCurve atTop (optimum P D Y r) (peak r) := by
  refine ⟨optimum_mono P D Y hr.le, ?_, ?_, peak_strict hr, ?_, ?_⟩
  · intro n x _
    change 0 ≤ (⨆ s, chance P D Y r (fun j => x / time (D j)) n s) ∧ _
    refine ⟨le_trans ?_ (le_ciSup (f := chance P D Y r (fun j => x / time (D j)) n) ?_ 0),
      ciSup_le fun s => measureReal_le_one⟩
    · exact measureReal_nonneg
    exact ⟨1, forall_mem_range.mpr fun _ => measureReal_le_one⟩
  · intro x hu
    exact best_limit hx hd ht hr hu
      (Eventually.of_forall fun _ => div_nonneg hu (time_pos _).le)
      (tendsto_const_nhds.congr fun _ => (mul_div_cancel₀ _ (time_pos _).ne').symm)
  · intro x hx
    rcases (show 0 ≤ x from hx).eq_or_lt with he | he
    · rw [← he, peak_zero]
      exact ⟨le_rfl, zero_lt_one⟩
    exact ⟨(best_mem hr he).1.le, (best_mem hr he).2⟩
  intro y hy
  obtain ⟨x, hx, he⟩ := calibrate_target hr hy
  exact ⟨x, hx.le, he⟩

theorem optimal_calibration (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    {S : ℕ → ℝ} (hr : 0 < r) (hs : ∀ᶠ n in atTop, 0 ≤ S n) :
    let V := fun n => ⨆ s, chance P D Y r S n s
    let q := fun n => time (D n) * S n
    (∀ k ≥ 0, Tendsto V atTop (𝓝 (peak r k)) ↔ Tendsto q atTop (𝓝 k)) ∧
      (Tendsto V atTop (𝓝 1) ↔ Tendsto q atTop atTop) := by
  intro V q
  have h := calibration_curve hx hd ht hr
  have hp : ∀ᶠ n in atTop, 0 ≤ q n := hs.mono fun i hi => mul_nonneg (time_pos _).le hi
  have he : V = fun n => optimum P D Y r n (q n) := funext fun n => (optimum_eq _ _ _ _ _ n).symm
  rw [he]
  exact ⟨fun _ hk => h.finite_iff hp hk, h.one_iff hp⟩

end Rati.SLT.DiscountProbe.Local

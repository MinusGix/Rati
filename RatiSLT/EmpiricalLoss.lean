/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.EmpiricalBounds
import RatiSLT.MomentEnvelope
import RatiSLT.LossWeight

/-! # Posterior losses averaged over random datasets

A small positive exponential moment of the fluctuation suffices at
*every* fixed inverse temperature. The tilt can also absorb arbitrarily
large powers taken outside the posterior expectation.
-/

noncomputable section
namespace Rati.SLT
open SingularLearningTheory MeasureTheory Filter Asymptotics
open scoped ENNReal

variable {Ω W : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
  {P : Measure Ω} {S : Set W} {μ : Measure W} {K g : W → ℝ}
  {L : ℕ → Ω → W → ℝ} {l m β p s r : ℝ}

theorem measurable_gibbsCost (hμ : μ S ≠ ⊤) (hg : Measurable g)
    {L : Ω → W → ℝ} (hL : Measurable (Function.uncurry L)) (t : ℝ) :
    Measurable (fun ω => gibbsCost μ S g (L ω) t) :=
  measurable_posteriorMean (F := fun ω w => Real.exp (-(t * L ω w))) hμ hg
    (Real.measurable_exp.comp (measurable_const.mul hL).neg)

omit [MeasurableSpace W] in
private theorem likelihood_half {D : ℝ} {n : ℕ} {L : W → ℝ}
    (h₀ : ∀ w ∈ S, 0 ≤ K w) (hβ : 0 < β) (hD : 0 ≤ D)
    (hd : ∀ w ∈ S, (n * L w - n * K w) ^ 2 ≤ D * (n * K w)) :
    LikelihoodBounds S K (fun w => Real.exp (-(β * n * L w)))
      (β / 2) (3 * β / 2) (β / 2 * D) n := by
  intro w hw
  have hr := relative_likelihood (hd w hw) hD
    (mul_nonneg (Nat.cast_nonneg _) (h₀ w hw)) hβ
    (a := 1 / 2) (by norm_num) (b := 1 / 2) (by norm_num)
  rwa [show β * (1 + 1 / (4 * (1 / 2))) = 3 * β / 2 by ring,
    show β * (1 - 1 / (4 * (1 / 2))) = β / 2 by ring,
    show β * (1 / 2) = β / 2 by ring] at hr

/-- A uniform envelope including sample-size dependent costs. The
moment s is taken *after* averaging under the empirical posterior. -/
theorem HasExpFluctuations.envelope (hf : HasExpFluctuations P S K L p)
    (h : HasLLCExponentsOn μ S K l m) (hS : MeasurableSet S) (hμ : μ S ≠ ⊤)
    (hK : Measurable K) (h₀ : ∀ w ∈ S, 0 ≤ K w)
    (hL : ∀ n, Measurable (Function.uncurry (L n))) (hβ : 0 < β) (hs : 0 < s) :
    ∃ c > (0 : ℝ), ∃ A > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ g : W → ℝ, Measurable g →
      (∀ w ∈ S, 0 ≤ g w ∧ g w ≤ Real.exp (c * (n * K w))) →
      Integrable (fun ω => gibbsCost μ S g (L n ω) (β * n) ^ s) P ∧
      (∫ ω, gibbsCost μ S g (L n ω) (β * n) ^ s ∂P) ≤ A := by
  obtain ⟨D, hd, he⟩ := hf
  have hp := hd.pos
  obtain ⟨M, hM, ht⟩ := hd.bound
  let γ := min 1 (p / (s * β))
  have hγ : 0 < γ := by unfold γ; positivity
  have hγ' : γ * (s * β) ≤ p := (le_div_iff₀ (by positivity : 0 < s * β)).mp (min_le_right _ _)
  obtain ⟨A, hA, hu⟩ := uniform_fractional_envelope h hS hμ hK h₀
    (half_pos hβ) (by positivity : 0 < 3 * β / 2)
  refine ⟨γ * (β / 2 / 2), by positivity, A ^ s * M, by positivity, ?_⟩
  filter_upwards [he, ht, eventually_ge_atTop (2 : ℕ)] with n hn htn hn'
  intro g hg hcost
  have hg₀ := fun ω => gibbsCost_nonneg (μ := μ) (L := L n ω) hS
    (fun w hw => (hcost w hw).1) (β * n)
  have hu' : ∀ᵐ ω ∂P, gibbsCost μ S g (L n ω) (β * n) ^ s ≤ A ^ s * Real.exp (p * D n ω) := by
    filter_upwards [hn] with ω hω
    have hF := measurable_section (hL n) ω
    have hb := hu n (by exact_mod_cast hn') (β / 2 * D n ω) γ
      ⟨hγ.le, min_le_left _ _⟩ (fun w => Real.exp (-(β * n * L n ω w))) g
      (by fun_prop) hg (likelihood_half h₀ hβ hω.1 hω.2) hcost
    refine (Real.rpow_le_rpow (hg₀ ω) hb hs.le).trans ?_
    rw [Real.mul_rpow hA.le (Real.exp_pos _).le, ← Real.exp_mul]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    linarith only [mul_le_mul_of_nonneg_right hγ' hω.1]
  have hi := htn.1.const_mul (A ^ s)
  have hj : Integrable (fun ω => gibbsCost μ S g (L n ω) (β * n) ^ s) P := by
    refine hi.mono' ((measurable_gibbsCost hμ hg (hL n) _).pow_const s).aestronglyMeasurable ?_
    filter_upwards [hu'] with ω hω
    rwa [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hg₀ ω) _)]
  refine ⟨hj, (integral_mono_ae hj hi hu').trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left htn.2 (by positivity)

/-- Allow an arbitrary positive scale R in the exponential envelope. -/
theorem HasExpFluctuations.dominated (hf : HasExpFluctuations P S K L p)
    (h : HasLLCExponentsOn μ S K l m) (hS : MeasurableSet S) (hμ : μ S ≠ ⊤)
    (hK : Measurable K) (h₀ : ∀ w ∈ S, 0 ≤ K w)
    (hL : ∀ n, Measurable (Function.uncurry (L n))) (hβ : 0 < β) (hs : 0 < s) :
    ∃ c > (0 : ℝ), ∃ A > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ R > (0 : ℝ),
      ∀ g : W → ℝ, Measurable g →
      (∀ w ∈ S, 0 ≤ g w ∧ g w ≤ R * Real.exp (c * (n * K w))) →
      Integrable (fun ω => gibbsCost μ S g (L n ω) (β * n) ^ s) P ∧
      (∫ ω, gibbsCost μ S g (L n ω) (β * n) ^ s ∂P) ≤ A * R ^ s := by
  obtain ⟨c, hc, A, hA, he⟩ := hf.envelope h hS hμ hK h₀ hL hβ hs
  refine ⟨c, hc, A, hA, ?_⟩
  filter_upwards [he] with n hn
  intro R hR g hg hb
  let G := fun w => R⁻¹ * g w
  obtain ⟨hi, hu⟩ := hn G (measurable_const.mul hg) (fun w hw =>
    ⟨mul_nonneg (by positivity) (hb w hw).1, (inv_mul_le_iff₀ hR).mpr (hb w hw).2⟩)
  have hG (w : W) (hw : w ∈ S) : 0 ≤ G w := mul_nonneg (by positivity) (hb w hw).1
  have heq (ω : Ω) : gibbsCost μ S g (L n ω) (β * n) ^ s =
      gibbsCost μ S G (L n ω) (β * n) ^ s * R ^ s := by
    rw [← Real.mul_rpow (gibbsCost_nonneg hS hG _) hR.le]
    congr 1
    change posteriorMean μ S g _ = posteriorMean μ S (fun w => R⁻¹ * g w) _ * R
    rw [posteriorMean_const_mul, mul_comm _ R, mul_inv_cancel_left₀ hR.ne']
  simp_rw [heq]
  refine ⟨hi.mul_const _, ?_⟩
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right hu (by positivity)

/-- An exponential tail for nK under the joint law of the sample and
a draw from its posterior. The constants are uniform over all thresholds. -/
theorem HasExpFluctuations.loss_tail (hf : HasExpFluctuations P S K L p)
    (h : HasLLCExponentsOn μ S K l m) (hS : MeasurableSet S) (hμ : μ S ≠ ⊤)
    (hK : Measurable K) (h₀ : ∀ w ∈ S, 0 ≤ K w)
    (hL : ∀ n, Measurable (Function.uncurry (L n))) (hβ : 0 < β) :
    ∃ c > (0 : ℝ), ∃ A > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ z : ℝ,
      (∫ ω, gibbsCost μ S ({w | z ≤ n * K w}.indicator (fun _ => 1)) (L n ω) (β * n) ∂P) ≤
        A * Real.exp (-(c * z)) := by
  obtain ⟨c, hc, A, hA, he⟩ := hf.dominated h hS hμ hK h₀ hL hβ zero_lt_one
  refine ⟨c, hc, A, hA, ?_⟩
  filter_upwards [he] with n hn
  intro z
  let E := {w | z ≤ n * K w}
  have hm : MeasurableSet E := measurableSet_le measurable_const (measurable_const.mul hK)
  have hu := hn _ (Real.exp_pos (-(c * z))) (E.indicator (fun _ => 1))
    (measurable_const.indicator hm) (fun w _ => by
      by_cases hw : w ∈ E
      · rw [Set.indicator_of_mem hw, ← Real.exp_add]
        refine ⟨zero_le_one, Real.one_le_exp_iff.mpr ?_⟩
        rw [add_comm, ← sub_eq_add_neg, sub_nonneg]
        exact mul_le_mul_of_nonneg_left hw hc.le
      · rw [Set.indicator_of_notMem hw]
        exact ⟨le_rfl, by positivity⟩)
  simpa only [Real.rpow_one, E] using hu.2

/-- A power envelope on g gives an arithmetic upper bound without
requiring a second volume law. -/
theorem HasExpFluctuations.power_upper (hf : HasExpFluctuations P S K L p)
    (h : HasLLCExponentsOn μ S K l m) (hS : MeasurableSet S) (hμ : μ S ≠ ⊤)
    (hK : Measurable K) (h₀ : ∀ w ∈ S, 0 ≤ K w)
    (hL : ∀ n, Measurable (Function.uncurry (L n))) (hβ : 0 < β) (hs : 0 < s)
    (hr : 0 ≤ r) (hg : Measurable g) {H : ℝ} (hH : 0 < H)
    (hb : ∀ w ∈ S, 0 ≤ g w ∧ g w ≤ H * K w ^ r) :
    ∃ A > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      Integrable (fun ω => gibbsCost μ S g (L n ω) (β * n) ^ s) P ∧
      (∫ ω, gibbsCost μ S g (L n ω) (β * n) ^ s ∂P) ≤ A * ((n : ℝ) ^ (-r)) ^ s := by
  obtain ⟨c, hc, A, hA, he⟩ := hf.dominated h hS hμ hK h₀ hL hβ hs
  obtain ⟨B, hB, hpow⟩ := rpow_bound_exp hr hc
  refine ⟨A * (H * B) ^ s, by positivity, ?_⟩
  filter_upwards [he, eventually_gt_atTop (0 : ℕ)] with n hn hn'
  have hn₀ : 0 < (n : ℝ) := by positivity
  have hcost (w : W) (hw : w ∈ S) :
      0 ≤ g w ∧ g w ≤ H * B * (n : ℝ) ^ (-r) * Real.exp (c * (n * K w)) := by
    have hu := hpow ((n : ℝ) * K w) (mul_nonneg hn₀.le (h₀ w hw))
    rw [Real.mul_rpow hn₀.le (h₀ w hw)] at hu
    refine ⟨(hb w hw).1, (hb w hw).2.trans ?_⟩
    rw [Real.rpow_neg hn₀.le, mul_assoc, mul_assoc H]
    refine mul_le_mul_of_nonneg_left ?_ hH.le
    rw [mul_left_comm, le_inv_mul_iff₀ (Real.rpow_pos_of_pos hn₀ _)]
    exact hu
  obtain ⟨hi, hu⟩ := hn _ (by positivity) g hg hcost
  rw [Real.mul_rpow (by positivity) (by positivity), ← mul_assoc] at hu
  exact ⟨hi, hu⟩

variable [IsProbabilityMeasure P]

/-- The pointwise upper bound on g need only have the right *power*.
The prior may make g very small on entire regions of good fits, provided
the weighted volume still has exponents (l+r,m). -/
theorem HasExpFluctuations.decision_moments (hf : HasExpFluctuations P S K L p)
    (h : HasLLCExponentsOn μ S K l m)
    (h' : HasLLCExponentsOn (weightedPrior μ g) S K (l + r) m)
    (hS : MeasurableSet S) (hμ : μ S ≠ ⊤) (hμ' : weightedPrior μ g S ≠ ⊤)
    (hK : Measurable K) (h₀ : ∀ w ∈ S, 0 ≤ K w)
    (hL : ∀ n, Measurable (Function.uncurry (L n))) (hβ : 0 < β) (hs : 0 < s)
    (hr : 0 ≤ r) (hg : Measurable g) {H : ℝ} (hH : 0 < H)
    (hb : ∀ w ∈ S, 0 ≤ g w ∧ g w ≤ H * K w ^ r) :
    (fun n => ∫ ω, gibbsCost μ S g (L n ω) (β * n) ^ s ∂P) =Θ[atTop]
      (fun n => (n : ℝ) ^ (-(r * s))) := by
  have hp : 0 < p := by obtain ⟨_, hd, _⟩ := hf; exact hd.pos
  have ht := hf.cost h h' hS hg (fun w hw => (hb w hw).1) hK h₀ hμ hμ' hL hβ
    (q := p / β) (by positivity) (by rw [div_mul_cancel₀ _ hβ.ne']; linarith)
  simp only [show l - (l + r) = -r by ring, sub_self, Real.rpow_zero, mul_one] at ht
  obtain ⟨A, _, hu⟩ := hf.power_upper h hS hμ hK h₀ hL hβ hs hr hg hH hb
  refine (ht.rpow_order_of_le (hu.mono fun _ hn => hn.1)
    (hu.mono fun _ hn => hn.2)).trans_eventuallyEq ?_
  filter_upwards with n
  rw [← Real.rpow_mul (Nat.cast_nonneg _), neg_mul]

/-- Sharp rates for any nonnegative power of the loss of a posterior
draw, and every positive moment of the resulting conditional expectation.
Positive l ensures the matching lower bound on the weighted volume. -/
theorem HasExpFluctuations.loss_moments (hf : HasExpFluctuations P S K L p)
    (h : HasLLCExponentsOn μ S K l m) (hl : 0 < l)
    (hS : MeasurableSet S) (hμ : μ S ≠ ⊤) (hK : Measurable K)
    {B : ℝ} (hb : ∀ w ∈ S, 0 ≤ K w ∧ K w ≤ B)
    (hL : ∀ n, Measurable (Function.uncurry (L n))) (hβ : 0 < β)
    (hr : 0 ≤ r) (hs : 0 < s) :
    (fun n => ∫ ω, gibbsCost μ S (fun w => K w ^ r) (L n ω) (β * n) ^ s ∂P) =Θ[atTop]
      (fun n => (n : ℝ) ^ (-(r * s))) := by
  have h₀ := fun w hw => (hb w hw).1
  refine hf.decision_moments h (weightedPrior_loss_power h hl hS hμ hK h₀ hr)
    hS hμ (weightedPrior_finite (c := B ^ r) hS hμ ?_) hK h₀ hL hβ hs hr (hK.pow_const _)
    zero_lt_one (fun w hw => ⟨Real.rpow_nonneg (h₀ w hw) _, by rw [one_mul]⟩)
  exact fun w hw => Real.rpow_le_rpow (h₀ w hw) (hb w hw).2 hr

end Rati.SLT

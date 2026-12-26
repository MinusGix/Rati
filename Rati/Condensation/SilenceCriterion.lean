/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.SilentRow
import Rati.Condensation.BlockPinning

/-!
# When silence is the unique optimal shared record
-/

noncomputable section
namespace Rati.Condensation.TwoReader
open Real Set Rati.Learning Law

variable {E X S : Type} [Fintype E] {μ : Law E} {x : Bool → E → X}
  {s : E → S} {m K : ℝ}

private theorem modal_label (μ : Law E) (s : E → S) : ∃ e, 1 - μ.mass s (s e) ≤ μ.H s := by
  have ne : Nonempty E := by by_contra! empty; simpa using μ.p.sum_eq_one
  obtain ⟨e,_,h⟩ := Finset.univ.exists_min_image (fun w => -log (μ.mass s (s w)))
    Finset.univ_nonempty
  refine ⟨e,?_⟩
  have b : μ.p.expect (fun _ => -log (μ.mass s (s e))) ≤ μ.H s :=
    μ.p.expect_mono (g := fun w => -log (μ.mass s (s w))) (fun w => h w (Finset.mem_univ _))
  rw [ProbDist.expect_const] at b
  linarith only [b,log_le_sub_one_of_pos (μ.mass_pos s e)]

/-- Even an encoder with a hidden random seed has to pay for any
nonconstant message. Here m bounds both marginal masses from below
and K bounds the ratio of joint mass to product mass from above. -/
theorem announcement_bound (h : μ.DensityBound (x false) (x true) K) (hk : 1 ≤ K)
    (hm : m ∈ Ioo (0 : ℝ) 1) (low : ∀ i e, m ≤ μ.mass (x i) (x i e))
    (cheap : objective μ x s ≤ info μ x) (vary : ¬ ∃ z, ∀ w, s w = z) :
    binEntropy m * (1 - √(K - 1)) ≤ K * (1 + 3 * binEntropy m) * info μ x := by
  rw [objective,max_le_iff,max_le_iff] at cheap
  obtain ⟨e,hz⟩ := modal_label μ s
  have total := add_nonneg (residual_nonneg μ x s) (hiddenEntropy_nonneg μ x s)
  rw [← joint_gap] at total
  have d : 1-μ.mass s (s e) ≤ 3 * info μ x := by
    linarith only [hz,total,cheap.1.1,cheap.1.2]
  have a : μ.given s (x false) + μ.given s (x true) ≤ μ.H s := by
    linarith only [cheap.2]
  have ne : ∃ w, s w ≠ s e := by by_contra! v; exact vary ⟨_,v⟩
  obtain ⟨w,_,p⟩ := h.small_product s a e ne
  have b : ∃ i, μ.posterior s (x i) (x i w) (s e) ≤ √(K-1) := by
    by_contra! t
    have g := mul_lt_mul_of_pos_left (t true)
      ((sqrt_nonneg _).trans_lt (t false))
    have f := mul_le_mul_of_nonneg_right (t false).le (sqrt_nonneg (K-1))
    linarith only [p,g,f,sq_sqrt (sub_nonneg.mpr hk)]
  obtain ⟨i,hi⟩ := b
  have r :
      binEntropy m * (1-μ.posterior s (x i) (x i w) (s e)-K*(1-μ.mass s (s e))) ≤
        K * info μ x := by
    cases i
    · exact (h.row hk hm _ (low false w) s (s e)).trans
        (mul_le_mul_of_nonneg_left cheap.1.2 (zero_le_one.trans hk))
    exact (h.swap.row hk hm _ (low true w) s (s e)).trans
      (mul_le_mul_of_nonneg_left cheap.1.1 (zero_le_one.trans hk))
  have t := binEntropy_nonneg hm.1.le hm.2.le
  linarith only [r,mul_le_mul_of_nonneg_left hi t,
    mul_le_mul_of_nonneg_left d (mul_nonneg (zero_le_one.trans hk) t)]

/-- A sufficient condition for the shared message of every system
at the silence budget to be constant. Only the observed law enters. -/
theorem constant_of_density (h : μ.DensityBound (x false) (x true) K) (hk : 1 ≤ K)
    (hm : m ∈ Ioo (0 : ℝ) 1) (low : ∀ i e, m ≤ μ.mass (x i) (x i e))
    (weak : K * (1 + 3 * binEntropy m) * info μ x < binEntropy m * (1 - √(K - 1)))
    (cheap : objective μ x s ≤ info μ x) :
    ∃ z, ∀ w, s w = z :=
  Classical.byContradiction fun v => weak.not_ge (announcement_bound h hk hm low cheap v)

theorem objective_of_constant (hc : ∃ z, ∀ w, s w = z) :
    objective μ x s = info μ x := by
  obtain ⟨z,h⟩ := hc
  have a (i) : μ.given s (x i) = 0 :=
    (μ.given_zero_iff _ _).mpr (fun u v _ => (h u).trans (h v).symm)
  have b : μ.H s = 0 := (congrArg μ.H (funext h)).trans (μ.H_const _)
  have q := add_nonneg (residual_nonneg μ x s) (hiddenEntropy_nonneg μ x s)
  rw [← joint_gap,a,a,b,add_zero,add_zero,sub_zero] at q
  rw [objective,a,a,b,max_self,add_zero,add_zero,sub_zero,max_eq_right q]

theorem best_le_info (μ : Law E) (x : Bool → E → X) : μ.bestExcess x ≤ info μ x := by
  have h := best_le (x := x) μ.push_id (raw_decodes x (fun _ => ()))
  simpa only [Function.comp_id,raw_worst,objective_of_constant (s := fun _ : E => ())
    ⟨(),fun _ => rfl⟩] using h

variable (μ x) in
/-- A test on the observed atoms suffices to compute the full optimum,
including finite extensions with arbitrary extra randomness. -/
theorem best_eq_info (h : μ.DensityBound (x false) (x true) K) (hk : 1 ≤ K)
    (hm : m ∈ Ioo (0 : ℝ) 1) (low : ∀ i e, m ≤ μ.mass (x i) (x i e))
    (weak : K * (1 + 3 * binEntropy m) * info μ x < binEntropy m * (1 - √(K - 1))) :
    μ.bestExcess x = info μ x := by
  obtain ⟨E',_,ν,f,S',q,_,push,_,e⟩ := minimum μ x
  let y := fun i => x i ∘ f
  have b : ν.DensityBound (y false) (y true) K := by
    intro i j
    dsimp [y]
    rw [show (fun w => (x false (f w),x true (f w))) = reports x ∘ f from rfl,
      push.mass,push.mass,push.mass]
    exact h i j
  have l (i) (w) : m ≤ ν.mass (y i) (y i w) := by
    rw [show y i = x i ∘ f from rfl,push.mass]
    exact low i (f w)
  have eq : info ν y = info μ x := info_pull push x
  rw [raw_worst] at e
  have c : objective ν y q ≤ info ν y := e.trans_le ((best_le_info μ x).trans_eq eq.symm)
  have d := constant_of_density b hk hm l (by rw [eq]; exact weak) c
  exact e.symm.trans ((objective_of_constant d).trans eq)

end Rati.Condensation.TwoReader

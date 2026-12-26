/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.SilentLabel

/-!
# Lower bound from one frequently announcing row
-/

noncomputable section
namespace Rati.Condensation.Law
open Real Set Rati.Learning

variable {E X Y S : Type} [Fintype E] {μ : Law E}
  {x : E → X} {y : E → Y} {K : ℝ}

private theorem ramp {p t : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Icc 0 p) :
    t * binEntropy p ≤ p * binEntropy t := by
  have a := strictConcave_binEntropy.concaveOn.2
    (show p ∈ Icc (0 : ℝ) 1 from ⟨hp.1.le,hp.2.le⟩) (show (0 : ℝ) ∈ Icc 0 1 by norm_num)
    (div_nonneg ht.1 hp.1.le) (sub_nonneg.mpr ((div_le_one hp.1).mpr ht.2)) (by ring)
  simp only [smul_eq_mul,mul_zero,add_zero,div_mul_cancel₀ _ hp.1.ne',binEntropy_zero] at a
  rw [div_mul_eq_mul_div,div_le_iff₀ hp.1,mul_comm (binEntropy t)] at a
  exact a

/-- A tent under binary entropy with peak at m. The mass u lies
in both the announcement and a row of conditional mass at most c. -/
private theorem tent {m q c u : ℝ} (hm : m ∈ Ioo (0 : ℝ) 1) (hq : q ∈ Icc (0 : ℝ) 1)
    (low : m ≤ c) (sub : u ≤ q) (cap : u ≤ c) :
    binEntropy m * (u-c*q) ≤ c * binEntropy q := by
  have p := binEntropy_nonneg hm.1.le hm.2.le
  have t := binEntropy_nonneg hq.1 hq.2
  have a := hm.1.le.trans low
  rcases le_total q m with le|le
  · linarith only [ramp hm ⟨hq.1,le⟩,mul_le_mul_of_nonneg_right low t,
      mul_le_mul_of_nonneg_left sub p,mul_nonneg p (mul_nonneg a hq.1)]
  have b := ramp (show 1-m ∈ Ioo (0 : ℝ) 1 by constructor <;> linarith [hm.1,hm.2])
    (show 1-q ∈ Icc 0 (1-m) from ⟨sub_nonneg.mpr hq.2,sub_le_sub_left le _⟩)
  rw [binEntropy_one_sub,binEntropy_one_sub] at b
  linarith only [mul_le_mul_of_nonneg_left cap p,mul_le_mul_of_nonneg_left b a,
    mul_nonneg a (mul_nonneg hm.1.le t)]

private theorem binary_expect (μ : Law E) (f : E → Bool) (y : E → Y) :
    μ.given f y = μ.p.expect (fun e => binEntropy (μ.posterior f y (y e) true)) := by
  classical
  let _ := Fintype.ofFinite (Set.range y)
  let g := Set.rangeFactorization y
  have m (a) : μ.mass g (g a) = μ.mass y (y a) := by
    simp [mass,g,Set.rangeFactorization,Subtype.mk.injEq]
  have v (a) : μ.posterior f g (g a) true = μ.posterior f y (y a) true := by
    rw [posterior,posterior,m]
    congr 1
    unfold mass
    apply Finset.sum_congr rfl
    intro w _
    by_cases e : f w = true <;> by_cases t : y w = y a <;>
      simp [g,Set.rangeFactorization,e,t]
  have u : μ.given f y = μ.given f g := by
    unfold given
    exact congrArg₂ (· - ·) (μ.H_congr (by simp [g,Set.rangeFactorization]))
      (μ.H_congr (by simp [g,Set.rangeFactorization]))
  rw [u,μ.given_binary f g (fun i => μ.posterior f g i true)
    (fun i => (μ.posterior_weight f true g i).symm),
    μ.group_on g Finset.univ (fun _ => Finset.mem_univ _) (fun i =>
      binEntropy (μ.posterior f g i true))]
  simp only [v,ProbDist.expect]

/-- A report where z is rare forces entropy in the shared record
conditional on the other report. Only the minimum marginal atom, the
probability of z and the density ratio enter the estimate. -/
theorem DensityBound.row (h : μ.DensityBound x y K) (hk : 1 ≤ K)
    {m : ℝ} (hm : m ∈ Ioo (0 : ℝ) 1) (a : X) (low : m ≤ μ.mass x a)
    (s : E → S) (z : S) :
    binEntropy m * (1-μ.posterior s x a z-K*(1-μ.mass s z)) ≤ K * μ.given s y := by
  classical
  let A := μ.mass x a
  let f := fun w => decide (s w ≠ z)
  let t := fun w => decide (s w ≠ z ∧ x w = a)
  have r : μ.mass f true = 1-μ.mass s z := by
    rw [← μ.p.sum_eq_one,mass,mass,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro w _
    by_cases e : s w = z <;> simp [e,f]
  have b : μ.mass t true = A*(1-μ.posterior s x a z) := by
    rw [mul_sub,mul_one]
    unfold A
    rw [posterior_weight,mass,mass,mass,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro w _
    by_cases e : s w = z <;> by_cases k : x w = a <;> simp [e,k,t]
  have l : μ.given f y ≤ μ.given s y := by
    unfold given
    apply sub_le_sub_right
    exact μ.H_mono (by
      intro u v e
      change (s u,y u) = (s v,y v) at e
      exact Prod.ext (by simp [f,(Prod.mk.inj e).1]) (Prod.mk.inj e).2)
  let c := K*A
  have pa : 0 < A := hm.1.trans_le low
  have u : m ≤ c := low.trans (le_mul_of_one_le_left pa.le hk)
  have d : μ.p.expect (fun w => binEntropy m *
        (μ.posterior t y (y w) true - c*μ.posterior f y (y w) true)) ≤
      μ.p.expect (fun w => c * binEntropy (μ.posterior f y (y w) true)) := by
    apply ProbDist.expect_mono
    intro e
    apply tent hm ⟨μ.posterior_nonneg _ _ _ _,μ.posterior_le_one _ _ _ _⟩ u
    · unfold posterior
      apply div_le_div_of_nonneg_right _ (μ.mass_nonneg _ _)
      unfold mass
      apply Finset.sum_le_sum
      intro w _
      by_cases p : s w = z <;> by_cases q : x w = a <;> by_cases m : y w = y e <;>
        simp [p,q,m,f,t,μ.p.nonneg]
    rw [posterior,div_le_iff₀ (μ.mass_pos y e)]
    refine le_trans ?_ (h a (y e))
    unfold mass
    apply Finset.sum_le_sum
    intro w _
    by_cases p : s w = z <;> by_cases q : x w = a <;> by_cases m : y w = y e <;>
      simp [p,q,m,t,μ.p.nonneg]
  rw [ProbDist.expect_const_mul,ProbDist.expect_sub,posterior_mean,
    ProbDist.expect_const_mul,posterior_mean,ProbDist.expect_const_mul,← binary_expect,r,b] at d
  have k := d.trans (mul_le_mul_of_nonneg_left l (hm.1.le.trans u))
  apply le_of_mul_le_mul_left _ pa
  unfold c at k
  linarith only [k]

end Rati.Condensation.Law

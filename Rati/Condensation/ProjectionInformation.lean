/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ObservationInformation
import Rati.Condensation.SourceProjection

/-!
# Information lost on averaging rows of a channel

The loss equals the average relative entropy from a row to the
mean row in its fibre. It vanishes exactly when all rows in each
fibre are identical. The mean includes the row being compared,
so zero transition probabilities cause no singularities.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

variable {E Z G F B X D : Type} [Fintype E] [Fintype Z] [Fintype G] [Fintype F] [Fintype D]
    {μ : Law E} {ρ : Law Z} {ω : Law G} {ν : Law F}
    {r : Z → E} {u : G → Z} {t : G → D} {x : Bool → E → X} {v : ℝ}
    {K : Channel Z D ℝ}

def loss (p : ρ.Push μ r) (K : Channel Z D ℝ) :=
  mutualInfo ρ.p K - mutualInfo μ.p (K.comp p.conditional)

theorem loss_observe (p : ρ.Push μ r) (h : ω.Push ρ u) (t : G → D) :
    loss p (h.observe t) = extra ω u r t := by
  rw [loss,← h.observe_projection p,h.mutualInfo_observe,(h.comp p).mutualInfo_observe,extra]
  ring

theorem loss_nonneg (p : ρ.Push μ r) (K : Channel Z D ℝ) : 0 ≤ loss p K := by
  obtain ⟨G,i,ω,u,t,h,rfl⟩ := ρ.realize_channel K
  rw [loss_observe p h t]
  exact extra_nonneg _ _ _ _

theorem loss_kl (p : ρ.Push μ r) (K : Channel Z D ℝ) :
    loss p K = ρ.p.expect (fun z => klDiv (K z) (K.comp p.conditional (r z))) := by
  obtain ⟨G,i,ω,u,t,h,rfl⟩ := ρ.realize_channel K
  rw [loss_observe p h t,← h.observe_projection p]
  let f := fun zd : Z × D => log (h.observe t zd.1 zd.2 / (h.comp p).observe t (r zd.1) zd.2)
  have b := ω.group_on (fun w => (u w,t w)) _ (fun _ => Finset.mem_univ _) f
  rw [Fintype.sum_prod_type] at b
  simp only [klDiv,ProbDist.expect,Finset.mul_sum,← mul_assoc,h.observe_mass]
  refine Eq.trans ?_ b.symm
  rw [extra,given_log,given_log,← ProbDist.expect_sub]
  refine ω.p.expect_congr fun w => ?_
  change -log _ - -log _ = log (h.observe t (u w) (t w) / (h.comp p).observe t (r (u w)) (t w))
  rw [h.observe_row,(h.comp p).observe_row,← show (r ∘ u) w = r (u w) from rfl,
    log_div (ω.posterior_pos _ _ _).ne' (ω.posterior_pos _ _ _).ne']
  ring

theorem loss_ac (p : ρ.Push μ r) (K : Channel Z D ℝ) (z : Z) :
    AbsCont (K z) (K.comp p.conditional (r z)) := by
  intro d h
  have a : 0 < p.conditional (r z) z := by
    simp [Push.conditional,div_pos (ρ.pos z) (μ.pos (r z))]
  rw [Channel.comp_apply]
  exact (Finset.sum_pos' (fun i _ => mul_nonneg
    ((p.conditional (r z)).nonneg i) ((K i).nonneg d))
    ⟨z,Finset.mem_univ _,mul_pos a (((K z).nonneg d).lt_of_ne h.symm)⟩).ne'

theorem loss_zero (p : ρ.Push μ r) (K : Channel Z D ℝ) :
    loss p K = 0 ↔ ∀ z, K z = K.comp p.conditional (r z) := by
  rw [loss_kl,ProbDist.expect,Finset.sum_eq_zero_iff_of_nonneg
    (fun z _ => mul_nonneg (ρ.p.nonneg _) (klDiv_nonneg (loss_ac p K z)))]
  simp only [Finset.mem_univ,forall_const,mul_eq_zero,(ρ.pos _).ne',false_or,
    klDiv_eq_zero_iff (loss_ac p K _)]

theorem loss_iff (p : ρ.Push μ r) (K : Channel Z D ℝ) :
    loss p K = 0 ↔ ∀ z w, r z = r w → K z = K w := by
  rw [loss_zero]
  constructor
  · intro h z w e
    exact (h z).trans ((congrArg _ e).trans (h w).symm)
  intro h z
  ext d
  rw [Channel.comp_apply]
  have e (w) : p.conditional (r z) w * K w d = p.conditional (r z) w * K z d := by
    by_cases c : r w = r z
    · rw [h w z c]
    simp [Push.conditional,c]
  simp_rw [e]
  rw [← Finset.sum_mul,ProbDist.sum_eq_one,one_mul]

theorem loss_bound (p : ρ.Push μ r) (K : Channel Z D ℝ) :
    2 * ρ.p.expect (fun z => tvDist (K z) (K.comp p.conditional (r z)) ^ 2) ≤ loss p K := by
  rw [loss_kl,← ProbDist.expect_const_mul]
  exact ρ.p.expect_mono fun z => pinsker_ineq _ _ (loss_ac p K z)

end Rati.Condensation.TwoReader.Experiment

/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityLatentSide

/-!
# The orientation restores a small defect

Any intermediate history containing the orientation pays at most
the loss of the full history's prediction at the selected spike.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Latent
open Real Set TwoReader Masks Rati.Learning Law Law.Local Words.Order Rigidity

open Relative

variable (p : Noise) {F S T U Y : Type} [Fintype F] {ν : Law F}
    {n r : ℕ} {z : F → Fin n → State} {s : F → S} {t : F → T}
    {x : F → State} {A : Finset (Fin n)} {i : Fin n} {C ε δ : ℝ}

theorem defect_le {q : State → ℝ} (m : q ∈ Seed.weights State) (b : Bool) :
    defect p q ≤ divergence q (raised p b).p.prob := by
  rw [Rigidity.decompose p m b]
  refine le_add_of_nonneg_right (mul_nonneg (price_pos p).le ?_)
  obtain ⟨G,j,ρ,e,rfl⟩ := Seed.support m
  have h (j : Bool) : 0 ≤ divergence (Weighted.mass (ρ.mass e) (read j)) (side p b) := by
    rw [show Weighted.mass (ρ.mass e) (read j) = ρ.mass (read j ∘ e) from
      funext (Weighted.mass_eq (ρ := ρ) (e := e) (fun _ => rfl) _)]
    let P : ProbDist Bool ℝ := ⟨ρ.mass (read j ∘ e),ρ.mass_nonneg _,ρ.mass_sum _⟩
    let Q : ProbDist Bool ℝ := ⟨side p b,fun i => (side_pos p b i).le,side_sum p b⟩
    have a : AbsCont P Q := fun i _ => (side_pos p b i).ne'
    exact (klDiv_nonneg a).trans_eq (equal_kl a).symm
  exact add_nonneg (h false) (h true)

theorem restored (m : LossBound p C) (h : Function.FactorsThrough s t)
    (f : Function.FactorsThrough (bit p ν x t) s) :
    single p ν x s ≤ C * single p ν x t := by
  obtain ⟨b,e⟩ := (Function.factorsThrough_iff _).mp f
  let P := fun u => raised p (b u)
  have l := ν.p.expect_mono fun v => defect_le p (ν.posterior_simplex x s v) (b (s v))
  rw [single_eq,expected ν x s P] at l
  have r := label_loss p m ν x t
  change ν.p.expect (fun v => divergence (ν.posterior x t (t v))
    (raised p (label p ν x t (t v))).p.prob) ≤ _ at r
  rw [expected ν x t (fun u => raised p (label p ν x t u))] at r
  have a (v) : label p ν x t (t v) = b (s v) := congrFun e v
  simp only [a] at r
  exact l.trans ((sub_le_sub le_rfl (ν.given_le x h)).trans r)

/-- For any prescribed entropy tolerance there is a positive
error tolerance that works for every signal alphabet. -/
theorem tolerance (e : 0 < ε) : ∃ η : ℝ, 0 < η ∧ η ≤ 1/2 ∧ binEntropy η < ε := by
  have a := (isOpen_lt binEntropy_continuous continuous_const).mem_nhds
    (show (0:ℝ) ∈ {x | binEntropy x < ε} by simpa using e)
  obtain ⟨r,u,h⟩ := Metric.mem_nhds_iff.mp a
  have t : 0 < min (r/2) (1/2) := by positivity
  refine ⟨min (r/2) (1/2),t,min_le_right _ _,h ?_⟩
  change min (r/2) (1/2) ∈ Metric.ball (0:ℝ) r
  rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos t]
  exact (min_le_left _ _).trans_lt (half_lt_self u)

theorem sufficient (m : LossBound p C) (h : Function.FactorsThrough s t) (j : Bool)
    {η : ℝ} (l : η ≤ 1 / 2)
    (a : ν.given (read j ∘ x) s - ν.given (read j ∘ x) t + C * single p ν x t <
      (1 / 2 - p.p) ^ 2 * η) :
    ν.given (bit p ν x t) s < binEntropy η := by
  by_contra! w
  have r := ν.binary_error_floor _ _ l w (fun a => majority (ν.posterior (read j ∘ x) s a true))
  exact a.not_ge ((mul_le_mul_of_nonneg_left r (sq_nonneg _)).trans (side_error p m h ν x j))

end Rati.Condensation.NoisyParity.Words.Latent

/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.LawCalibration
import Rati.Condensation.SupportBound

/-!
# Sampling a mixture and restoring its exact marginal

The public index selects a component from a short list. The
same change of weights gives entropy lower bounds for all tests.
-/

noncomputable section
namespace Rati.Condensation.Cover
open Real Set Rati.Learning Law

variable {A B F I : Type} [Fintype A] [Fintype B] [Fintype F] [Fintype I]
    (μ : Law F) (z : F → I) (w : Law A) (ν : Law B) (y : A → B → I)
    {R ε : ℝ}

theorem mixture_sample (r : 1 ≤ R) (e : ε ∈ Ioo (0 : ℝ) 1)
    (mean : ∀ i, w.p.expect (fun a => ν.mass (y a) i) = μ.mass z i)
    (cap : ∀ a i, ν.mass (y a) i ≤ R * μ.mass z i) :
    ∃ (k : ℕ) (_ : NeZero k) (f : Fin k → A) (σ : Law (B × Fin k)),
      log k ≤ log R + sampleCost (Fintype.card I) ε ∧
      σ.SameLaw (fun v => y (f v.2) v.1) μ z ∧
      ∀ {X : Type} (g : B × Fin k → X),
        (1 - ε) * (ν.prod (position k)).given g Prod.snd ≤ σ.given g Prod.snd := by
  classical
  have : Nonempty I := μ.nonempty.map z
  let h := fun i a => if μ.mass z i = 0 then 1 else ν.mass (y a) i / μ.mass z i
  have mul (i a) : μ.mass z i * h i a = ν.mass (y a) i := by
    unfold h
    split
    next u =>
      rw [u,zero_mul]
      exact le_antisymm (ν.mass_nonneg _ _) ((cap a i).trans_eq (by rw [u,mul_zero]))
    next u => exact mul_div_cancel₀ _ u
  have p (i a) : h i a ∈ Icc 0 R := by
    rcases (μ.mass_nonneg z i).eq_or_lt with u|u
    · simp [h,← u,r]
    unfold h
    rw [ite_eq_right u.ne']
    exact ⟨div_nonneg (ν.mass_nonneg _ _) u.le,(div_le_iff₀ u).mpr (cap a i)⟩
  have m (i) : w.p.expect (h i) = 1 := by
    by_cases u : μ.mass z i = 0
    · simp [h,u,ProbDist.expect_const]
    apply mul_left_cancel₀ u
    rw [← ProbDist.expect_const_mul,mul_one]
    simp_rw [mul]
    exact mean i
  obtain ⟨k,hk,f,c,b⟩ := sample_list w h p m r ⟨e.1,e.2.le⟩
  let g := fun v : B × Fin k => y (f v.2) v.1
  have t (i) : (ν.prod (position k)).mass g i =
      (position k).p.expect (h i ∘ f) * μ.mass z i := by
    rw [mul_comm,← ProbDist.expect_const_mul]
    simp_rw [Function.comp_apply,mul]
    rw [mass,Fintype.sum_prod_type,Finset.sum_comm,ProbDist.expect]
    apply Finset.sum_congr rfl
    intro j _
    rw [mass,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    by_cases l : y (f j) u = i <;> simp [g,l,Law.prod_apply,mul_comm]
  obtain ⟨σ,a,l⟩ := (ν.prod (position k)).calibrate μ g z e fun i => by
    rw [t]
    exact ⟨mul_le_mul_of_nonneg_right (b i).1 (μ.mass_nonneg _ _),
      mul_le_mul_of_nonneg_right (b i).2 (μ.mass_nonneg _ _)⟩
  exact ⟨k,hk,f,σ,c,a,fun g => given_lower _ (sub_nonneg.mpr e.2.le) l g _⟩

end Rati.Condensation.Cover

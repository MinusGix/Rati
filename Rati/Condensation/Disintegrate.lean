/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.PosteriorValue
import Rati.Condensation.ReferenceEntropy

/-!
# Sampling a finite observation given another
-/

noncomputable section
namespace Rati.Condensation.Law
open Real Set Rati.Learning

variable {F S T : Type} [Fintype F] [Fintype S] (ν : Law F) (s : F → S) (t : F → T)

/-- Conditional draw of s given t. On a null cell draw from the
marginal, which makes the kernel total without a default letter. -/
def disintegrate : Channel T S ℝ where
  kernel a := if h : 0 < ν.mass t a then
    ⟨ν.posterior s t a,fun b => ν.posterior_nonneg s b t a,by
      apply mul_left_cancel₀ h.ne'
      rw [Finset.mul_sum,mul_one]
      simp_rw [posterior_weight]
      classical
      simp only [mass]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      by_cases e : t y = a <;> simp [e]⟩
    else ⟨ν.mass s,ν.mass_nonneg s,ν.mass_sum s⟩

theorem disintegrate_mass (a : T) (b : S) :
    ν.mass t a * ν.disintegrate s t a b = ν.mass (fun y => (s y,t y)) (b,a) := by
  rw [← posterior_weight]
  by_cases g : 0 < ν.mass t a
  · simp [disintegrate,g]
  rw [(ν.mass_nonneg t a).antisymm (not_lt.mp g) |>.symm,zero_mul,zero_mul]

variable (f : S → T)

theorem disintegrate_map (a : T) (b : S) [DecidableEq T] :
    ν.mass (f ∘ s) a * ν.disintegrate s (f ∘ s) a b =
      if f b = a then ν.mass s b else 0 := by
  rw [disintegrate_mass,mass,mass,Finset.ite_sum_zero]
  apply Finset.sum_congr rfl
  intro i _
  by_cases e : s i = b <;> simp [e]

end Rati.Condensation.Law

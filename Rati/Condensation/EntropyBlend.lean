/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ConditionalCharge

/-!
# Conditional entropy under a binary mixture
-/

noncomputable section
namespace Rati.Condensation.Law
open Real Set Rati.Learning

variable {E S X : Type} [Fintype E] {μ ν ρ : Law E} {t : ℝ}

/-- A two-term mixture, allowing the second law to be relabeled
before mixing. Its conditional entropy is at least the lesser of
its constituents' conditional entropies. If the mixture attains
the lower bound, the first law agrees with its conditional law. -/
theorem given_blend {e : E ≃ E} (ht : t ∈ Ioo (0 : ℝ) 1)
    (mix : ∀ w, ρ.p w = (1 - t) * μ.p w + t * ν.p (e.symm w))
    {s : E → S} {x : E → X}
    (le : μ.given s x ≤ ν.given (s ∘ e) (x ∘ e)) :
    μ.given s x ≤ ρ.given s x ∧ (ρ.given s x ≤ μ.given s x →
      ∀ w, μ.mass (fun z => (s z, x z)) (s w, x w) =
        μ.mass x (x w) * ρ.mass (fun z => (s z, x z)) (s w, x w) / ρ.mass x (x w)) := by
  have h (k : E → ℝ) : ρ.p.expect k =
      (1 - t) * μ.p.expect k + t * ν.p.expect (k ∘ e) := by
    rw [ProbDist.expect,ProbDist.expect,ProbDist.expect,← e.symm.sum_comp
      (fun w => ν.p w * (k ∘ e) w),Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun w _ => by simp only [mix,Function.comp_apply,
      Equiv.apply_symm_apply,add_mul,mul_assoc]
  rw [← ρ.expect_charge,h]
  have a : μ.given s x ≤ μ.p.expect (ρ.charge s x) := ρ.given_le_charge μ id s x
  have b := le.trans (ρ.given_le_charge ν e s x)
  have low := mul_le_mul_of_nonneg_left b ht.1.le
  constructor
  · linarith only [low,mul_le_mul_of_nonneg_left a (sub_nonneg.mpr ht.2.le)]
  intro k
  apply (ρ.given_charge μ id s x).2
  refine a.eq_or_lt.resolve_right fun lt => ?_
  linarith only [low,k,mul_lt_mul_of_pos_left lt (sub_pos.mpr ht.2)]

/-- In particular, if the second law has higher entropy for a given
message, mixing in that law cannot reduce its entropy. -/
theorem H_blend (ht : t ∈ Ioo (0 : ℝ) 1)
    (mix : ∀ w, ρ.p w = (1 - t) * μ.p w + t * ν.p w)
    {s : E → S} (le : μ.H s ≤ ν.H s) : μ.H s ≤ ρ.H s := by
  have e (α : Law E) : α.H s = α.given s (fun _ => ()) := by
    rw [given,H_const,sub_zero]
    exact α.H_congr (by simp)
  rw [e μ,e ρ]
  exact (given_blend (e := Equiv.refl E) ht mix ((e μ).symm.trans_le (le.trans_eq (e ν)))).1

/-- If the two records together identify the world, equality under
mixing forces identical likelihood ratios within each conditioning cell. -/
theorem cross_ratio (μ ρ : Law E) {s : E → S} {x : E → X}
    (ident : Function.Injective (fun w => (s w, x w)))
    (agree : ∀ w, μ.mass (fun z => (s z, x z)) (s w, x w) =
        μ.mass x (x w) * ρ.mass (fun z => (s z, x z)) (s w, x w) / ρ.mass x (x w))
    (i j : E) (eq : x i = x j) : μ.p i * ρ.p j = μ.p j * ρ.p i := by
  have point (α : Law E) (w) : α.mass (fun z => (s z, x z)) (s w, x w) = α.p w := by
    rw [mass,Finset.sum_eq_single w]
    · simp
    · exact fun z _ ne => ite_eq_right (fun e => ne (ident e))
    simp
  simp_rw [point] at agree
  rw [agree i,agree j,eq]
  ring

end Rati.Condensation.Law

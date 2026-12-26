/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.SilenceCriterion
import Rati.Condensation.AgreementEntropy

/-!
# One informative report beats silence
-/

noncomputable section
namespace Rati.Condensation.TwoReader
open Real Set Rati.Learning Law

variable {E X : Type} [Fintype E] {μ : Law E} {x : Bool → E → X} {i : Bool} {e : E}

open Classical in
/-- A reader marks just the report at e. -/
def markReport (x : Bool → E → X) (i : Bool) (e w : E) := decide (x i w = x i e)

theorem markReport_mass (μ : Law E) (x : Bool → E → X) (i : Bool) (e : E) :
    μ.mass (markReport x i e) true = μ.mass (x i) (x i e) := by
  classical
  unfold mass
  apply Finset.sum_congr rfl
  intro w _
  by_cases h : x i w = x i e <;> simp [markReport,h]

/-- A single dependence witness suffices for the announcement to
tell the other reader something about its own report. -/
theorem markReport_informative
    (dep : μ.mass (fun w => (x i w, x (!i) w)) (x i e, x (!i) e) ≠
      μ.mass (x i) (x i e) * μ.mass (x (!i)) (x (!i) e)) :
    μ.given (markReport x i e) (x (!i)) < μ.H (markReport x i e) := by
  classical
  let s := markReport x i e
  let y := x (!i)
  refine lt_of_le_of_ne (μ.given_le_H s y) ?_
  intro eq
  have c : μ.given s (fun _ => ()) = μ.H s := by
    rw [given,H_const,sub_zero]
    exact μ.H_congr (by simp)
  have p := (μ.given_eq_iff_posterior s (f := fun _ => ()) (g := y)
    (fun _ _ _ => rfl)).mp (eq.trans c.symm) e true
  have a : μ.mass (fun w => (s w,y w)) (true,y e) =
      μ.mass (fun w => (x i w,y w)) (x i e,y e) := by
    unfold mass
    apply Finset.sum_congr rfl
    intro w _
    by_cases h : x i w = x i e <;> by_cases k : y w = y e <;> simp [s,markReport,h,k]
  have t : μ.posterior s (fun _ => ()) () true = μ.mass s true := by
    have u : μ.mass (fun _ => ()) () = 1 := by simp [mass,μ.p.sum_eq_one]
    rw [posterior,u,div_one,mass,mass]
    apply Finset.sum_congr rfl
    intro w _
    cases s w <;> simp
  rw [t,show μ.mass s true = _ from markReport_mass μ x i e,posterior,a] at p
  exact dep ((div_eq_iff (μ.mass_pos y e).ne').mp p)

theorem objective_markReport
    (low : binEntropy (μ.mass (x i) (x i e)) ≤ info μ x) :
    objective μ x (markReport x i e) = info μ x - gained μ x (markReport x i e) (!i) := by
  let s := markReport x i e
  have g : μ.given s (x i) = 0 := (μ.given_zero_iff _ _).mpr (by
    intro w v same
    simp [s,markReport,same])
  have h : μ.H s ≤ info μ x := by rw [H_binary,markReport_mass]; exact low
  have t : 0 ≤ μ.given s (x (!i)) :=
    sub_nonneg.mpr (μ.H_mono (fun _ _ h => congrArg Prod.snd h))
  change objective μ x s = info μ x - gained μ x s (!i)
  rw [objective,gained]
  cases i <;> simp only [g,Bool.not_false,Bool.not_true,add_zero] at * <;>
    rw [max_eq_right (by apply max_le <;> linarith only [t,h])] <;> ring

/-- When a single atom is cheap enough and informative, silence
is strictly suboptimal. No extra randomness or seed is needed. -/
theorem best_lt_info_of_report
    (low : binEntropy (μ.mass (x i) (x i e)) ≤ info μ x)
    (dep : μ.mass (fun w => (x i w, x (!i) w)) (x i e, x (!i) e) ≠
      μ.mass (x i) (x i e) * μ.mass (x (!i)) (x (!i) e)) :
    μ.bestExcess x < info μ x := by
  have a := best_le (x := x) μ.push_id (raw_decodes x (markReport x i e))
  simp only [Function.comp_id,raw_worst,objective_markReport low] at a
  exact a.trans_lt (sub_lt_self _ (sub_pos.mpr (markReport_informative dep)))

end Rati.Condensation.TwoReader

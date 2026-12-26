/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityCheck
import Rati.Condensation.ParityPrivateValue
import Rati.Condensation.ParityIrrational
import Rati.Condensation.RationalLaw

/-!
# Exact attainment for rational noisy parity experiments
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Refined
open Real Set TwoReader Masks Words Law Rati.Learning

open Priority
variable {E X S : Type} [Fintype E] {n : Noise} {μ : Law E}
  {x : Bool → E → X} {b : E → Bool × Bool} {s : E → S}

namespace Experiment
variable (e : Experiment n μ x b) (rat : μ.Rational)
include e rat

theorem rational_noise : ¬ Irrational n.p := by
  obtain ⟨q,h⟩ := rat.push e.push (false,true)
  change (q : ℝ) = n.p / 2 at h
  exact fun k => k ⟨2*q,by push_cast; linarith⟩

theorem missing (hi : star.p ≤ n.p) : ¬ Fits n μ x b := by
  have a := Arithmetic.irrational_mark hi (e.rational_noise rat)
  have k (i : Bool) (f : E → Bool) (j : Bool) : ¬ Irrational (markRate μ b i f j) := by
    obtain ⟨q,h⟩ := rat.mass (fun w => (Words.read i (b w),f w)) (j,true)
    exact fun t => t ⟨2*q,by rw [Rat.cast_mul,Rat.cast_ofNat,h,markRate]⟩
  rintro ⟨i,u,v,_,_,⟨_,l,_,r⟩|⟨_,l,_,r⟩⟩ <;> rw [← l,← r] at a <;>
    exact a.elim (k _ _ _) (k _ _ _)

/-- The gate is the only way a rational experiment can attain the
private minimum, even at the crossing. -/
theorem rational_iff :
    μ.bestExcess x = Private.value μ x ↔ n.p ≤ star.p := by
  rw [e.value,← optimum_eq_pinScore,e.best_eq_iff]
  exact ⟨fun h => h.elim id fun t => le_of_not_gt fun g => e.missing rat g.le t,Or.inl⟩

theorem rational_strict (hi : star.p < n.p) : Private.value μ x < μ.bestExcess x := by
  rw [e.value,← optimum_eq_pinScore]
  exact e.strict_of_missing hi (e.missing rat hi.le)

theorem rational_gate (s : E → S) :
    objective μ x s = optimum n ↔ n.p ≤ star.p ∧
      ∃ j, ∀ w v, s w = s v ↔ gate j (b w) = gate j (b v) := by
  rw [e.optimal_iff_shared]
  refine ⟨fun h => h.resolve_right ?_,Or.inl⟩
  exact fun ⟨hi,i,u,v,t,_⟩ => e.missing rat hi ⟨i,u,v,t⟩

/-- An exact decision separation on a single experiment requires at
least one irrational weight. -/
theorem no_rational_split : ¬ Split n μ x b :=
  fun h => (e.split_iff.mp h).elim fun eq f => e.missing rat eq.ge f

end Experiment

/-- From an unlabelled rational table to the private optimum and the
exact criterion for a strict gap on the original table. -/
theorem diagnose [Nonempty E] [DecidableEq X] (t : Weights E) (x : Bool → E → X)
    (r : E) (ok : t.parity x r) :
    ∃ n : Noise, n.p = (t.noise x r : ℝ) ∧
      Experiment n t.law x (t.bits x r) ∧
      Private.value t.law x = pinScore n ∧
      (t.law.bestExcess x = Private.value t.law x ↔ n.p ≤ star.p) ∧
      (Private.value t.law x < t.law.bestExcess x ↔ star.p < n.p) := by
  obtain ⟨m,h,e⟩ := t.parity_sound x r ok
  have a := e.rational_iff t.rational
  exact ⟨m,h,e,e.value,a,
    ⟨fun l => lt_of_not_ge fun k => l.ne (a.mpr k).symm,e.rational_strict t.rational⟩⟩

end Rati.Condensation.NoisyParity.Refined

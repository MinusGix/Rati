/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.Check
import Rati.Condensation.LogPrime
import Rati.Condensation.IndependentSeed

/-!
# Rational laws, rational events and finite tables
-/

noncomputable section
namespace Rati.Condensation
open Real Set Rati.Learning

variable {E D : Type} [Fintype E] [Fintype D]

namespace Law
/-- The displayed positive support has rational weights. -/
def Rational (μ : Law E) := ∀ w, ∃ q : ℚ, (q : ℝ) = μ.p w

variable {μ : Law E} {ν : Law D}

theorem Rational.mass (h : μ.Rational) {X : Type} (f : E → X) (x : X) :
    ∃ q : ℚ, (q : ℝ) = μ.mass f x := by
  classical
  choose a ha using h
  exact ⟨∑ w, if f w = x then a w else 0,by
    rw [Rat.cast_sum,Law.mass]
    exact Finset.sum_congr rfl fun w _ => by split <;> simp [ha]⟩

theorem Rational.push (h : μ.Rational) {f : E → D} (e : μ.Push ν f) : ν.Rational := by
  intro w
  rw [← e w]
  exact h.mass _ _

theorem Rational.prod (h : μ.Rational) (k : ν.Rational) : (μ.prod ν).Rational := by
  intro w
  obtain ⟨a,ha⟩ := h w.1
  obtain ⟨b,hb⟩ := k w.2
  exact ⟨a*b,by rw [Rat.cast_mul,ha,hb,Law.prod_apply]⟩

theorem Rational.no_event (h : μ.Rational) {X : Type} (f : E → X) (x : X) :
    ¬ Irrational (μ.mass f x) := fun k => k (h.mass _ _)

end Law

theorem Weights.rational [Nonempty E] (t : Weights E) : t.law.Rational := by
  intro w
  exact ⟨t.weight w / ∑ v, t.weight v,by simp [Weights.law]⟩

end Rati.Condensation

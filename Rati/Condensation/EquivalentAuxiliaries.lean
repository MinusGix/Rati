/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ComparisonStability

/-!
# Stability of a common Blackwell class at the optimal cost
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Comparison
open Real Set Rati.Learning Law

variable {E X A : Type} [Fintype E] [Fintype A] [Nonempty A]
  (μ : Law E) (x : Bool → E → X) (K : Channel E A ℝ) (v : ℝ)

/-- Every feasible auxiliary is equivalent to the same reference
experiment on the source. This hypothesis refers to a single draw. -/
def Equivalent : Prop :=
  ∀ {F B : Type} [Fintype F] [Fintype B] [Nonempty B] {ν : Law F} {p : F → E}
    (h : ν.Push μ p) (q : F → B), tension ν (fun i => x i ∘ p) q ≤ v →
      K.BlackwellDominates (h.observe q) ∧ (h.observe q).BlackwellDominates K

variable {μ x K v}

theorem Equivalent.zero (a : Equivalent μ x K v) (dir : Direction) : Bound μ x K dir v 0 := by
  have : Nonempty E := μ.nonempty
  intro F B i j b ν p h q g
  obtain ⟨l,r⟩ := a h q g
  cases dir
  · exact (Channel.deficiency_zero.mpr l).le
  exact (Channel.deficiency_zero.mpr r).le

/-- The same positive slack gives simulation in both directions,
uniformly even as the auxiliary alphabet grows. -/
theorem Equivalent.uniform (a : Equivalent μ x K v) {ε : ℝ} (e : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {F B : Type} [Fintype F] [Fintype B] [Nonempty B] {ν : Law F} {p : F → E}
        (h : ν.Push μ p) (q : F → B), tension ν (fun i => x i ∘ p) q ≤ v + δ →
          K.Simulates (h.observe q) ε ∧ (h.observe q).Simulates K ε := by
  have : Nonempty E := μ.nonempty
  obtain ⟨d,i,l⟩ := stable _ _ _ _ (a.zero .toRecord) e
  obtain ⟨f,j,r⟩ := stable _ _ _ _ (a.zero .fromRecord) e
  refine ⟨min d f,lt_min i j,?_⟩
  intro F B k g b ν p h q t
  rw [Channel.simulates_iff_deficiency,Channel.simulates_iff_deficiency]
  exact ⟨l h q (t.trans (add_le_add_right (min_le_left _ _) _)),
    r h q (t.trans (add_le_add_right (min_le_right _ _) _))⟩

end Rati.Condensation.TwoReader.Comparison

/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.AuxiliaryMinimum
import Rati.Condensation.PosteriorValue

/-!
# Preserving optimized decision values with bounded observation alphabets
-/

noncomputable section
namespace Rati.Condensation.TwoReader
open Real Set Rati.Learning

open Law Rati.Math

variable {E F X B A : Type} [Fintype E] [Fintype F] [Fintype B] [Fintype A] [Nonempty A]
    {μ : Law E} {ν : Law F} {p : F → E} (x : Bool → E → X)

/-- One additional label per test suffices even if each rule
is reoptimized after the change of experiment. -/
theorem reduce_auxiliary_values (h : ν.Push μ p) (q : F → B)
    {J : Type} [Fintype J] (u : J → E → A → ℝ) {L : Type} [Fintype L]
    (size : Fintype.card E + 2 + Fintype.card J ≤ Fintype.card L) :
    ∃ (G : Type) (_ : Fintype G) (ρ : Law G) (r : G → E) (s : G → L) (a : ρ.Push μ r),
      tension ρ (fun i => x i ∘ r) s ≤ tension ν (fun i => x i ∘ p) q ∧
      ∀ i, (a.observe s).optimum (u i) = (h.observe q).optimum (u i) := by
  let v := fun i (_ : E) b => μ.posteriorValue (u i) (ν.posterior p q b)
  obtain ⟨G,g,ρ,r,s,d,a,b,f,j⟩ := reduce_auxiliary_posteriors x h q v size
  refine ⟨G,g,ρ,r,s,a,b,fun i => ?_⟩
  rw [a.observe_optimum,h.observe_optimum]
  simp_rw [f]
  exact j i

/-- The size bound for a single decision is independent of the
number of actions, states of the extension and original labels. -/
abbrev ValueLabels (E : Type) [Fintype E] := Fin (Fintype.card E + 3)

theorem reduce_value (h : ν.Push μ p) (q : F → B) (u : E → A → ℝ) :
    ∃ (G : Type) (_ : Fintype G) (ρ : Law G) (r : G → E) (s : G → ValueLabels E) (a : ρ.Push μ r),
      tension ρ (fun i => x i ∘ r) s ≤ tension ν (fun i => x i ∘ p) q ∧
      (a.observe s).optimum u = (h.observe q).optimum u := by
  obtain ⟨G,g,ρ,r,s,a,b,k⟩ := reduce_auxiliary_values x h q (fun _ : Unit => u)
    (L := ValueLabels E) (by simp [ValueLabels])
  exact ⟨G,g,ρ,r,s,a,b,k ()⟩

end Rati.Condensation.TwoReader

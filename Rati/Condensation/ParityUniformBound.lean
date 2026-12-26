/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityUniformMiss

/-!
# A necessary price for any help from two uniform masks

Count reports on the unrefined axes. There is a mark on at least
one side. If both readers have one, average their singleton tests.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak
open Real Set
open Rati.Learning TwoReader

variable {U E S : Type} [Fintype U] [Nonempty U] [Fintype E] {n : Noise}

namespace UniformModel
variable (T : UniformModel n U E S)

theorem eligible_of_objective (weak : corr n ≤ 1 / 32)
    (rare : 1 - T.ρ.mass T.s T.z ∈ Ioc (0 : ℝ) (2 * information n))
    (cheap : objective T.ρ (fun i => obs i ∘ T.proj) T.s ≤ information n) :
    T.Eligible := by
  have a : T.ρ.given T.s (obs false ∘ T.proj) = T.ρ.given T.s T.row :=
    congrArg₂ (· - ·) (T.ρ.H_congr (by simp [obs,row])) (T.ρ.H_congr (by simp [obs,row]))
  have b : T.ρ.given T.s (obs true ∘ T.proj) = T.ρ.given T.s T.swap.row :=
    congrArg₂ (· - ·) (T.ρ.H_congr (by simp [obs,row,swap])) (T.ρ.H_congr (by simp [obs,row,swap]))
  rw [objective,info_reports T.push,max_le_iff,max_le_iff,a,b] at cheap
  rw [← T.mass_eq] at rare
  refine ⟨weak,rare.1,rare.2,cheap.1.1,cheap.1.2,?_⟩
  rw [T.gain_eq]
  unfold information at cheap
  linarith only [cheap.2]

theorem size_zero (empty : ∀ i, T.mark i = 0) : T.size = 0 := by
  rw [size,show T.active = fun _ => 0 from funext (fun e => empty (T.row e)),
    ProbDist.expect_const]

private theorem price_at_single (ok : T.Eligible) (large : scale n ≤ reportMass U)
    {i} (left : T.Single i) :
    MarkRange n (reportMass U) ∧ side n.p (2 * reportMass U) ≤
      information n + reportMass U ^ 2 * (unitPrice (reportMass U) + 3.1) := by
  have f := T.single_size left
  have h : MarkRange n (reportMass U) := ⟨ok.weak,large,f ▸ ok.few.le⟩
  have a := T.swap.price_le h left
  rw [T.swap_swap] at a
  refine ⟨h,?_⟩
  rcases T.swap.empty_or_single ok.swap large with empty|⟨j,right⟩
  · have z := T.swap.size_zero empty
    rw [z] at a
    linarith only [a,T.one_price h ok left z,T.swap.markedCost_nonneg,ok.swap.first]
  have g := T.swap.single_size right
  have b := T.price_le h right
  rw [g] at a
  rw [f] at b
  linarith only [a,b,ok.first,ok.swap.first,T.two_recovery h ok left right,sq_nonneg (reportMass U)]

theorem side_price (ok : T.Eligible) (large : scale n ≤ reportMass U) :
    MarkRange n (reportMass U) ∧ side n.p (2 * reportMass U) ≤
      information n + reportMass U ^ 2 * (unitPrice (reportMass U) + 3.1) := by
  rcases T.empty_or_single ok large with a|⟨i,h⟩
  · rcases T.swap.empty_or_single ok.swap large with b|⟨j,k⟩
    · linarith only [ok.nonempty,T.size_zero a,T.swap.size_zero b]
    exact T.swap.price_at_single ok.swap large k
  exact T.price_at_single ok large h

/-- An extension paying at most the cost of silence can only use
a nonconstant record in a narrow neighborhood of the scale. -/
theorem envelope_bound (ok : T.Eligible) (large : scale n ≤ reportMass U) :
    MarkRange n (reportMass U) ∧
    envelope (reportMass U) - information n ≤
      reportMass U ^ 2 * (2 * unitPrice (reportMass U) + 3.81) := by
  obtain ⟨h,b⟩ := T.side_price ok large
  refine ⟨h,?_⟩
  linarith only [h.side_bounds.1,b,mul_le_mul_of_nonneg_right h.cost h.pos.le]

end UniformModel
end Rati.Condensation.NoisyParity.Masks.Weak

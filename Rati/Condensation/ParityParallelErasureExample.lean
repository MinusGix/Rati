/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityParallelErasureRecords
import Rati.Condensation.ParityParallelReproduce

/-!
# Two binary masks for which three labels are necessary on each side
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Parallel
open Real Set Priority Priority.Diagonal Local TwoReader

open Rati.Condensation.Bracket

/-- Each private coin has a rare face of probability 1/64. -/
def rareCoin := coin (1/64) (by norm_num) (by norm_num)

theorem rare_mass : rareCoin.p false = ((63/64 : ℚ) : ℝ) := by norm_num [rareCoin,coin]

theorem rare_range : ErasureRange quarter rareCoin rareCoin false false := by
  have n : quarter.p = ((1/4 : ℚ) : ℝ) := by norm_num [quarter]
  have t : (63/64 : ℚ) ∈ Ioo (0 : ℚ) 1 := by decide +kernel
  have a := binary_spec (Trial.noise_mem n)
  have b := binary_spec t
  have k := (Trial.cost_estimates n t t).2.1
  have l := b.add (a.scale (k := 1 - 63/64) (by decide +kernel))
  have r := (Trial.two.add a.neg).scale (k := 63/64 * (63/64)) (by decide +kernel)
  have x := l.lt r (by decide +kernel)
  have y := r.lt a (by decide +kernel)
  have z := r.lt k (by decide +kernel)
  simp only [ErasureRange,max_self,min_self,hiddenCost,awayPrice,separation,rare_mass,
    n,sub_eq_add_neg,lt_min_iff]
  rw [Rat.cast_sub,Rat.cast_one] at x
  rw [Rat.cast_mul] at x y z
  exact ⟨by simpa only [sub_eq_add_neg] using x.le,y,z⟩

theorem rare_minimum :
    IsLeast (maxExcess '' available quarter rareCoin rareCoin)
      ((63/64 : ℝ)^2 * (log 2 - binEntropy (1/4))) := by
  have k := erasure_minimum rare_range
  rw [hiddenCost,rare_mass] at k
  simpa only [Rat.cast_div,Rat.cast_ofNat,pow_two,quarter] using k

/-- A binary alphabet on even one side is strictly suboptimal,
including on extensions with arbitrary decodable private slots. -/
theorem binary_too_small {A B E : Type} [Finite A] [Finite B] [Fintype E]
    {ρ : Law E} {proj : E → World Bool Bool}
    {Y : Finset Bool → Type} {code : (D : Finset Bool) → E → Y D}
    {f : Bool × Bool → A} {g : Bool × Bool → B}
    (small : Nat.card A ≤ 2 ∨ Nat.card B ≤ 2)
    (push : ρ.Push (law quarter rareCoin rareCoin) proj)
    (dec : Decodes (fun l => obs l ∘ proj) code)
    (same : ∀ u v, code Finset.univ u = code Finset.univ v ↔
      send f g (proj u) = send f g (proj v)) :
    hiddenCost quarter rareCoin rareCoin false false <
      worst ρ (fun l => obs l ∘ proj) code := by
  by_contra! h
  have k := (TwoReader.lower ρ dec).trans h
  rw [objective_eq_maxExcess,sharedCosts_eq push same] at k
  obtain ⟨a,b⟩ := three_each rare_range k
  omega

end Rati.Condensation.NoisyParity.Masks.Parallel

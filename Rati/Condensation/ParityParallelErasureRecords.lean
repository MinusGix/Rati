/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityParallelErasure
import Rati.Condensation.TwoReaderSaturation

/-!
# Every optimal erasure record, including the private slots
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Parallel
open Real Set Priority Priority.Diagonal Local TwoReader

variable {U V A B : Type} [Fintype U] [Fintype V] {p q r s t : ℝ}
  {μ : Law U} {ν : Law V} {n : Noise}
  {i : U} {j : V} {f : Bool × U → A} {g : Bool × V → B} {a : A} {b : B}
  [Finite A] [Finite B] {E : Type} [Fintype E] {ρ : Law E} {proj : E → World U V}
  {Y : Finset Bool → Type} {code : (D : Finset Bool) → E → Y D}

/-- Equality for arbitrary private records on a finite extension.
The joint residual binds, so neither private slot may contain
additional randomness even if both singleton prices have slack. -/
theorem erasure_records_iff (h : ErasureRange n μ ν i j) (push : ρ.Push (law n μ ν) proj)
    (dec : Decodes (fun l => obs l ∘ proj) code)
    (same : ∀ u v, code Finset.univ u = code Finset.univ v ↔
      send f g (proj u) = send f g (proj v)) :
    let x := Axis.ofMask μ
    let y := Axis.ofMask ν
    let t := hiddenCost n μ ν i j
    worst ρ (fun l => obs l ∘ proj) code = t ↔
      (FullAway f i ∧ FullAway g j ∧ charge n x y f ≤ t ∧ charge n y x g ≤ t) ∧
      ∀ l, Function.FactorsThrough (code {l}) (fun w => (code Finset.univ w,obs l (proj w))) := by
  intro x y t
  have e := sharedCosts_eq push same
  apply optimal_of_saturation dec
  · rw [objective_eq_maxExcess,e]
    exact (erasure_table_iff h).mp
  intro k
  constructor
  · rw [objective_eq_maxExcess,e]
    exact ((erasure_table_iff h).mpr k).antisymm (heavy_floor h)
  right
  change (sharedCosts ρ (fun l => obs l ∘ proj) (code Finset.univ)).2.2 = _
  rw [e]
  exact k.1.joint n μ ν k.2.1

/-- Both alphabets must have at least three labels. -/
theorem three_each [Nontrivial U] [Nontrivial V] (h : ErasureRange n μ ν i j)
    (ok : maxExcess (tableCosts n (Axis.ofMask μ) (Axis.ofMask ν) (send f g)) ≤
      hiddenCost n μ ν i j) :
    3 ≤ Nat.card A ∧ 3 ≤ Nat.card B := by
  let _ := Fintype.ofFinite A
  let _ := Fintype.ofFinite B
  have k := (erasure_table_iff h).mp ok
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  exact ⟨k.1.three,k.2.1.three⟩

end Rati.Condensation.NoisyParity.Masks.Parallel

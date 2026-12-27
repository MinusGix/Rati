/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ExactFull
import Rati.Condensation.ParityFinitePrice
import Rati.Condensation.ParityStrictPrice
import Rati.Condensation.ParityDistanceRegion

/-!
# All finite public experiments, classified by their decision order

The scale is per source pair. Only two comparisons are needed.
Does the bit dominate the target? Does the target also dominate
the bit? All constants are uniform over the two lengths and every
information-preserving refinement of the reports.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words
open Real Set TwoReader Masks Rati.Learning

open Experiment Law Law.Marginal

variable (p : Noise) {D : Type} [Fintype D] (K : Channel Order.State D ℝ)

open Classical in
/-- Multiply by the block length for total excess above n times the rate. -/
def priceScale (n r : ℕ) :=
  if K.decisions = (bitChannel p).decisions then Order.overhead n r
  else if (bitChannel p).BlackwellDominates K then modulus (r / (n : ℝ))
  else 1

/-- Even an observation outside the order interval has an exact
product code. Positive deficiency forces a positive per-pair increase. -/
theorem public_price :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n r : ℕ, 1 ≤ r → r ≤ n →
      ExactCode (square p) read K n r (binaryRate p.p + C * priceScale p K n r) ∧
      ∀ {F Y : Type} [Fintype F] {ν : Law F} {z : F → Fin n → Order.State}
        {y : Bool → F → Y} (h : ν.Push ((square p).iid n) z),
      (∀ i, Function.FactorsThrough (words n read i ∘ z) (y i)) →
      info ν y ≤ info ((square p).iid n) (words n read) →
      ∀ {v : ℝ}, ExactCodeOn h y K r v →
        binaryRate p.p + c * priceScale p K n r ≤ v := by
  classical
  by_cases e : K.decisions = (bitChannel p).decisions
  · simp only [priceScale,ite_eq_left e]
    obtain ⟨c,w,m,t⟩ := Order.bound_constant p
    obtain ⟨C,u,a⟩ := finite_price_of_bit p K (Channel.decisions_eq.mp e).2
    exact ⟨c,C,w,u,fun n r i j => ⟨a n r i j,fun _ f g => fun {_} l =>
      Order.finite_le_on p m t e l i j f g⟩⟩
  by_cases b : (bitChannel p).BlackwellDominates K
  · simp only [priceScale,ite_eq_right e,ite_eq_left b]
    obtain ⟨c,l,a⟩ := Latent.lower p e
    obtain ⟨C,u,t⟩ := Overlap.upper p K b e
    exact ⟨c,C,l,u,fun n r i j => ⟨t n r i j,fun _ f g => fun {_} w =>
      a.on p w i j f g⟩⟩
  simp only [priceScale,ite_eq_right e,ite_eq_right b,mul_one]
  obtain ⟨F,_,ν,_,t,_,_⟩ := (square p).realize_channel K
  have : Nonempty D := ν.nonempty.map t
  obtain ⟨c,l,a⟩ := Distance.controls p
  obtain ⟨C,u,t⟩ := product_ceiling read (square p) K (binaryRate p.p)
  have d : 0 < (bitChannel p).deficiency K :=
    Channel.deficiency_nonneg.lt_of_ne (Ne.symm (mt Channel.deficiency_zero.mp b))
  exact ⟨(bitChannel p).deficiency K ^ 2 / c,C,by positivity,u,fun n r i j =>
    ⟨t n r,fun _ f g => fun {_} w => a.exact_on p l w i j f g⟩⟩

theorem public_price_on :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n r : ℕ, 1 ≤ r → r ≤ n →
      ∀ {F Y : Type} [Fintype F] {ν : Law F} {z : F → Fin n → Order.State}
        {y : Bool → F → Y} (h : ν.Push ((square p).iid n) z),
      (∀ i, Function.FactorsThrough (words n read i ∘ z) (y i)) →
      info ν y ≤ info ((square p).iid n) (words n read) →
      ExactCodeOn h y K r (binaryRate p.p + C * priceScale p K n r) ∧
      ∀ {v : ℝ}, ExactCodeOn h y K r v →
        binaryRate p.p + c * priceScale p K n r ≤ v := by
  obtain ⟨c,C,l,u,a⟩ := public_price p K
  exact ⟨c,C,l,u,fun n r i j _ _ _ _ _ _ h f g =>
    ⟨(a n r i j).1.refine h f g,(a n r i j).2 h f g⟩⟩

theorem public_price_plain :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n r : ℕ, 1 ≤ r → r ≤ n →
      ExactCode (square p) read K n r (binaryRate p.p + C * priceScale p K n r) ∧
      ∀ {v : ℝ}, ExactCode (square p) read K n r v →
        binaryRate p.p + c * priceScale p K n r ≤ v := by
  obtain ⟨c,C,l,u,a⟩ := public_price p K
  refine ⟨c,C,l,u,fun n r i j => ⟨(a n r i j).1,fun {_} w => ?_⟩⟩
  let h := ((square p).iid n).push_id
  have f (i) : Function.FactorsThrough (words n read i ∘ id) (words n read i) := fun _ _ e => e
  exact (a n r i j).2 h f le_rfl (w.refine h f le_rfl)

end Rati.Condensation.NoisyParity.Words

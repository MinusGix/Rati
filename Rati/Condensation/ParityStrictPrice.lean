/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityOverlapPrice
import Rati.Condensation.ParityOrderSilence

/-!
# Price of any fixed strict readout, including silence

Here modulus(r/n) = (r/n) log(en/r). The constants may depend on
the readout. They work for all inspection sizes, all lengths and
all finite independent private masks.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words
open Real Set TwoReader Masks Rati.Learning

open Experiment Law Law.Marginal

variable (p : Noise) {D : Type} [Fintype D] (K : Channel Order.State D ℝ)

/-- For a fixed proper loss of information, the total additional
price is of order r log(en/r), including at order one. -/
theorem exact_strict_price (g : (bitChannel p).BlackwellDominates K)
    (e : K.decisions ≠ (bitChannel p).decisions) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n r : ℕ, 1 ≤ r → r ≤ n →
      ExactCode (square p) read K n r (binaryRate p.p + C * modulus (r / (n : ℝ))) ∧
      ∀ {v : ℝ}, ExactCode (square p) read K n r v →
        binaryRate p.p + c * modulus (r / (n : ℝ)) ≤ v := by
  obtain ⟨c,l,a⟩ := Latent.lower p e
  obtain ⟨C,u,b⟩ := Overlap.upper p K g e
  exact ⟨c,C,l,u,fun n r i j => ⟨b n r i j,fun t => a.plain p t i j⟩⟩

theorem exact_strict_price_on (g : (bitChannel p).BlackwellDominates K)
    (e : K.decisions ≠ (bitChannel p).decisions) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n r : ℕ, 1 ≤ r → r ≤ n →
      ∀ {F Y : Type} [Fintype F] {ν : Law F} {z : F → Fin n → Order.State}
        {y : Bool → F → Y} (h : ν.Push ((square p).iid n) z),
      (∀ i, Function.FactorsThrough (words n read i ∘ z) (y i)) →
      info ν y ≤ info ((square p).iid n) (words n read) →
      ExactCodeOn h y K r (binaryRate p.p + C * modulus (r / (n : ℝ))) ∧
      ∀ {v : ℝ}, ExactCodeOn h y K r v →
        binaryRate p.p + c * modulus (r / (n : ℝ)) ≤ v := by
  obtain ⟨c,l,a⟩ := Latent.lower p e
  obtain ⟨C,u,b⟩ := Overlap.upper p K g e
  exact ⟨c,C,l,u,fun n r i j _ _ _ _ _ _ h f s =>
    ⟨(b n r i j).refine h f s,fun t => a.on p t i j f s⟩⟩

theorem exact_masks_strict_price (g : (bitChannel p).BlackwellDominates K)
    (e : K.decisions ≠ (bitChannel p).decisions) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n r : ℕ, 1 ≤ r → r ≤ n →
      ∀ {U V : Type} [Fintype U] [Fintype V] (α : Law U) (β : Law V),
      ExactCodeOn (((square p).iid n).prod_fst (α.prod β))
        (masked (words n read)) K r (binaryRate p.p + C * modulus (r / (n : ℝ))) ∧
      ∀ {v : ℝ}, ExactCodeOn (((square p).iid n).prod_fst (α.prod β))
        (masked (words n read)) K r v →
        binaryRate p.p + c * modulus (r / (n : ℝ)) ≤ v := by
  obtain ⟨c,C,l,u,a⟩ := exact_strict_price_on p K g e
  exact ⟨c,C,l,u,fun n r i j _ _ _ _ α β => a n r i j
    (((square p).iid n).prod_fst (α.prod β)) (y := masked (words n read))
    (fun _ _ _ t => congrArg Prod.fst t) (info_masked _ _ _ _).le⟩

/-- Any assignment on any r source positions leaves the law of
the entire message unchanged. -/
theorem Order.silent_price :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n r : ℕ, 1 ≤ r → r ≤ n →
      Order.SilentCode p n r (binaryRate p.p + C * modulus (r / (n : ℝ))) ∧
      ∀ {v : ℝ}, Order.SilentCode p n r v →
        binaryRate p.p + c * modulus (r / (n : ℝ)) ≤ v := by
  have e : (blank Order.State).decisions ≠ (bitChannel p).decisions := by
    intro h
    exact (Order.blank_spec p).2.ne' ((Order.blank_spec p).1.symm.trans
      ((Order.channelDefect_spec p _).2.mpr h))
  simpa only [Order.silent_iff] using exact_strict_price p _ (dominates_blank _) e

end Rati.Condensation.NoisyParity.Words

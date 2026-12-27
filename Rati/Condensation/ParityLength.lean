/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityRigidityCost
import Rati.Condensation.ParityLogCode

/-!
# The unrestricted order of the finite price

The lower constant depends only on the noise. Requiring every
singleton experiment to give a fixed readout of the bit still
permits the same order of overhead.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words
open Real Set TwoReader Masks Rati.Learning

open Experiment Law.Shell

variable (p : Noise) {D : Type} [Fintype D] (K : Channel (Bool × Bool) D ℝ)

/-- Even the unrestricted minimum pays logarithmic overhead. One
can also require simultaneous exact observations of the chosen channel.
Both conclusions hold on every information-preserving refinement. -/
theorem singleton_price (a : (bitChannel p).BlackwellDominates K) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 0 < n →
      ∀ {F Y : Type} [Fintype F] {ν : Law F} {z : F → Fin n → Bool × Bool}
        {y : Bool → F → Y} (h : ν.Push ((square p).iid n) z),
      (∀ i, Function.FactorsThrough (words n read i ∘ z) (y i)) →
      info ν y ≤ info ((square p).iid n) (words n read) →
      n * binaryRate p.p + c * logSize n ≤ ν.bestExcess y ∧
      ExactCodeOn h y K 1 (binaryRate p.p + C * (logSize n / n)) := by
  obtain ⟨c,b,l⟩ := Rigidity.universal_log p
  obtain ⟨C,d,r⟩ := log_of_bit p K a
  refine ⟨c,C,b,d,fun n t _ _ _ ν z y h f g => ⟨?_,(r n t).refine h f g⟩⟩
  obtain ⟨G,i,ρ,u,S,s,_,w,_,e⟩ := TwoReader.minimum ν y
  rw [← e,raw_worst]
  exact l t (w.comp h) (fun j _ _ v => f j v) ((info_pull w _).trans_le g) s

/-- Total excess, uniformly in the law and alphabet of each refinement. -/
theorem refined_length :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 0 < n →
      ∀ {F Y : Type} [Fintype F] {ν : Law F} {z : F → Fin n → Bool × Bool}
        {y : Bool → F → Y}, ν.Push ((square p).iid n) z →
      (∀ i, Function.FactorsThrough (words n read i ∘ z) (y i)) →
      info ν y ≤ info ((square p).iid n) (words n read) →
      ν.bestExcess y - n * binaryRate p.p ∈ Icc (c * logSize n) (C * logSize n) := by
  obtain ⟨c,C,b,d,l⟩ := singleton_price p (bitChannel p) (Channel.BlackwellDominates.refl _)
  refine ⟨c,C,b,d,fun n t _ _ _ ν z y h f g => ?_⟩
  obtain ⟨j,e⟩ := l n t h f g
  refine ⟨le_sub_iff_add_le'.mpr j,sub_le_iff_le_add'.mpr (e.best_bound.trans_eq ?_)⟩
  rw [mul_add,mul_left_comm (n:ℝ) C,mul_div_cancel₀ _ (Nat.cast_pos.mpr t).ne']

theorem block_length :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 0 < n →
      blockValue (square p) read n - n * binaryRate p.p ∈
        Icc (c * (1 + log n)) (C * (1 + log n)) := by
  obtain ⟨c,C,b,d,l⟩ := refined_length p
  exact ⟨c,C,b,d,fun n t => l n t (y := words n read)
    ((square p).iid n).push_id (fun _ _ _ e => e) le_rfl⟩

theorem masked_length :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 0 < n →
      ∀ {U V : Type} [Fintype U] [Fintype V] (α : Law U) (β : Law V),
      (((square p).iid n).prod (α.prod β)).bestExcess (masked (words n read)) -
        n * binaryRate p.p ∈ Icc (c * (1 + log n)) (C * (1 + log n)) := by
  obtain ⟨c,C,b,d,l⟩ := refined_length p
  exact ⟨c,C,b,d,fun n t _ _ _ _ α β => l n t (y := masked (words n read))
    (((square p).iid n).prod_fst (α.prod β)) (fun _ _ _ e => congrArg Prod.fst e)
    (info_masked _ _ _ _).le⟩

end Rati.Condensation.NoisyParity.Words

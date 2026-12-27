/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityDistanceLetters
import Rati.Condensation.ExactRefinement

/-!
# A quantitative obstruction at every length and every tolerance

The directed error from the bit cannot exceed the requested
simulation error by more than a constant times the square root of
the additional price per pair. Only one direction is required.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Distance
open Real Set TwoReader Masks Rati.Learning Law Law.Local Words.Order Rigidity

open Experiment

variable (p : Noise) {D F S Y : Type} [Fintype F] [Fintype D]
    {ν : Law F} {n r : ℕ} {C ε v : ℝ} {K : Channel State D ℝ}
    {z : F → Fin n → State} {s : F → S} {x : F → State} {y : Bool → F → Y}

theorem single_le_price (h : ν.Push (square p) x) (s : F → S) :
    single p ν x s ≤ Experiment.price read h s - binaryRate p.p := by
  let r := fun i => read i ∘ x
  have l : help ν r s false ≤ tension ν r s := (le_max_left _ _).trans (le_max_left _ _)
  have b : help ν r s true ≤ tension ν r s := (le_max_right _ _).trans (le_max_left _ _)
  have j : residualInfo ν r s ≤ tension ν r s := le_max_right _ _
  rw [help_square h] at l b
  rw [residualInfo,show reports r = x from rfl] at j
  rw [Order.single,← exposed_eq,exposed,show ν.p.expect (penalty p ∘ x) =
    (square p).p.expect (penalty p) from h.expect _]
  have a := mul_le_mul_of_nonneg_left (add_le_add l b) (sub_nonneg.mpr (price_mem p).2.le)
  have m := mul_le_mul_of_nonneg_left j (coeff_pos p).le
  unfold r at a m
  linarith only [a,m,tension_le_price read h s]

variable [Nonempty D]

theorem Controls.region (a : Controls p C) (u : 0 < C)
    (b : Region (square p) read K v ε) :
    (max ((bitChannel p).deficiency K - ε) 0)^2 ≤ C * (v - binaryRate p.p) := by
  obtain ⟨G,T,i,j,ρ,w,t,h,c,f⟩ := b
  have : Nonempty T := ρ.nonempty.map t
  refine le_trans ?_ ((a (h.observe t)).1.trans (mul_le_mul_of_nonneg_left ?_ u.le))
  · refine pow_le_pow_left₀ (le_max_right _ _)
      (max_le (sub_le_iff_le_add.mpr ?_) Channel.deficiency_nonneg) _
    exact (Channel.deficiency_triangle _ _ _).trans
      (add_le_add le_rfl (Channel.simulates_iff_deficiency.mp f))
  rw [channelDefect_observe]
  exact (single_le_price p h t).trans (sub_le_sub c le_rfl)

theorem Controls.code [NeZero n] (a : Controls p C) (u : 0 < C) {η : ℝ}
    (b : Code (square p) read K n v ε η) :
    (max ((bitChannel p).deficiency K - ε) 0)^2 ≤ C * (v - binaryRate p.p) :=
  a.region p u b.region

theorem Controls.code_on [NeZero n] (a : Controls p C) (u : 0 < C) {η : ℝ}
    {h : ν.Push ((square p).iid n) z}
    (b : CodeOn h y K v ε η)
    (f : ∀ i, Function.FactorsThrough (words n read i ∘ z) (y i))
    (g : info ν y ≤ info ((square p).iid n) (words n read)) :
    (max ((bitChannel p).deficiency K - ε) 0)^2 ≤ C * (v - binaryRate p.p) := by
  refine a.region p u (b.region f g (stateGain_zero h f ?_))
  exact fun _ _ w => funext fun i => Prod.ext (congrFun (congrArg Prod.fst w) i)
    (congrFun (congrArg Prod.snd w) i)

theorem Controls.exact_on (a : Controls p C) (u : 0 < C) {h : ν.Push ((square p).iid n) z}
    (b : ExactCodeOn h y K r v) (l : 1 ≤ r) (m : r ≤ n)
    (f : ∀ i, Function.FactorsThrough (words n read i ∘ z) (y i))
    (g : info ν y ≤ info ((square p).iid n) (words n read)) :
    binaryRate p.p + (bitChannel p).deficiency K ^ 2 / C ≤ v := by
  have : NeZero n := ⟨by omega⟩
  have k := a.code_on p u (b.sampled l) f g
  rw [sub_zero,max_eq_left Channel.deficiency_nonneg] at k
  rw [add_comm,← le_sub_iff_add_le,div_le_iff₀' u]
  exact k

end Rati.Condensation.NoisyParity.Words.Distance

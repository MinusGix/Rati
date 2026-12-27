/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.BlockMeans
import Rati.Condensation.BitRepeatValue

/-!
# A repeatable law supplies compatible profiles at every root

On the interior nodes these are strictly positive laws on the
same alphabet. The full complex profiles admit joint comparisons.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Consensus
open Finset Function

open Polynomial BitPoly Rati.Learning
variable {D : Type} [Fintype D] {Q : ℤ[X]} {p : ℝ} {κ : Law D}

structure Profiles (h : Bias Q p) (κ : Law D) where
  law : Interior Q → Law D
  q : Node Q → D → ℂ
  main : ∀ d, q h.main d = κ.p d
  inside : ∀ i : Interior Q, ∀ d, q i.val d = (law i).p d
  comparison : Comparable (point Q) q

theorem aeval_real (x : ℝ) (P : ℤ[X]) :
    aeval (x : ℂ) P = ↑(aeval x P) :=
  aeval_algHom_apply (Complex.ofRealHom.toIntAlgHom) x P

theorem interior_root (i : Interior Q) : aeval (point Q i.val).re Q = 0 := by
  apply Complex.ofReal_injective
  rw [← aeval_real,i.property.1,node_root,Complex.ofReal_zero]

theorem Bias.profiles (h : Bias Q p) (b : ∀ d, RepeatValue Q p (κ.p d)) :
    Nonempty (Profiles h κ) := by
  choose P e c using fun d => (b d).2
  let f (i : Interior Q) (d : D) := aeval (point Q i.val).re (P d)
  have m (i : Interior Q) : ∑ d, f i d = 1 := by
    apply sub_eq_zero.mp
    unfold f
    rw [← map_sum,← map_one (aeval (R := ℤ) (point Q i.val).re),← map_sub]
    exact transfer_zero h.irred h.root (by rw [map_sub,map_one,map_sum]; simp only [e,
      κ.p.sum_eq_one,sub_self]) (interior_root i)
  have g (i : Interior Q) (d : D) : 0 < f i d := by
    obtain ⟨H,y,w⟩ := (b d).1
    have a : H ≠ 0 := fun z => (κ.pos d).ne' (by rw [z,map_zero] at y; exact y.symm)
    have l := transfer_zero h.irred h.root (H := P d - H)
      (by rw [map_sub,e,y,sub_self]) (interior_root i)
    rw [map_sub,sub_eq_zero] at l
    unfold f
    rw [l]
    exact w a _ i.property.2 (interior_root i)
  let v (i : Interior Q) : Law D := ⟨⟨f i,fun d => (g i d).le,m i⟩,g i⟩
  refine ⟨⟨v,_,fun d => ?_,fun i d => ?_,
    comparable_of_diagonal h.irred h.root node_root c⟩⟩
  · rw [Bias.main_point,aeval_real,e]
  · change aeval (point Q i.val) (P d) = ↑(aeval (point Q i.val).re (P d))
    rw [← aeval_real,i.property.1]

end Rati.Condensation.Law.Marginal.Consensus

/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.SpectrumWords

/-!
# A finite experiment distinguishing all profiles

One coordinate distinguishes each pair. Products of the affine
tests give an exact dual using only finitely many label draws.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Arithmetic
open Finset Function Rati.Learning

open Consensus
namespace Spectrum
variable {D K : Type} [Fintype D] {κ : Law D} (P : Spectrum κ K)

private theorem pair (k l : K) :
    ∃ f : D → ℂ, ∑ d, P.q k d * f d = 1 ∧ (k ≠ l → ∑ d, P.q l d * f d = 0) := by
  classical
  by_cases t : k = l
  · exact ⟨fun _ => 1,by simp [P.total],fun u => (u t).elim⟩
  obtain ⟨a,y⟩ := not_forall.mp (mt funext (P.inj.ne t))
  let f (d : D) := ((if d = a then 1 else 0) - P.q l a) / (P.q k a - P.q l a)
  have r (i : K) : ∑ d, P.q i d * f d =
      (P.q i a - P.q l a) / (P.q k a - P.q l a) := by
    simp only [f,← mul_div_assoc,← sum_div,mul_sub,sum_sub_distrib,mul_ite,mul_one,mul_zero,
      sum_ite_eq',mem_univ,ite_true,← sum_mul,P.total,one_mul]
  exact ⟨f,by rw [r,div_self (sub_ne_zero.mpr y)],fun _ => by rw [r,sub_self,zero_div]⟩

theorem tests [Finite K] [DecidableEq K] :
    ∃ (n : ℕ) (f : (Fin n → D) → K → ℂ), ∀ k j, P.avg k (fun x => f x j) = hit k j := by
  let _ := Fintype.ofFinite K
  let e := (Fintype.equivFin K).symm
  choose g u v using P.pair
  refine ⟨Fintype.card K,fun x j => ∏ i, g j (e i) (x i),fun k j => ?_⟩
  rw [P.avg_factor k (fun i => g j (e i)),hit]
  split
  next t =>
    subst k
    exact prod_eq_one fun i _ => u j (e i)
  next t =>
    obtain ⟨i,rfl⟩ := e.surjective k
    exact prod_eq_zero (mem_univ i) (v _ _ (Ne.symm t))

end Spectrum

end Rati.Condensation.Law.Marginal.Arithmetic

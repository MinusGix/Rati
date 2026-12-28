/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ComplexAction
import Rati.Condensation.ComparisonRank

/-!
# Independence of images of a lattice basis
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Arithmetic
open Finset Function Rati.Learning

variable {J : Type} {b : J → ℝ}

/-- Independence after evaluating on all automorphisms. Normalize
one term in a putative dependency. Its difference with any conjugate
then has smaller support, so its coefficients must all be rational. -/
theorem orbit_independent (h : LinearIndependent ℤ b) :
    LinearIndependent ℂ (fun j i => act i (b j)) := by
  classical
  have q := (LinearIndependent.iff_fractionRing ℤ ℚ).mp h
  apply linearIndependent_iff'.mpr
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro c u k hk
    by_contra v
    let d : J → ℂ := fun j => c j / c k
    have t (i : Aut) : ∑ j ∈ s, d j * act i (b j) = 0 := by
      have e : ∑ j ∈ s, c j * act i (b j) = 0 := by
        simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using congrFun u i
      simp only [d,div_mul_eq_mul_div,← sum_div,e,zero_div]
    have z (i : Aut) {j : J} (m : j ∈ s) : i (d j) = d j := by
      by_cases a : j = k
      · simp [a,d,v]
      apply sub_eq_zero.mp
      apply ih (s.erase k) (erase_ssubset hk) (fun l => i (d l) - d l) _ j (mem_erase.mpr ⟨a,m⟩)
      ext1 w
      have g := congrArg i (t (w.trans i.symm))
      simp only [map_sum,map_mul,act_apply,RingEquiv.trans_apply,RingEquiv.apply_symm_apply,
        map_zero] at g
      rw [Finset.sum_apply,sum_erase_eq_sub hk]
      have w' := t w
      simp only [act_apply] at w'
      simp only [Pi.smul_apply,smul_eq_mul,Pi.zero_apply,sub_mul,sum_sub_distrib,act_apply,g,w']
      simp [d,v]
    have a (j : J) : ∃ r : ℚ, j ∈ s → d j = r := by
      by_cases m : j ∈ s
      · obtain ⟨r,l⟩ := fixed_rational (fun i => z i m)
        exact ⟨r, fun _ => l⟩
      exact ⟨0,fun n => (m n).elim⟩
    choose r l using a
    have e : ∑ j ∈ s, r j • b j = 0 := by
      apply Complex.ofReal_injective
      rw [Complex.ofReal_sum,Complex.ofReal_zero,← t (RingEquiv.refl ℂ)]
      exact sum_congr rfl fun j m => by simp [Rat.smul_def,l j m]
    have w := linearIndependent_iff'.mp q s r e k hk
    simpa [d,v,w] using l k hk

end Rati.Condensation.Law.Marginal.Arithmetic

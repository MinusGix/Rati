/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ContactOrder
import Rati.Condensation.ScoreContact

/-!
# An integer polynomial criterion for signed isolation

No mixing condition on the input is needed. One polynomial
with the required contact replaces the search over word lengths
and signed conditional tables.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Arithmetic
open Finset Function Rati.Learning

open MvPolynomial
variable {E : Type} [Fintype E] {σ : Law E} {r : ℕ} {x : ℝ}

theorem signed_contact_iff :
    Signed σ r x ↔ ∃ P, Jet.Contact σ.p.prob (r+1) x P := by
  refine ⟨fun ⟨_,_,a⟩ => Jet.score_contact a,?_⟩
  rintro ⟨P,v⟩
  rcases subsingleton_or_nontrivial E with a|a
  · let z : E → ℤ := fun _ => 1
    have h : σ.p.prob = Int.castRingHom ℝ ∘ z := by
      funext e
      let _ : Unique E := ⟨⟨e⟩,fun _ => Subsingleton.elim _ _⟩
      simpa [Fintype.sum_unique,z,show (default : E) = e from Subsingleton.elim _ _]
        using σ.p.sum_eq_one
    have b : (Int.castRingHom ℝ) (MvPolynomial.eval z P) = x := by
      rw [map_eval,← h]
      exact v.value
    rw [← b]
    exact ⟨0,_,Realizes.const σ 0 r _⟩
  obtain ⟨m,n,b,h⟩ := Jet.vanish_score (σ := σ) (r := r+1)
    (P := MvPolynomial.map (Int.castRingHom ℝ) P - C x) v
  refine ⟨n,fun w => Jet.evaluate b w P,?_⟩
  simpa only [Realizes,map_sub,Jet.evaluate_map,Jet.evaluate_C,Int.coe_castRingHom] using h

end Rati.Condensation.Law.Marginal.Arithmetic

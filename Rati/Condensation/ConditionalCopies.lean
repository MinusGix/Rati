/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.HiddenPosition
import Rati.Condensation.MixtureEntropy

/-!
# Drawing a list independently conditional on one public signal
-/

noncomputable section
namespace Rati.Condensation.Law
open Real Set Rati.Learning

variable {K F E B D : Type} [Fintype K] [Fintype F] {A : K → Type} [∀ k, Fintype (A k)]
    (w : Law K) (σ : ∀ k, Law (A k))

theorem compound_given_pair (x : (Σ k, A k) → E) (q : (Σ k, A k) → B) :
    (w.compound σ).given x (fun a => (q a,a.1)) =
      w.p.expect (fun k => (σ k).given (fun v => x ⟨k,v⟩) (fun v => q ⟨k,v⟩)) := by
  let ρ := w.compound σ
  have e : ρ.given x (fun a => (q a,a.1)) =
      ρ.given (fun a => (x a,q a)) Sigma.fst - ρ.given q Sigma.fst := by
    rw [given,given,given,ρ.H_congr (g := fun a => ((x a,q a),a.1))
      (by simp [and_assoc])]
    ring
  rw [e,compound_given,compound_given,← ProbDist.expect_sub]
  rfl

variable (ν : Law F) (t : F → D)

/-- The full list has m times the conditional entropy. For each
member, all the list's signals together convey exactly what its
own signal and the public tag convey. -/
theorem conditional_copies (m : ℕ) [NeZero m] :
    ∃ (L : Type) (_ : Fintype L) (ρ : Law L) (y : L → Fin m → F) (r : L → D),
      (∀ j, ρ.Push ν (fun a => y a j)) ∧
      (∀ a j, t (y a j) = r a) ∧
      (∀ {X : Type} (x : F → X), ρ.given (word m x ∘ y) r = m * ν.given x t) ∧
      ∀ {X B : Type} (x : F → X) (s : F → B) (j : Fin m),
        ρ.given (fun a => x (y a j)) (fun a => (word m s (y a),r a)) =
          ν.given x (fun a => (s a,t a)) := by
  obtain ⟨I,_,v,M,_,α,f,h,a,g⟩ := ν.decompose t
  let L := Σ i, Fin m → M i
  let ρ := v.compound (fun i => (α i).iid m)
  let y := fun (z : L) (j : Fin m) => f ⟨z.1,z.2 j⟩
  let r := fun z => t (y z 0)
  have k (z u : L) : r z = r u ↔ z.1 = u.1 := a _ _
  refine ⟨L,inferInstance,ρ,y,r,?_,?_,?_,?_⟩
  · intro j b
    rw [← h b,compound_mass,compound_mass]
    exact v.p.expect_congr fun i =>
      ((α i).iid_at m j).mass (fun u => f ⟨i,u⟩) b
  · exact fun z j => (a _ _).mpr rfl
  · intro X x
    rw [ρ.given_congr _ k,compound_given,g,← ProbDist.expect_const_mul]
    exact v.p.expect_congr fun i => (α i).iid_H m (fun u => x (f ⟨i,u⟩))
  intro X B x s j
  have eq : (v.compound α).given (x ∘ f) (fun z => (s (f z),z.1)) =
      ν.given x (fun z => (s z,t z)) := by
    rw [← h.given]
    exact (v.compound α).given_congr _ (by simp [a])
  rw [← eq,ρ.given_congr _ (t := fun z => (word m s (y z),z.1)) (by simp [k]),
    compound_given_pair,compound_given_pair]
  exact v.p.expect_congr fun i => (α i).iid_given_at (fun u => x (f ⟨i,u⟩))
    (fun u => s (f ⟨i,u⟩)) j

end Rati.Condensation.Law

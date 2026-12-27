/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.SampledExperiment
import Rati.Condensation.MomentPosterior
import Rati.Condensation.TaggedSignals

/-!
# Averaging posterior tests at a random position
-/

noncomputable section
namespace Rati.Condensation.Law
open Real Set Rati.Learning

variable {E F S I : Type} [Fintype F] [Fintype I] {n : ℕ}

theorem indexed_posterior (ν : Law F) (w : Law I) (z : I → F → E) (s : I → F → S)
    (i : I) (u : S) :
    (ν.prod w).posterior (fun a => z a.2 a.1) (fun a => (s a.2 a.1,a.2)) (u,i) =
      ν.posterior (z i) (s i) u := by
  classical
  funext x
  have m : (ν.prod w).mass (fun a => (s a.2 a.1,a.2)) (u,i) = ν.mass (s i) u * w.p i := by
    rw [mass,Fintype.sum_prod_type,mass,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro v _
    rw [Finset.sum_eq_single i]
    · simp [prod_apply,ite_mul]
    · intro j _ h
      simp [h]
    simp
  have t : (ν.prod w).mass (fun a => (z a.2 a.1,s a.2 a.1,a.2)) (x,u,i) =
      ν.mass (fun a => (z i a,s i a)) (x,u) * w.p i := by
    rw [mass,Fintype.sum_prod_type,mass,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro v _
    rw [Finset.sum_eq_single i]
    · simp [prod_apply,ite_mul]
    · intro j _ h
      simp [h]
    simp
  rw [posterior,posterior,t,m,mul_div_mul_right _ _ (w.pos i).ne']

theorem indexed_average [NeZero n] (ν : Law F) (z : F → Fin n → E) (s : Fin n → F → S)
    (f : (E → ℝ) → ℝ) :
    let ρ := ν.prod (position n)
    let p := fun w : F × Fin n => z w.1 w.2
    let b := fun w : F × Fin n => (s w.2 w.1,w.2)
    n * ρ.p.expect (fun w => f (ρ.posterior p b (b w))) =
      ∑ i, ν.p.expect (fun v => f (ν.posterior (Local.fresh z i) (s i) (s i v))) := by
  intro ρ p b
  have e (w : F × Fin n) : ρ.posterior p b (b w) =
      ν.posterior (Local.fresh z w.2) (s w.2) (s w.2 w.1) :=
    indexed_posterior ν (position n) (Local.fresh z) s w.2 _
  simp only [e]
  rw [ν.sum_expect]
  exact TwoReader.sampled_expect ν (fun v i =>
    f (ν.posterior (Local.fresh z i) (s i) (s i v)))

end Rati.Condensation.Law

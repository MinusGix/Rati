/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.MomentPosterior
import Rati.Condensation.MomentSurprise

/-!
# Comparing a conditional word to independent copies

After observing a message, sample n conditionally independent words
and take one coordinate from each. This realizes the product of the
one-letter posteriors, even if some cells are now impossible.
-/

noncomputable section
namespace Rati.Condensation.Law.Local
open Real Set Function Rati.Learning

open Marginal

variable {E F S T G : Type} [Fintype E] [Fintype F] [Fintype G] {n r k : ℕ}
    {ν : Law F} {z : F → Fin n → E} {s : F → S} {t : F → T}
    {ρ : Law G} {v : F} {u ε : ℝ}

omit [Fintype E] in
private theorem copies_view (ρ : Law G) (y : G → Fin n → E) {j : Fin k → Fin n}
    (l : Injective j) (a : Fin k → E) :
    (ρ.iid n).mass (fun w i => y (w (j i)) (j i)) a =
      ∏ i, ρ.mass (fresh y (j i)) (a i) := by
  classical
  have d := product_view (fun _ => ρ) l
    (fun i b => if y b (j i) = a i then (1:ℝ) else 0)
  simpa [tensor_const,ProbDist.expect,mass,fresh,Fintype.prod_boole,mul_ite,funext_iff] using! d

theorem Independent.copies (a : Independent ν z s r) (v : F) :
    ∃ (G : Type) (_ : Fintype G) (ρ : Law G) (y : G → Fin n → E),
      (∀ i, ρ.mass (fresh y i) = post ν z s v i) ∧
      Agree r (ν.posterior z s (s v)) ((ρ.iid n).mass (fun w i => y (w i) i)) := by
  obtain ⟨G,m,ρ,g,_,d⟩ := ν.slice_at s v
  let y := z ∘ g
  have h (i) : ρ.mass (fresh y i) = post ν z s v i := (d (fresh z i)).symm
  refine ⟨G,m,ρ,y,h,fun A l f b => ?_⟩
  obtain ⟨j,e,_,u,rfl⟩ := b.enumerate
  let w := fun (x : Fin n → G) i => y (x i) i
  have q : ρ.mass (view j ∘ y) = (ρ.iid n).mass (view j ∘ w) := by
    have t := a.product_tuple e l v
    rw [d] at t
    funext x
    exact (congrFun t x).trans ((Finset.prod_congr rfl fun i _ => congrFun (h (j i)).symm _).trans
      (copies_view ρ y e x).symm)
  have r (X : Type) [Fintype X] (σ : Law X) (k : X → Fin n → E) :
      (∑ x, σ.mass k x * (u ∘ view j) x) = ∑ x, σ.mass (view j ∘ k) x * u x := by
    rw [σ.group_on k Finset.univ (fun _ => Finset.mem_univ _),
      σ.group_on (view j ∘ k) Finset.univ (fun _ => Finset.mem_univ _)]
    rfl
  rw [d]
  exact (r G ρ y).trans (by rw [q]; exact (r _ (ρ.iid n) w).symm)

omit [Fintype E] in
theorem refine_cap (ν : Law F) (x : F → E) (s : F → S) (t : F → T) (v : F) (a : E) :
    ν.posterior t s (s v) (t v) * ν.posterior x (fun w => (t w,s w)) (t v,s v) a ≤
      ν.posterior x s (s v) a := by
  let u := fun w => (t w,s w)
  change ν.mass u (u v) / ν.mass s (s v) *
    (ν.mass (fun w => (x w,u w)) (a,u v) / ν.mass u (u v)) ≤ _
  rw [mul_comm,div_mul_div_cancel₀ (ν.mass_pos u v).ne']
  apply div_le_div_of_nonneg_right _ (ν.mass_nonneg _ _)
  apply Finset.sum_le_sum
  intro i _
  split
  · next e =>
    have l : (x i,s i) = (a,s v) := congrArg (fun z : E × T × S => (z.1,z.2.2)) e
    rw [ite_eq_left l]
  split <;> simp [ν.p.nonneg]

end Rati.Condensation.Law.Local

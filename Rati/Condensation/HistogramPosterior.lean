/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.WordOrbit
import Rati.Condensation.WordLayout
import Rati.Condensation.AgreementEntropy

/-!
# One position given the histogram and a coarsened word

After the histogram and the local coarsening are known, revealing
the entire coarsened word saves no further conditional entropy at
this position. Without a coarsening the posterior is empirical.
-/

noncomputable section
namespace Rati.Condensation.Law
open Real Set Rati.Learning

variable {F E D : Type} [Fintype F] {n : ℕ}
    (ν : Law F) (z : F → E) (t : F → D) (i : Fin n)

theorem iid_perm (g : Shuffle n) :
    (ν.iid n).Push (ν.iid n) (fun w => w ∘ g) :=
  (ν.iid n).push_equiv (g.symm.arrowCongr (Equiv.refl F))
    fun w => (Equiv.prod_comp g (ν.p.prob ∘ w)).symm

omit [Fintype F] in
theorem perm_fix {u v : Fin n → F} (h : counts n u = counts n v) {t : F → D}
    (a : t (u i) = t (v i)) :
    ∃ g : Shuffle n, g i = i ∧ word n t v ∘ g = word n t u := by
  obtain ⟨g,rfl⟩ := perm_of_counts h
  let r := Equiv.swap (g i) i
  refine ⟨r * g,by simp [r],?_⟩
  funext j
  change t (v (r (g j))) = t (v (g j))
  by_cases p : g j = g i
  · rw [p,Equiv.swap_apply_left]
    exact a.symm
  by_cases q : g j = i
  · rw [q,Equiv.swap_apply_right]
    exact a
  rw [Equiv.swap_apply_of_ne_of_ne p q]

theorem Push.mass_iff {A : Type} [Fintype A] {μ : Law A} {p : A → A}
    (a : μ.Push μ p) {s : A → E} {u v : E} (h : ∀ w, s (p w) = u ↔ s w = v) :
    μ.mass s u = μ.mass s v := by
  rw [← a.mass s u]
  apply Finset.sum_congr rfl
  intro w _
  by_cases e : s w = v
  · exact (ite_eq_left ((h w).mpr e)).trans (ite_eq_left e).symm
  exact (ite_eq_right (mt (h w).mp e)).trans (ite_eq_right e).symm

theorem Push.posterior_of_symmetry {A : Type} [Fintype A] {μ : Law A} {p : A → A}
    (a : μ.Push μ p) {s : A → D} {x : A → E} {u v : D}
    (h : ∀ w, s (p w) = u ↔ s w = v) (e : ∀ w, x (p w) = x w) (b : E) :
    μ.posterior x s u b = μ.posterior x s v b := by
  unfold posterior
  refine congrArg₂ (· / ·) (a.mass_iff ?_) (a.mass_iff h)
  intro w
  simp only [Prod.mk.injEq,h,e]

theorem given_coarse_counts :
    (ν.iid n).given (fun w => z (w i)) (fun w => (word n t w,counts n w)) =
      (ν.iid n).given (fun w => z (w i)) (fun w => (t (w i),counts n w)) := by
  let g := fun w => (word n t w,counts n w)
  let f := fun w => (t (w i),counts n w)
  have l : Function.FactorsThrough f g :=
    fun _ _ h => Prod.ext (congrFun (Prod.mk.inj h).1 i) (Prod.mk.inj h).2
  refine (ν.iid n).given_eq_of_read (fun w => z (w i)) l ?_
  intro b u v h
  have p : t (u i) = t (v i) := (Prod.mk.inj h).1
  have q : counts n u = counts n v := (Prod.mk.inj h).2
  obtain ⟨a,k,r⟩ := perm_fix i q p
  refine (ν.iid_perm a).posterior_of_symmetry (s := g) (x := fun w => z (w i))
    ?_ (fun w => by simp [k]) b
  intro w
  have d : word n t (w ∘ a) = word n t u ↔ word n t w = word n t v := by
    rw [← r]
    change word n t w ∘ a = word n t v ∘ a ↔ _
    exact Function.Injective.eq_iff a.surjective.injective_comp_right
  simp only [g,Prod.mk.injEq,d,counts_perm,q]

open Classical in
theorem posterior_counts (w : Fin n → F) (a : E) :
    n * (ν.iid n).posterior (fun u => z (u i)) (counts n) (counts n w) a =
      ∑ j, if z (w j) = a then (1:ℝ) else 0 := by
  let g := fun j u => (z (u j),counts n u)
  let f := fun u : F => if z u = a then (1:ℝ) else 0
  let ρ := ν.iid n
  let c := counts n w
  have e (j) : ρ.mass (g j) (a,c) = ρ.mass (g i) (a,c) := by
    rw [← (ν.iid_perm (Equiv.swap i j)).mass]
    have h : g j ∘ (fun v => v ∘ Equiv.swap i j) = g i := by funext; simp [g,counts_perm]
    rw [h]
  apply mul_left_cancel₀ (ρ.mass_pos (counts n) w).ne'
  rw [mul_left_comm,posterior_weight]
  change n * ρ.mass (g i) (a,c) = ρ.mass (counts n) c * ∑ j, f (w j)
  rw [show (n:ℝ) * ρ.mass (g i) (a,c) = ∑ j, ρ.mass (g j) (a,c) by simp only [e,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]]
  unfold mass
  rw [Finset.sum_comm,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro u _
  by_cases b : counts n u = c
  · obtain ⟨d,t'⟩ := perm_of_counts b
    have k : (∑ j, f (u j)) = ∑ j, f (w j) := t' ▸ Equiv.sum_comp d (f ∘ w)
    rw [ite_eq_left b,← k,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    by_cases l : z (u j) = a <;> simp [g,f,l,b]
  simp [g,b]

end Rati.Condensation.Law

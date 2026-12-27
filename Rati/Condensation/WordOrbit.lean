/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.WordCover
import Rati.Condensation.ConditionalSlice

/-!
# The orbit of a word of fixed type

A uniform permutation of any representative has exactly the
conditional law given its histogram. Every marginal obtained by
reading the same function at every position is flat on its support.
-/

noncomputable section
namespace Rati.Condensation.Law
open Real Set Rati.Learning

variable {F A U : Type} [Fintype F] [Fintype A] {n : ℕ}
    {μ : Law F} {ν : Law A} {e : A → Fin n → F}

abbrev Shuffle (n : ℕ) := Equiv.Perm (Fin n)

def shuffles (n : ℕ) : Law (Shuffle n) where
  p := ProbDist.uniform
  pos σ := by rw [ProbDist.uniform_apply]; positivity

omit [Fintype F] in
theorem perm_of_counts {u v : Fin n → F} (h : counts n u = counts n v) :
    ∃ σ : Shuffle n, u = v ∘ σ := by
  classical
  let g (i : F) := Fintype.equivOfCardEq
    (show Fintype.card {j // u j = i} = Fintype.card {j // v j = i} from by
      rw [Fintype.card_subtype,Fintype.card_subtype]
      exact congrArg Fin.val (congrFun h i))
  exact ⟨Equiv.ofFiberEquiv g,funext fun i => (Equiv.ofFiberEquiv_map g i).symm⟩

omit [Fintype F] in
theorem counts_perm (v : Fin n → F) (σ : Shuffle n) :
    counts n (v ∘ σ) = counts n v := by
  classical
  funext a
  apply Fin.ext
  let g := σ.subtypeEquiv (p := fun i => v (σ i) = a) (q := fun i => v i = a) (fun _ => Iff.rfl)
  have u := Fintype.card_congr g
  rw [Fintype.card_subtype,Fintype.card_subtype] at u
  exact u

private theorem select_eq {a b : Prop} {x y : ℝ} {p : Decidable a} {q : Decidable b}
    (h : a ↔ b) (f : x = y) : @ite ℝ a p x 0 = @ite ℝ b q y 0 := by
  split_ifs with u v v
  · exact f
  · exact False.elim (v (h.mp u))
  · exact False.elim (u (h.mpr v))
  rfl

namespace Slice

variable (p : (μ.iid n).Slice (counts n) ν e)
include p

theorem exchange (σ : Shuffle n) (f : (Fin n → F) → U) :
    ν.SameLaw (fun a => f (e a ∘ σ)) ν (f ∘ e) := by
  obtain ⟨a⟩ := ν.nonempty
  intro t
  apply mul_left_cancel₀ ((μ.iid n).mass_pos (counts n) (e a)).ne'
  refine (p.pair (fun w => f (w ∘ σ)) a t).symm.trans (Eq.trans ?_ (p.pair f a t))
  apply Fintype.sum_equiv (σ.symm.arrowCongr (Equiv.refl F))
  intro w
  have s : (μ.iid n).p (w ∘ σ) = (μ.iid n).p w := Equiv.prod_comp σ (μ.p.prob ∘ w)
  refine select_eq ?_ s.symm
  change (f (w ∘ σ),counts n w) = _ ↔ (f (w ∘ σ),counts n (w ∘ σ)) = _
  rw [counts_perm]

theorem shuffle (f : (Fin n → F) → U) (a : A) :
    (shuffles n).SameLaw (fun σ => f (e a ∘ σ)) ν (f ∘ e) := by
  classical
  intro t
  let score := fun b (σ : Shuffle n) => if f (e b ∘ σ) = t then 1 else (0:ℝ)
  have r (b) : (shuffles n).p.expect (score b) = (shuffles n).p.expect (score a) := by
    obtain ⟨τ,h⟩ := perm_of_counts (p.same b a)
    apply Fintype.sum_equiv (Equiv.mulLeft τ)
    intro σ
    have z : e b ∘ σ = e a ∘ (Equiv.mulLeft τ σ : Shuffle n) := by rw [h]; rfl
    apply congrArg ((shuffles n).p σ * ·)
    exact if_congr (by rw [z]) rfl rfl
  have k (σ : Shuffle n) : ν.p.expect (fun b => score b σ) = ν.mass (f ∘ e) t := by
    simpa [ProbDist.expect,score,mul_ite,mass] using p.exchange σ f t
  have z : ν.p.expect (fun b => (shuffles n).p.expect (score b)) =
      (shuffles n).p.expect (fun σ => ν.p.expect (fun b => score b σ)) := by
    simp only [ProbDist.expect,Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [mul_left_comm]
  simp_rw [k,r,ProbDist.expect_const] at z
  simpa [ProbDist.expect,score,mul_ite,mass] using z


theorem flat (f : (Fin n → F) → U)
    (h : ∀ σ : Shuffle n, ∀ v w, f (v ∘ σ) = f (w ∘ σ) ↔ f v = f w) (a : A) :
    ν.mass (f ∘ e) ((f ∘ e) a) = exp (-ν.H (f ∘ e)) := by
  have c (b) : ν.mass (f ∘ e) ((f ∘ e) b) = ν.mass (f ∘ e) ((f ∘ e) a) := by
    obtain ⟨σ,s⟩ := perm_of_counts (p.same b a)
    rw [← p.exchange σ f ((f ∘ e) b)]
    apply Finset.sum_congr rfl
    intro u _
    refine select_eq ?_ rfl
    change f (e u ∘ σ) = f (e b) ↔ f (e u) = f (e a)
    rw [s,h]
  have d : ν.H (f ∘ e) = -log (ν.mass (f ∘ e) ((f ∘ e) a)) := by
    unfold H
    simp_rw [c]
    rw [← Finset.sum_mul,ν.p.sum_eq_one,one_mul]
  rw [d,neg_neg,exp_log (ν.mass_pos _ _)]

theorem word_mass (x : F → U) (v : Fin n → U) (σ : Shuffle n) :
    ν.mass (word n x ∘ e) (v ∘ σ) = ν.mass (word n x ∘ e) v := by
  rw [← p.exchange σ (word n x) (v ∘ σ)]
  apply Finset.sum_congr rfl
  intro a _
  have h : word n x (e a ∘ σ) = v ∘ σ ↔ (word n x ∘ e) a = v :=
    by
      change ((word n x ∘ e) a ∘ σ) = v ∘ σ ↔ _
      exact Function.Injective.eq_iff σ.surjective.injective_comp_right
  split_ifs with u w w
  · rfl
  · exact False.elim (w (h.mp u))
  · exact False.elim (u (h.mpr w))
  rfl

end Slice

end Rati.Condensation.Law

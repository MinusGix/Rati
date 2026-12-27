/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.TapeViews
import Rati.Condensation.ExactCode

/-!
# The cost of all the public and private records

Component words cost exactly their entropy. Averaging the other
costs adds the conditional rates in each letter, even when they
vary with the component.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Tape
open Real Set Rati.Learning

variable {E J Z T Q X U : Type} [Fintype E] [Fintype J] [Fintype U]
    {σ : Law J} {μ : Law E} {κ : Law U} {x : J × E → Z} {t : J × E → T}
    {q : J × E → Q} {z : J → E → U → E} {b : J → E → U → Q}
    {n k r : ℕ} {i : Fin k → Fin n} {ε : ℝ}
    {v : (Fin n → J) → Draw (LabelRow E U n)}

variable (σ) (h : Presentation μ κ x t q z b)
    (a : ∀ j, Budget μ κ μ z b j r ε (v j))

omit [Fintype E] [Fintype U] in
theorem book_entropy (σ : Law J) (v : (Fin n → J) → Draw (LabelRow E U n)) :
    (law σ v).H Sigma.fst = n * σ.H id + (σ.iid n).p.expect (fun j => (v j).cost) := by
  have p : (law σ v).H Sigma.fst = (book σ v).H id :=
    ((book σ v).compound_fst (fun w => (row v w).2.law)).H id
  rw [p,← σ.iid_H n id]
  exact (σ.iid n).tagged_H (fun j => (v j).law) (fun _ => id)

include h a

theorem public_cost :
    (law σ v).H Sigma.fst ≤ n * ((σ.prod μ).H x - (σ.prod μ).given x q) + n * ε := by
  rw [book_entropy,← h.cost σ,mul_add,add_assoc]
  refine add_le_add le_rfl ?_
  refine ((σ.iid n).p.expect_mono
    (g := fun j => (∑ i, rate μ κ μ z b (j i)) + n * ε) (fun j => (a j).cost)).trans_eq ?_
  rw [ProbDist.expect_add,ProbDist.expect_const,iid_expect_sum]

theorem private_cost (g : Z → X) :
    (law σ v).given (word n (g ∘ x) ∘ point z v) Sigma.fst ≤
      n * (σ.prod μ).given (g ∘ x) q + n * ε := by
  let f := privateRate μ κ z b (sectionAt (g ∘ x))
  rw [law,compound_given,book,compound_expect,← h.read σ g]
  refine ((σ.iid n).p.expect_mono (g := fun j => (∑ i, f (j i)) + n * ε)
    (fun j => (a j).read (sectionAt (g ∘ x)))).trans_eq ?_
  rw [ProbDist.expect_add,ProbDist.expect_const,iid_expect_sum]

open Record TwoReader TwoReader.Experiment

variable [Fintype Z] [Fintype T] {ρ : Law Z}

theorem code (p : (σ.prod μ).Push ρ x) (g : Bool → Z → X) (e : 0 ≤ ε) :
    ExactCode ρ g (p.observe t) n r (price g p q + 3 * ε) := by
  have d := fun j => (a j).exact
  have u := (push σ d).comp (p.iid n)
  refine ⟨_,_,_,_,law σ v,_,Sigma.fst,_,u,?_,
    exact_views σ h (fun j => (a j).matched) p d⟩
  have o : (σ.prod μ).H x = ρ.H id := p.H id
  have c := public_cost σ h a
  rw [o] at c
  refine (word_bound g p q u Sigma.fst (mul_nonneg (Nat.cast_nonneg _) e) c
    (fun i => private_cost σ h a (g i))).trans_eq ?_
  ring

omit a in
theorem Presentation.exactAt (p : (σ.prod μ).Push ρ x) (g : Bool → Z → X) :
    ExactAt ρ g (p.observe t) (price g p q) := by
  have m : Source μ κ μ z := fun j => (h.localLaw j).source
  intro ε e
  obtain ⟨δ,y,H⟩ := cheap m (fun j => (h.localLaw j).connected) b
    (show 0 < ε / 3 by positivity)
  refine ⟨δ,y,fun n r l k => ?_⟩
  choose v a using H n r l k
  exact (code σ h a p g (by positivity)).mono (by linarith) le_rfl

end Rati.Condensation.Law.Marginal.Tape

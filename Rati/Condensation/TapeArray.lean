/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.TapePresentation
import Rati.Condensation.ExactPosterior

/-!
# Combining the tables of all component words

The public index records a component word and a row in its table.
The hidden seed in that row supplies the actual source word.
Its law on all positions is exact, including positions outside
the inspection budget.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Tape
open Real Set Rati.Learning

variable {E J Z T Q X U : Type} [Fintype E] [Fintype J] [Fintype U]
    {σ : Law J} {μ : Law E} {κ : Law U} {x : J × E → Z} {t : J × E → T}
    {q : J × E → Q} {z : J → E → U → E} {b : J → E → U → Q}
    {n k r : ℕ} {i : Fin k → Fin n} {ε : ℝ}
    {v : (Fin n → J) → Draw (LabelRow E U n)}

def join (w : (Fin n → J) × (Fin n → E)) : Fin n → J × E := fun i => (w.1 i,w.2 i)

theorem paired (σ : Law J) (μ : Law E) (n : ℕ) :
    ((σ.iid n).prod (μ.iid n)).Push ((σ.prod μ).iid n) join := by
  intro w
  let a := (Prod.fst ∘ w,Prod.snd ∘ w)
  have e : ∀ v, join v = w ↔ v = a := by
    intro v
    constructor
    · intro u
      exact Prod.ext (funext fun i => congrArg Prod.fst (congrFun u i))
        (funext fun i => congrArg Prod.snd (congrFun u i))
    rintro rfl
    rfl
  refine (mass_congr (y := id) e).trans ((((σ.iid n).prod (μ.iid n)).push_id a).trans ?_)
  simp only [a,prod_apply,iid_apply,Finset.prod_mul_distrib,Function.comp_apply]

theorem expect_pair (σ : Law J) (μ : Law E) (n : ℕ) (g : (Fin n → J × E) → ℝ) :
    (σ.iid n).p.expect (fun j => (μ.iid n).p.expect (fun e => g (join (j,e)))) =
      ((σ.prod μ).iid n).p.expect g :=
  (prod_expect (σ.iid n) (μ.iid n) (g ∘ join)).symm.trans ((paired σ μ n).expect g)

theorem selected {d : Draw (Fin n → E)} (a : Same r d (Draw.ofLaw (μ.iid n)))
    (l : Function.Injective i) (c : k ≤ r) :
    d.law.Push (μ.iid k) (view i ∘ d.get) := by
  have u : d.law.SameLaw (view i ∘ d.get) (μ.iid n) (view i) :=
    SameLaw.of_expect fun g => a ((view_card i).trans c) _ ((uses_view i).comp g)
  exact fun b => (u b).trans (tensor_view (fun _ => μ) l b)

variable (v) in
abbrev Index := Σ j, (v j).Ω

variable (v) in
def row (w : Index v) := (v w.1).get w.2

variable (v) in
abbrev Worlds := Σ w : Index v, (row v w).2.Ω

def book (σ : Law J) (v : (Fin n → J) → Draw (LabelRow E U n)) :=
  (σ.iid n).compound (fun j => (v j).law)

def law (σ : Law J) (v : (Fin n → J) → Draw (LabelRow E U n)) :=
  (book σ v).compound (fun w => (row v w).2.law)

def point (z : J → E → U → E) (v : (Fin n → J) → Draw (LabelRow E U n))
    (w : Worlds v) := join (w.1.1,project z w.1.1 (row v w.1).1 ((row v w.1).2.get w.2))

def label (v : (Fin n → J) → Draw (LabelRow E U n)) (w : Index v) :=
  join (w.1,(row v w).1)

omit [Fintype U] in
theorem push (σ : Law J) (a : ∀ j, Exact μ z j (v j)) :
    (law σ v).Push ((σ.prod μ).iid n) (point z v) := by
  have u : (law σ v).SameLaw (point z v) ((σ.prod μ).iid n) id := by
    apply SameLaw.of_expect
    intro g
    rw [law,compound_expect,book,compound_expect]
    refine Eq.trans ?_ (expect_pair σ μ n g)
    refine (σ.iid n).p.expect_congr fun j => ?_
    have m := test z j (v j) (fun e => g (join (j,e)))
    rw [show total z j (v j) = (μ.iid n).p.prob from funext (a j)] at m
    exact m.symm
  exact fun w => (u w).trans (((σ.prod μ).iid n).push_id w)

theorem label_law (σ : Law J) (a : ∀ j, Matched μ (fun _ => κ) r (v j))
    (l : Function.Injective i) (c : k ≤ r) :
    (law σ v).SameLaw (view i ∘ label v ∘ Sigma.fst) ((σ.prod μ).iid k) id := by
  apply SameLaw.of_expect
  intro g
  refine ((book σ v).compound_fst _).expect (g ∘ view i ∘ label v) |>.trans ?_
  change (book σ v).p.expect (g ∘ view i ∘ label v) = _
  rw [book,compound_expect]
  refine Eq.trans ?_ (expect_pair σ μ k g)
  refine Eq.trans ?_ ((tensor_view (fun _ => σ) l).expect
    (fun j => (μ.iid k).p.expect (fun e => g (join (j,e)))))
  exact (σ.iid n).p.expect_congr fun j =>
    (selected (a j).labels l c).expect (fun e => g (join (view i j,e)))

end Rati.Condensation.Law.Marginal.Tape

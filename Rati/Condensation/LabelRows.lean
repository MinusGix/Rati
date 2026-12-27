/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ExactMessage
import Rati.Condensation.ExactCode

/-!
# Public labels with separately constructed private forecasts

A row has just one public label word. Its state law need only match
the corresponding product through the inspection order. This lets
us estimate the two private entropies using any side information
internal to that law, without a posterior constraint on it.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal
open Real Set Rati.Learning

variable {E F D : Type} [Fintype E] [Fintype F] {n r : ℕ}
    {w : Law F} {P : F → Law E} {μ : Law E} {t : F → D}

abbrev LabelRow (F E : Type) (n : ℕ) := (Fin n → F) × Draw (Fin n → E)

structure Matched (w : Law F) (P : F → Law E) (r : ℕ)
    (d : Draw (LabelRow F E n)) : Prop where
  row : ∀ i, Same r (d.get i).2 (Draw.ofLaw (tensor (P ∘ (d.get i).1)))
  labels : Same r (d.map Prod.fst) (Draw.ofLaw (w.iid n))

open Record TwoReader TwoReader.Experiment

open Classical in
private def fullRow (P : F → Law E) (a : LabelRow F E n) : RowData F E n :=
  (Draw.pure a.1,fun y => if y = a.1 then a.2 else Draw.ofLaw (tensor (P ∘ y)))

omit [Fintype F] in
private theorem own (P : F → Law E) (a : LabelRow F E n) : (fullRow P a).2 a.1 = a.2 := by
  simp [fullRow]

private theorem singleRow (h : Function.Injective t) (y : Fin n → F) :
    Row w t r (Draw.pure y) := by
  let d := Draw.pure y
  refine ⟨?_,fun _ _ => rfl,d,?_,fun _ _ => rfl,fun _ _ _ _ => rfl⟩
  · change Fintype.card Unit ≤ _
    simp [listSize]
  apply compound_slice ((w.iid n).compound_fst (fun _ => d.law)) _ y
  exact fun a b => ⟨fun e => funext fun i => h (congrFun e i),fun e => congrArg _ e⟩

variable {d : Draw (LabelRow F E n)}

private theorem Matched.publish (m : Matched w P r d) (h : Function.Injective t)
    (a : ∀ g, d.eval (fun v => v.2.eval g) = (μ.iid n).p.expect g) :
    PublishedRows w P μ t r (d.map (fullRow P)) := by
  classical
  refine ⟨fun i => ⟨singleRow h (d.get i).1,fun y => ?_⟩,fun g => ?_,fun s k g j => ?_⟩
  · change Same r ((fullRow P (d.get i)).2 y) _
    by_cases e : y = (d.get i).1
    · rw [e,own]
      exact m.row i
    simp only [fullRow,ite_eq_right e]
    exact fun _ _ _ _ => rfl
  · rw [Draw.map_eval,← a]
    exact d.law.p.expect_congr fun i =>
      (Draw.pure_eval (d.get i).1 _).trans (congrArg (fun q => Draw.eval q g) (own P _))
  rw [Draw.map_eval,← show (d.map Prod.fst).eval g = (w.iid n).p.expect g from m.labels k g j]
  exact d.law.p.expect_congr fun i => Draw.pure_eval (d.get i).1 g

def rowEntropy {X : Type} (x : E → X) (v : LabelRow F E n) :=
  v.2.law.H (word n x ∘ v.2.get)

omit [Fintype F] in
private theorem given_rows {X : Type} (x : E → X) :
    (law (d.map (fullRow P))).given (word n x ∘ state (d.map (fullRow P))) Sigma.fst =
      d.eval (rowEntropy x) := by
  rw [law,compound_given]
  refine d.law.p.expect_congr fun i => ?_
  let a := d.get i
  let v := fun _ : (Draw.pure a.1).Ω => ((fullRow P a).2 a.1).law
  have z : ((Draw.pure a.1).law.compound v).Push (v ()) Sigma.snd := by
    intro j
    rw [compound_mass]
    exact ((Draw.pure a.1).law.p.expect_const _).trans ((v ()).push_id j)
  refine (z.H (word n x ∘ ((fullRow P a).2 a.1).get)).trans ?_
  change ((fullRow P a).2 a.1).law.H _ = rowEntropy x a
  rw [own]
  rfl

theorem Matched.code [Fintype D] (m : Matched w P r d) (a : Mixture w P μ)
    (h : Function.Injective t) (b : ∀ g, d.eval (fun v => v.2.eval g) = (μ.iid n).p.expect g)
    {A X Q : Type} [Fintype A] {ν : Law A} {p : A → E} (l : ν.Push μ p) (q : A → Q)
    (x : Bool → E → X) {u j v : ℝ} (e : 0 ≤ j)
    (c : d.cost ≤ n * (μ.H id - ν.given p q) + u)
    (f : ∀ i, d.eval (rowEntropy (x i)) ≤ n * ν.given (x i ∘ p) q + j)
    (g : u + 2 * j ≤ n * v) :
    ExactCode μ x (a.push.observe (t ∘ Sigma.fst)) n r (price x l q + v) := by
  have z := m.publish h b
  let s := d.map (fullRow P)
  refine ⟨_,_,inferInstance,inferInstance,law s,state s,Sigma.fst,word n t ∘ hidden s,
    z.push,?_,z.exact a⟩
  rw [mul_add]
  exact (word_bound x l q z.push Sigma.fst e ((tag_entropy s).trans_le c)
    (fun i => (given_rows (x i)).trans_le (f i))).trans (add_le_add le_rfl g)

end Rati.Condensation.Law.Marginal

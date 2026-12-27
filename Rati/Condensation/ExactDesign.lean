/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ExactSplit
import Rati.Condensation.DrawEntropy

/-!
# A finite mixture with exact state law and exact local posteriors

The index first selects a table and a rule for drawing the states.
The table then selects one public row and a hidden entry. The
selected rule may couple letters beyond the tested order.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal
open Real Set Rati.Learning

variable {E F D : Type} [Fintype E] [Fintype F] {n r : ℕ}
    {w : Law F} {P : F → Law E} {μ : Law E} {t : F → D} {η R C : ℝ}
    {a : (Fin n → F) → (Fin n → E) → ℝ}

abbrev Layer (F E : Type) (n : ℕ) := Table F n × ((Fin n → F) → Draw (Fin n → E))

def output (l : Layer F E n) (g : (Fin n → E) → ℝ) :=
  (flatten l.1).eval (fun h => (l.2 h).eval g)

def Correct (P : F → Law E) (r : ℕ) (q : (Fin n → F) → Draw (Fin n → E)) :=
  ∀ h, Same r (q h) (Draw.ofLaw (tensor (P ∘ h)))

structure Design (w : Law F) (P : F → Law E) (μ : Law E) (t : F → D)
    (r : ℕ) (d : Draw (Layer F E n)) : Prop where
  valid : ∀ i, Valid w t r (d.get i).1 ∧ Correct P r (d.get i).2
  source : ∀ g, d.eval (fun l => output l g) = (μ.iid n).p.expect g

omit [Fintype F] in
theorem layer {m : ℝ} (l : 0 < m) (b : ∀ h x, 0 ≤ a h x)
    (p : ∀ h, Agree r (a h) (fun x => m * block P h x)) :
    ∃ q, Correct P r q ∧ ∀ (v : Book F n) (g : (Fin n → E) → ℝ),
      m * v.eval (fun j => output (j,q) g) = ∑ x, total v a x * g x := by
  have t (h) : ∑ x, a h x = m := ((p h).total).trans
    (by rw [← Finset.mul_sum]; simp [block,ProbDist.sum_eq_one])
  choose q e using fun h => Draw.normalize (a h) l (b h) (t h)
  refine ⟨q,fun h s i f u => mul_left_cancel₀ l.ne' ?_,fun v g => ?_⟩
  · rw [e,p h i f u]
    change _ = m * (tensor (P ∘ h)).p.expect f
    simp only [block,ProbDist.expect,Finset.mul_sum,mul_assoc]
  have c (j : Table F n) :
      m * output (j,q) g = ∑ x, combine (flatten j) a x * g x := by
    rw [combine_test]
    unfold output
    exact (ProbDist.expect_const_mul _ _ _).symm.trans
      ((flatten j).law.p.expect_congr fun i => e _ g)
  rw [total,combine_test]
  simp only [Draw.eval,Function.comp_def,← ProbDist.expect_const_mul,c]

variable {v u : Book F n}

theorem design_of_split (e : η ∈ Ioc (0 : ℝ) (1 / 2))
    (m : ∀ h, Trim μ r η R (P ∘ h) (a h))
    (d : ∀ i, Valid w t r (v.get i)) (j : ∀ i, Valid w t r (u.get i))
    {q : (Fin n → F) → (Fin n → E) → ℝ}
    (b : ∀ h x, 0 ≤ q h x) (h : ∀ i, Agree r (q i) (fun x => η * block P i x))
    (s : ∀ x, total u (accepted P a) x + total v q x = (μ.iid n).p x) :
    ∃ z : Draw (Layer F E n), Design w P μ t r z ∧
      z.cost ≤ log 2 + η * log v.size + log u.size := by
  have l : η < 1 := by linarith only [e.2]
  obtain ⟨g,k,f⟩ := layer (a := accepted P a) (P := P) (r := r) (sub_pos.mpr l)
    (fun i x => mul_nonneg ((tensor _).p.nonneg _) ((m i).mem x).1)
    (fun i => (m i).moments)
  obtain ⟨g',k',f'⟩ := layer e.1 b h
  let x := v.map (fun i => (i,g'))
  let y := u.map (fun i => (i,g))
  have a' : η ∈ Ioo (0 : ℝ) 1 := ⟨e.1,l⟩
  refine ⟨x.mix y a',⟨Draw.mix_all x y a'
    (p := fun i => Valid w t r i.1 ∧ Correct P r i.2) (fun i => ⟨d i,k'⟩)
    (fun i => ⟨j i,k⟩),?_⟩,(x.mix_cost y a').trans
      (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left x.cost_bound e.1.le))
        y.cost_bound)⟩
  intro b
  rw [Draw.mix_eval]
  change η * v.eval (fun i => output (i,g') b) + (1 - η) * u.eval (fun i => output (i,g) b) = _
  rw [f',f,add_comm,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun z _ => by rw [← add_mul,s]

end Rati.Condensation.Law.Marginal

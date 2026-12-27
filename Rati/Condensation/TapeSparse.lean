/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.TapeSlice

/-!
# A short list of private forecasts inside one public label word

Split the law of forecast slices subject only to the low-order
tests of the tape. Each resulting row has the required marginals,
and at most as many forecasts as constraints plus one.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Tape
open Real Set Rati.Learning

variable {E U Q X : Type} [Fintype E] [Fintype U] {κ : Law U} {μ : Law E}
    {n r : ℕ} {x : Fin n → U → E} {q : Fin n → U → Q} {η R A : ℝ}
    {a : (Fin n → U) → ℝ}

theorem short_draw_of_nonneg (l : Draw (Fin n → U))
    (h : l.size ≤ listSize (Fintype.card U) n r)
    (m : ∀ x, 0 ≤ a x)
    (b : Agree r (combine l (piece (κ.iid n) (applyWord q) a)) (κ.iid n).p.prob) :
    ∃ v : Draw (Fin n → U), Same r v (Draw.ofLaw (κ.iid n)) ∧ Short q r v ∧
      v.law.mass v.get = combine l (piece (κ.iid n) (applyWord q) a) := by
  classical
  let t := piece (κ.iid n) (applyWord q) a
  let p := combine l t
  have h' := b.total.trans (κ.iid n).p.sum_eq_one
  have nn (v) : 0 ≤ p v := expect_nonnegative l.law.p fun i =>
    piece_nonneg _ _ a m (l.get i) v
  obtain ⟨v,k⟩ := Draw.normalize p zero_lt_one nn h'
  have y (f) : v.eval f = ∑ x, p x * f x := (one_mul _).symm.trans (k f)
  have z : v.law.mass v.get = p := by
    funext x
    rw [← atom_eval,y]
    simp [mul_ite]
  refine ⟨v,fun _ j f u => (y _).trans (b j f u),?_,z⟩
  have hits (i) : ∃ j, applyWord q (v.get i) = applyWord q (l.get j) := by
    have c := v.law.mass_pos v.get i
    rw [z] at c
    by_contra! e
    have d : p (v.get i) ≤ 0 := by
      apply Finset.sum_nonpos
      intro j _
      exact mul_nonpos_of_nonneg_of_nonpos (l.law.p.nonneg j) (le_of_not_gt fun w =>
        e j (piece_support (κ.iid n) (applyWord q) a w).1)
    exact c.not_ge d
  choose index eq using hits
  have d : v.law.H (applyWord q ∘ v.get) ≤ v.law.H index :=
    v.law.H_mono fun i j u => (eq i).trans (by rw [u]; exact (eq j).symm)
  exact d.trans ((v.law.H_card _).trans (log_le_log
    (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr l.law.nonempty)) (Nat.cast_le.mpr h)))

theorem sparse_exact {B : ℝ} (lB : 0 ≤ B) (m : ∀ u, a u ∈ Icc 0 B)
    (w : Agree r (fun u => (κ.iid n).p u * a u) (κ.iid n).p.prob)
    (b : ∀ u, 0 < a u → (∑ i, score κ μ (x i) (q i) (u i)) ≤ A) :
    ∃ v : Lot U n, (∀ i, Same r (v.get i) (Draw.ofLaw (κ.iid n)) ∧ Short q r (v.get i) ∧
      ∀ t, (v.get i).law.mass (applyWord x ∘ (v.get i).get) t ≤ B * exp A * (μ.iid n).p t) ∧
      ∀ u, lotMass v u = (κ.iid n).p u * a u := by
  classical
  let p := piece (κ.iid n) (applyWord q) a
  let d := Draw.ofLaw (κ.iid n)
  have eq : combine d p = (fun u => (κ.iid n).p u * a u) := funext (piece_mean _ _ _)
  let f := fun (i : Queries U n r) u => ∑ v, p u v * Marginal.test i v
  obtain ⟨s,h,g⟩ := d.sparse f
  have l (i) : Agree r (combine (s.get i) p) (κ.iid n).p.prob := by
    have j : Agree r (combine (s.get i) p) (combine d p) := by
      apply Agree.of_tests
      intro z
      rw [combine_test,combine_test]
      exact (h i).2 z
    rw [eq] at j
    exact fun _ k t u => (j k t u).trans (w k t u)
  choose v u k c using fun i => short_draw_of_nonneg (s.get i)
    ((h i).1.trans_eq (query_size _ _ _)) (fun x => (m x).1) (l i)
  let V := (Draw.ofLaw s.law).map v
  refine ⟨V,fun i => ⟨u i,k i,fun t => ?_⟩,fun t => ?_⟩
  · change s.Ω at i
    let g := fun w => if applyWord x w = t then (1 : ℝ) else 0
    have e : (v i).law.mass (applyWord x ∘ (v i).get) t =
        ∑ w, (v i).law.mass (v i).get w * g w := by
      rw [(v i).law.group_on _ _ (fun _ => Finset.mem_univ _) g]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h : applyWord x ((v i).get j) = t <;> simp [g,h]
    change (v i).law.mass (applyWord x ∘ (v i).get) t ≤ _
    rw [e,c i,combine_test]
    exact ((s.get i).law.p.expect_mono (g := fun _ => B * exp A * (μ.iid n).p t)
      (fun j => piece_cap_of_bound lB (fun x => (m x).2) b ((s.get i).get j) t)).trans_eq
        (ProbDist.expect_const _ _)
  have e : lotMass V t = combine d p t := by
    refine Eq.trans ?_ (g (fun h => p h t))
    exact s.law.p.expect_congr fun i => congrFun (c i) t
  exact e.trans (congrFun eq t)

theorem short_draw (l : Draw (Fin n → U)) (h : l.size ≤ listSize (Fintype.card U) n r)
    (m : Normalized (fun _ => κ) r η a)
    (b : Agree r (combine l (piece (κ.iid n) (applyWord q) a)) (κ.iid n).p.prob) :
    ∃ v : Draw (Fin n → U), Same r v (Draw.ofLaw (κ.iid n)) ∧ Short q r v ∧
      v.law.mass v.get = combine l (piece (κ.iid n) (applyWord q) a) :=
  short_draw_of_nonneg l h (fun x => (m.1 x).1.1) b

theorem sparse (m : Normalized (fun _ => κ) r η a)
    (b : ∀ u, 0 < a u → (∑ i, score κ μ (x i) (q i) (u i)) ≤ A) :
    ∃ v : Lot U n, (∀ i, Same r (v.get i) (Draw.ofLaw (κ.iid n)) ∧ Short q r (v.get i) ∧
      ∀ t, (v.get i).law.mass (applyWord x ∘ (v.get i).get) t ≤ 2 * exp A * (μ.iid n).p t) ∧
      ∀ u, (1 - η) * lotMass v u ≤ (κ.iid n).p u := by
  obtain ⟨v,g,k⟩ := sparse_exact zero_le_two (fun u => (m.1 u).1) m.2 b
  refine ⟨v,g,fun t => ?_⟩
  rw [k,mul_left_comm]
  exact mul_le_of_le_one_right ((κ.iid n).p.nonneg _) (m.1 t).2

end Rati.Condensation.Law.Marginal.Tape

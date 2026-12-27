/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.LabelRows

/-!
# Sampling whole lists of public labels

First split into short lists with the right label moments. Then sample
the lists, preserving those moments with no rounding. We approximate
only the state law, scaled by the share of the main component.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal
open Real Set Rati.Learning

variable {E F : Type} [Fintype E] [Fintype F] {n r : ℕ}
    {w : Law F} {P : F → Law E} {μ : Law E}
    {d e : Draw (LabelRow F E n)} {η R C m : ℝ}

def rowMass (v : LabelRow F E n) := v.2.law.mass v.2.get

def stateMass (d : Draw (LabelRow F E n)) := combine d rowMass

omit [Fintype F] in
theorem stateMass_test (d : Draw (LabelRow F E n)) (g : (Fin n → E) → ℝ) :
    ∑ x, stateMass d x * g x = d.eval (fun v => v.2.eval g) := by
  rw [stateMass,combine_test]
  exact d.law.p.expect_congr fun i =>
    (d.get i).2.law.group_on _ _ (fun _ => Finset.mem_univ _) _

theorem Matched.moments (h : Matched w P r d) (a : Mixture w P μ) :
    Agree r (stateMass d) (μ.iid n).p.prob := by
  intro s l g u
  rw [stateMass_test]
  refine Eq.trans ?_ ((h.labels l _ (u.tensor_expect P)).trans (a.mean_word g))
  exact d.law.p.expect_congr fun i => h.row i l g u

private theorem Matched.split (h : Matched w P r d) {good : LabelRow F E n → Prop}
    (b : ∀ i, good (d.get i)) :
    ∃ v : Draw (Draw (LabelRow F E n)), (∀ i, Matched w P r (v.get i) ∧
      (v.get i).size ≤ listSize (Fintype.card F) n r ∧ ∀ j, good ((v.get i).get j)) ∧
      ∀ f, v.eval (fun q => q.eval f) = d.eval f := by
  classical
  obtain ⟨v,l,g⟩ := d.split (fun k : Queries F n r => test k ∘ Prod.fst)
    (good := fun z => good z ∧ Same r z.2 (Draw.ofLaw (tensor (P ∘ z.1))))
    (fun i => ⟨b i,h.row i⟩)
  refine ⟨v,fun i => ⟨⟨fun j => ((l i).2.1 j).2,?_⟩,(l i).1.trans_eq (query_size _ _ _),
    fun j => ((l i).2.1 j).1⟩,g⟩
  have u : Same r ((v.get i).map Prod.fst) (d.map Prod.fst) := Same.of_tests (l i).2.2
  exact fun _ k f c => (u k f c).trans (h.labels k f c)

private theorem bundle (v : Draw (Draw (LabelRow F E n))) {good : LabelRow F E n → Prop}
    (b : ∀ i, Matched w P r (v.get i) ∧ (v.get i).size ≤ listSize (Fintype.card F) n r ∧
      ∀ j, good ((v.get i).get j)) :
    Matched w P r (v.bind id) ∧ (∀ i, good ((v.bind id).get i)) ∧
      (v.bind id).cost ≤ log v.size + listCost (Fintype.card F) n r := by
  refine ⟨⟨fun i => (b i.1).1.row i.2,?_⟩,fun i => (b i.1).2.2 i.2,?_⟩
  · intro s l f u
    rw [Draw.map_eval,Draw.bind_eval]
    exact (v.law.p.expect_congr fun i => (b i).1.labels l f u).trans (v.law.p.expect_const _)
  have a : (v.bind id).cost = v.cost + v.law.p.expect (fun i => (v.get i).cost) :=
    v.law.tagged_H (fun i => (v.get i).law) (fun _ => id)
  rw [a]
  refine add_le_add v.cost_bound ((v.law.p.expect_mono
    (g := fun _ => listCost (Fintype.card F) n r)
    (fun i => (v.get i).cost_bound.trans ?_)).trans_eq (v.law.p.expect_const _))
  exact log_le_log (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr (v.get i).law.nonempty))
    (Nat.cast_le.mpr (b i).2.1)

omit [Fintype E] [Fintype F] in
private theorem packed {I : Type} (q : LabelRow F E n → I → ℝ)
    (v : Draw (Draw (LabelRow F E n))) (m : ℝ) (x) :
    combine v (fun a z => m * combine a q z) x = m * combine (v.bind id) q x := by
  unfold combine
  rw [Draw.bind_eval]
  exact ProbDist.expect_const_mul _ _ _

theorem Matched.sample_by {I : Type} [Fintype I] (ξ : Law I)
    (q : LabelRow F E n → I → ℝ) (nn : ∀ v i, 0 ≤ q v i)
    (h : Matched w P r d) (a : 0 ≤ R) (p : m ∈ Icc (0 : ℝ) 1)
    (c : 1 ≤ C) (u : η ∈ Ioc (0 : ℝ) (1 / 2)) {good : LabelRow F E n → Prop}
    (b : ∀ i, good (d.get i)) (l : ∀ i x, q (d.get i) x ≤ R * ξ.p x)
    (g : ∀ x, m * combine d q x ≤ ξ.p x) :
    ∃ e : Draw (LabelRow F E n), Matched w P r e ∧ (∀ i, good (e.get i)) ∧
      e.cost ≤ log (R + 1) + Cover.sampleCost (Fintype.card I) (precision r n C η) +
        listCost (Fintype.card F) n r ∧
      ∀ x, |(m * combine d q x - m * combine e q x) / ξ.p x| ≤ precision r n C η := by
  obtain ⟨v,s,k⟩ := h.split (good := fun z => good z ∧ ∀ x, q z x ≤ R * ξ.p x)
    (fun i => ⟨b i,l i⟩)
  let f := fun a : Draw (LabelRow F E n) => fun x => m * combine a q x
  have eq (x) : combine v f x = m * combine d q x :=
    (ProbDist.expect_const_mul _ _ _).trans (congrArg (m * ·) (k (fun a => q a x)))
  have r' := zero_lt_one.trans_le (lift_one (r := r) (n := n) c)
  have j : precision r n C η ∈ Ioc (0 : ℝ) 1 := ⟨div_pos (half_pos u.1) r',
    (div_le_one r').mpr (by linarith only [u.2,lift_one (r := r) (n := n) c])⟩
  have cap (i x) : f (v.get i) x ∈ Icc 0 (R * ξ.p x) := by
    have o : 0 ≤ combine (v.get i) q x :=
      Finset.sum_nonneg fun j _ => mul_nonneg ((v.get i).law.p.nonneg j)
        (nn ((v.get i).get j) x)
    refine ⟨mul_nonneg p.1 o,(mul_le_of_le_one_left o p.2).trans ?_⟩
    exact ((v.get i).law.p.expect_mono (g := fun _ => R * ξ.p x)
      (fun j => ((s i).2.2 j).2 x)).trans_eq (ProbDist.expect_const _ _)
  obtain ⟨N,inst,z,w',y⟩ := empirical_sample v ξ f a j cap fun x =>
    (eq x).trans_le (g x)
  let d' := empirical (v.get ∘ z)
  obtain ⟨e,t,cost⟩ := bundle (w := w) (P := P) (r := r) (good := good) d' fun i =>
    ⟨(s (z i)).1,(s (z i)).2.1,fun j => ((s (z i)).2.2 j).1⟩
  refine ⟨d'.bind id,e,t,cost.trans (add_le_add ?_ le_rfl),fun x => ?_⟩
  · change log (Fintype.card (Fin N)) ≤ _
    rw [Fintype.card_fin]
    exact w'
  rw [← eq,← packed q]
  exact y x

theorem Matched.sample (h : Matched w P r d) (a : 0 ≤ R) (p : m ∈ Icc (0 : ℝ) 1)
    (c : 1 ≤ C) (u : η ∈ Ioc (0 : ℝ) (1 / 2)) {good : LabelRow F E n → Prop}
    (b : ∀ i, good (d.get i)) (l : ∀ i x, rowMass (d.get i) x ≤ R * (μ.iid n).p x)
    (g : ∀ x, m * stateMass d x ≤ (μ.iid n).p x) :
    ∃ e : Draw (LabelRow F E n), Matched w P r e ∧ (∀ i, good (e.get i)) ∧
      e.cost ≤ log (R + 1) + Cover.sampleCost (Fintype.card E ^ n) (precision r n C η) +
        listCost (Fintype.card F) n r ∧
      ∀ x, |(m * stateMass d x - m * stateMass e x) / (μ.iid n).p x| ≤ precision r n C η := by
  have l' := h.sample_by (μ.iid n) rowMass (fun v x => v.2.law.mass_nonneg _ x) a p c u b l g
  rw [Fintype.card_fun,Fintype.card_fin] at l'
  exact l'

end Rati.Condensation.Law.Marginal

/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.LabelPrice
import Rati.Condensation.WordPrediction

/-!
# Short lists of hidden predictions

A forecast need not carry unit mass. After matching the moments
(including total mass) and the two mistake counts, we normalize
a single joint law on list entries and states.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal
open Real Set Rati.Learning

variable {E F U : Type} [Fintype E] {n r : ℕ} {P : F → Law E} {μ : Law E}
    {x : Bool → E → Bool} {η R p : ℝ} {y : Fin n → F}
    {q : U → (Fin n → E) → ℝ} {b : U → Fin n → Bool} {d : Draw U}

def errors (x : E → Bool) (b : Fin n → Bool) (z : Fin n → E) :=
  ∑ i, miss (x (z i)) (b i)

def risk (x : E → Bool) (b : U → Fin n → Bool) (q : U → (Fin n → E) → ℝ) (h : U) :=
  ∑ z, q h z * errors x (b h) z

private theorem forecast_joint (k : ∀ h z, 0 ≤ q h z)
    (a : Agree r (combine d q) (block P y)) :
    ∃ v : Draw (d.Ω × (Fin n → E)), ∀ f,
      v.eval f = d.law.p.expect (fun i => ∑ z, q (d.get i) z * f (i,z)) := by
  let u := fun t : d.Ω × (Fin n → E) => d.law.p t.1 * q (d.get t.1) t.2
  have l (f : d.Ω × (Fin n → E) → ℝ) : ∑ i, u i * f i =
      d.law.p.expect (fun i => ∑ z, q (d.get i) z * f (i,z)) := by
    simp only [Fintype.sum_prod_type,u,ProbDist.expect,Finset.mul_sum,mul_assoc]
  have t : ∑ i, u i = 1 := by
    have s := combine_test d q (fun _ => 1)
    simp only [mul_one] at s
    calc
      _ = d.eval (fun h => ∑ z, q h z) := by
        simpa [Draw.eval,Function.comp_def] using l (fun _ => 1)
      _ = 1 := s.symm.trans (a.total.trans (tensor (P ∘ y)).p.sum_eq_one)
  obtain ⟨v,g⟩ := Draw.normalize u zero_lt_one
    (fun i => mul_nonneg (d.law.p.nonneg _) (k _ _)) t
  exact ⟨v,fun f => (one_mul _).symm.trans ((g f).trans (l f))⟩

omit [Fintype E] in
private theorem list_entropy {V A : Type} [Fintype V] [Fintype A]
    (ν : Law V) (s : V → A) (z : V → Fin n → E) (x : E → Bool) (b : A → Fin n → Bool)
    (j : p ∈ Ioo (0 : ℝ) (1 / 2)) (l : ν.mistakes (word n x ∘ z) s b ≤ n * p) :
    ν.H (word n x ∘ z) ≤ n * binEntropy p + log (Fintype.card A) := by
  let W := word n x ∘ z
  have u := ν.word_prediction W s b (p := p) ⟨j.1,by linarith only [j.2]⟩
  have k := mul_nonpos_of_nonneg_of_nonpos
    (sub_nonneg.mpr (log_le_log j.1 (show p ≤ 1 - p by linarith only [j.2])))
    (sub_nonpos.mpr l)
  have e : ν.H W ≤ ν.H (fun i => (W i,s i)) := ν.H_mono fun _ _ h => congrArg Prod.fst h
  rw [given] at u
  change ν.H W ≤ _
  linarith only [u,k,e,ν.H_card s]

theorem forecast_row (k : ∀ h z, 0 ≤ q h z) (a : Agree r (combine d q) (block P y))
    (j : p ∈ Ioo (0 : ℝ) (1 / 2)) (l : ∀ i, d.eval (risk (x i) b q) ≤ n * p)
    (s : d.size ≤ listSize (Fintype.card E) n r + 2) :
    ∃ v : Draw (Fin n → E), Same r v (Draw.ofLaw (tensor (P ∘ y))) ∧
      v.law.mass v.get = combine d q ∧ ∀ i, rowEntropy (x i) (y, v) ≤
        n * binEntropy p + forecastCost (Fintype.card E) n r := by
  obtain ⟨v,g⟩ := forecast_joint k a
  let w := v.map Prod.snd
  have t (f : (Fin n → E) → ℝ) : w.eval f = ∑ z, combine d q z * f z :=
    (g (f ∘ Prod.snd)).trans (combine_test d q f).symm
  refine ⟨w,fun _ b f l => (t f).trans (a b f l),?_,fun i => ?_⟩
  · classical
    funext z
    rw [← atom_eval,t]
    simp [mul_ite]
  have e : v.law.mistakes (word n (x i) ∘ w.get) (Prod.fst ∘ v.get) (b ∘ d.get) ≤ n * p :=
    (g (fun j => errors (x i) (b (d.get j.1)) j.2)).trans_le (l i)
  refine (list_entropy v.law (Prod.fst ∘ v.get) w.get (x i) (b ∘ d.get) j e).trans
    (add_le_add le_rfl (log_le_log (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr d.law.nonempty)) ?_))
  exact_mod_cast s

/-- Split into lists without changing the mean pointwise. Only
the two losses and the low-order state moments have to hold in
each separate list. -/
theorem sparse_forecasts (j : p ∈ Ioo (0 : ℝ) (1 / 2))
    (k : ∀ h z, q h z ∈ Icc 0 (R * (μ.iid n).p z))
    (a : Agree r (combine d q) (block P y))
    (l : ∀ i, d.eval (risk (x i) b q) ≤ n * p)
    (e : ∀ z, (1 - η) * combine d q z ≤ block P y z) :
    ∃ v, Forecasts μ P x r η R (n * binEntropy p + forecastCost (Fintype.card E) n r) y v := by
  classical
  let f : Queries E n r ⊕ Bool → U → ℝ := Sum.elim
    (fun i h => ∑ z, q h z * test i z) (fun i => risk (x i) b q)
  obtain ⟨u,h,g⟩ := d.sparse f
  have m (i) : Agree r (combine (u.get i) q) (block P y) := by
    have t : Agree r (combine (u.get i) q) (combine d q) := by
      apply Agree.of_tests
      intro j
      rw [combine_test,combine_test]
      exact (h i).2 (.inl j)
    exact fun _ p f b => (t p f b).trans (a p f b)
  have z (i) : (u.get i).size ≤ listSize (Fintype.card E) n r + 2 := by
    have t := (h i).1
    rw [Fintype.card_sum,Fintype.card_bool] at t
    rw [← query_size]
    omega
  choose v t c r' using fun i => forecast_row (fun a b => (k a b).1) (m i) j (b := b)
    (x := x) (fun a => ((h i).2 (.inr a)).trans_le (l a)) (z i)
  let V := (Draw.ofLaw u.law).map v
  refine ⟨V,t,fun i z => ?_,r',fun z => ?_⟩
  · change (v i).law.mass (v i).get z ≤ _
    refine (congrFun (c i) z).trans_le ?_
    exact ((u.get i).law.p.expect_mono (g := fun _ => R * (μ.iid n).p z)
      (fun j => (k _ _).2)).trans_eq (ProbDist.expect_const _ _)
  have avg : lotMass V z = combine d q z := by
    refine Eq.trans ?_ (g (fun h => q h z))
    exact u.law.p.expect_congr fun i => congrFun (c i) z
  rw [avg]
  exact e z

end Rati.Condensation.Law.Marginal

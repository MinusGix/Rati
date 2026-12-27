/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.LayerMix

/-!
# A likelihood cap with exactly matched moments

The state laws inside the tables can differ from the ideal products.
They need only agree on the local tests and give the right source
when averaged over the full distribution of hidden words.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal
open Real Set Rati.Learning

variable {E F D : Type} [Fintype E] [Fintype F] {n r : ℕ}
    {w : Law F} {P : F → Law E} {μ : Law E} {t : F → D} {C I B R η : ℝ}
    {q f : (Fin n → F) → (Fin n → E) → ℝ} {v u : Book F n}

structure Capped (w : Law F) (P : F → Law E) (μ : Law E) (r : ℕ) (R : ℝ)
    (q : (Fin n → F) → (Fin n → E) → ℝ) : Prop where
  mem : ∀ i x, q i x ∈ Icc 0 (R * (μ.iid n).p x)
  moments : ∀ i, Agree r (q i) (block P i)
  source : ∀ x, (w.iid n).p.expect (fun i => q i x) = (μ.iid n).p x

theorem Capped.withSeed {T : Type} [Fintype T] (m : Capped w P μ r R q) (τ : Law T) :
    Capped (w.prod τ) (P ∘ Prod.fst) μ r R (q ∘ word n Prod.fst) where
  mem i := m.mem (word n Prod.fst i)
  moments i := m.moments (word n Prod.fst i)
  source x := (((w.prod_fst τ).iid n).expect (fun i => q i x)).trans (m.source x)

theorem Capped.total_eq (m : Capped w P μ r R q) (g : Full w v) (x) :
    total v q x = (μ.iid n).p x :=
  (g (fun i => q i x)).trans (m.source x)

theorem Capped.sample (m : Capped w P μ r R q) (g : Full w v)
    (d : ∀ i, Valid w t r (v.get i)) (e : η ∈ Ioc (0 : ℝ) (1 / 2)) (c : 1 ≤ C) (o : 0 ≤ R) :
    ∃ u : Book F n, (∀ i, Valid w t r (u.get i)) ∧
      log u.size ≤ log (R + 1) + Cover.sampleCost (Fintype.card E ^ n) (precision r n C η) ∧
      ∀ x, |(total v q x - total u q x) / (μ.iid n).p x| ≤ η / 2 / liftCost r n C := by
  have a : 1 ≤ liftCost r n C := lift_one c
  have a' : precision r n C η ∈ Ioc (0 : ℝ) 1 := by
    have k := zero_lt_one.trans_le a
    exact ⟨div_pos (half_pos e.1) k,(div_le_one k).mpr (by linarith only [a,e.2])⟩
  have b (j : Table F n) (x) :
      combine (flatten j) q x ∈ Icc 0 (R * (μ.iid n).p x) := by
    refine ⟨expect_nonnegative _ (fun i => (m.mem _ x).1),
      le_trans (b := (flatten j).law.p.expect (fun _ => R * (μ.iid n).p x))
        ?_ (le_of_eq (ProbDist.expect_const _ _))⟩
    exact ProbDist.expect_mono _ fun i => (m.mem _ x).2
  obtain ⟨k,i,f,h,l⟩ := empirical_sample v (μ.iid n) (fun j => combine (flatten j) q) o a'
    (fun _ => b _) (fun x => (m.total_eq g x).le)
  rw [Fintype.card_fun,Fintype.card_fin] at h
  refine ⟨empirical (v.get ∘ f),fun j => d (f j),?_,l⟩
  change log (Fintype.card (Fin k)) ≤ _
  rwa [Fintype.card_fin]

private theorem balance_nonneg {x : ℝ} (e : η ∈ Ioc (0 : ℝ) (1 / 2)) (h : |x| ≤ η / 2) :
    0 ≤ 1 + (1-η)/η * x := by
  have v := e.1
  apply nonneg_of_mul_nonneg_right _ v
  rw [mul_add,mul_one,← mul_assoc,mul_div_cancel₀ _ v.ne']
  linarith only [v,mul_le_mul_of_nonneg_left (abs_le.mp h).1
    (show 0 ≤ 1-η by linarith only [e.2]),sq_nonneg η]

theorem Capped.correct (m : Capped w P μ r R q) (g : Full w v)
    (d : ∀ i, Valid w t r (v.get i)) (j : ∀ i, Valid w t r (u.get i))
    (e : η ∈ Ioc (0 : ℝ) (1 / 2)) (p : Regular w P μ I B C)
    (l : ∀ x, |(total v q x - total u q x) / (μ.iid n).p x| ≤ η / 2 / liftCost r n C) :
    ∃ z : Draw (Layer F E n), Design w P μ t r z ∧
      z.cost ≤ log 2 + η * log v.size + log u.size := by
  obtain ⟨f,k,h,y⟩ := matched_lift g d j (half_pos e.1).le p m.moments l
  let c := (1-η)/η
  let s := fun i x => block P i x + c * accepted P f i x
  have b (i x) : 0 ≤ s i x := by
    have j := mul_nonneg (show 0 ≤ block P i x from (tensor _).p.nonneg _)
      (balance_nonneg e (k i x))
    unfold s c accepted
    linarith only [j]
  have a (i) : Agree r (s i) (block P i) := by
    intro A t' w y'
    have g := h i t' w y'
    simp only [ProbDist.expect,← mul_assoc] at g
    simp only [s,add_mul,Finset.sum_add_distrib,mul_assoc c,← Finset.mul_sum]
    rw [show ∑ x, accepted P f i x * w x = 0 from g,mul_zero,add_zero]
  obtain ⟨z,hz,cz⟩ := from_matched d b a
  obtain ⟨o,ho,co⟩ := from_matched j (fun i x => (m.mem i x).1) m.moments
  have k' (x) : η * total v s x + (1-η) * total u q x = (μ.iid n).p x := by
    have z : total v s x = total v (block P) x + c * total v (accepted P f) x := by
      simp only [s,total,combine,Draw.eval,Function.comp_def,ProbDist.expect_add,
        ProbDist.expect_const_mul]
    rw [z,y,m.total_eq g,g.base p.mean,mul_add,← mul_assoc,show η*c = 1-η from
      mul_div_cancel₀ _ e.1.ne']
    ring
  obtain ⟨r,h',w'⟩ := hz.blend ⟨e.1,by linarith only [e.2]⟩ ho k'
  refine ⟨r,h'.finish,w'.trans ?_⟩
  linarith only [mul_le_mul_of_nonneg_left cz e.1.le,co,mul_nonneg e.1.le o.cost_nonneg]

theorem Capped.design (m : Capped w P μ r R q) (p : Regular w P μ I B C) (t : F → D)
    (e : η ∈ Ioc (0 : ℝ) (1 / 2)) (o : 0 ≤ R) :
    ∃ z : Draw (Layer F E n), Design w P μ t r z ∧
      z.cost ≤ tableCost (Fintype.card F) (Fintype.card E) r n C η R := by
  obtain ⟨v,y,d,g⟩ := tables (n := n) w t r
  obtain ⟨u,j,k,h⟩ := m.sample g d e p.size o
  obtain ⟨z,l,c⟩ := m.correct g d j e p h
  have a := log_le_log (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr v.law.nonempty))
    (Nat.cast_le.mpr y)
  rw [Nat.cast_add,Nat.cast_one,Nat.cast_pow] at a
  exact ⟨z,l,c.trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left a e.1.le)) k)⟩

theorem Agree.of_letters {p : Fin n → Law E} {q : (Fin n → E) → ℝ} (l : 0 < n)
    (h : ∀ i : Fin n, ∀ g : E → ℝ,
      (∑ x, q x * g (x i)) = (p i).p.expect g) :
    Agree 1 q (tensor p).p.prob := by
  intro s k f b
  obtain ⟨t,j,_,m⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ s) k (by simpa)
  obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp m
  let g := fun x : E => f (fun _ => x)
  have e : f = fun x => g (x i) := funext fun x =>
    b (y := fun _ => x i) fun j' h' => congrArg x (Finset.mem_singleton.mp (j h'))
  rw [e]
  exact (h i g).trans (expect_letter p i g).symm

end Rati.Condensation.Law.Marginal

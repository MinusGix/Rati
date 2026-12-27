/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.LayerSample

/-!
# Moving the sampling error into the next layer

The correction preserves every prescribed moment inside every fine
word. The floor decreases toward one half and the ceiling is multiplied
by four. The remaining density therefore satisfies the same hypotheses.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal
open Real Set Rati.Learning

variable {E F D : Type} [Fintype E] [Fintype F] {n r : ℕ}
    {w : Law F} {P : F → Law E} {μ : Law E} {t : F → D} {U C I B x R : ℝ}
    {a b f : (Fin n → F) → (Fin n → E) → ℝ}
    {v u : Book F n}

theorem matched_law {q : (Fin n → F) → (Fin n → E) → ℝ}
    (d : ∀ i, Valid w t r (v.get i))
    (p : Mixture w P μ) (g : ∀ i, Agree r (q i) (block P i)) :
    Agree r (total v q) (μ.iid n).p.prob := by
  intro s h f j
  rw [total,combine_test]
  refine ((v.law.p.expect_congr fun i => ?_).trans (v.law.p.expect_const _))
  change ∑ y, combine (flatten (v.get i)) q y * f y = (μ.iid n).p.expect f
  rw [combine_test]
  refine Eq.trans ?_ (((d i).local_law h _ (j.tensor_expect P)).trans (p.mean_word f))
  exact ProbDist.expect_congr _ fun l => g _ h f j

theorem portion_law (d : ∀ i, Valid w t r (v.get i))
    (p : Mixture w P μ) (g : ∀ i, Portion μ (P ∘ i) r U R (a i) (b i)) :
    Agree r (total v (accepted P b)) (μ.iid n).p.prob :=
  matched_law d p fun i => (g i).moments

theorem matched_lift {q : (Fin n → F) → (Fin n → E) → ℝ} {ε : ℝ}
    (w' : Full w v) (d : ∀ i, Valid w t r (v.get i))
    (j : ∀ i, Valid w t r (u.get i)) (h : 0 ≤ ε) (p : Regular w P μ I B C)
    (g : ∀ i, Agree r (q i) (block P i))
    (l : ∀ y, |(total v q y - total u q y) / (μ.iid n).p y| ≤
      ε / liftCost r n C) :
    ∃ f : (Fin n → F) → (Fin n → E) → ℝ,
      (∀ i y, |f i y| ≤ ε) ∧ (∀ i, Centered (P ∘ i) r (f i)) ∧
        ∀ y, total v (accepted P f) y = total v q y - total u q y := by
  have r' : Agree r (total v q) (total u q) :=
    fun _ e k t' => (matched_law d p.mean g e k t').trans (matched_law j p.mean g e k t').symm
  have o : 0 < liftCost r n C := zero_lt_one.trans_le (lift_one p.size)
  have m (i y) : μ.p y / (P i).p y ≤ C :=
    (div_le_iff₀ ((P i).pos _)).mpr ((μ.p.le_one _).trans (p.lower _ _))
  obtain ⟨f,k,c,y⟩ := (r'.sub_centered (μ := μ)).lift p.mean p.size m
    (div_nonneg h o.le) l
  rw [div_mul_cancel₀ _ o.ne'] at k
  refine ⟨f,k,c,fun x => ?_⟩
  exact (w' (fun j => accepted P f j x)).trans ((y x).trans
    (mul_div_cancel₀ _ ((μ.iid n).pos x).ne'))

theorem portion_lift (w' : Full w v) (d : ∀ i, Valid w t r (v.get i))
    (j : ∀ i, Valid w t r (u.get i)) (h : 1 ≤ U) (p : Regular w P μ I B C)
    (g : ∀ i, Portion μ (P ∘ i) r U R (a i) (b i))
    (l : ∀ y, |(total v (accepted P b) y - total u (accepted P b) y) / (μ.iid n).p y| ≤
      allowance U / liftCost r n C) :
    ∃ f : (Fin n → F) → (Fin n → E) → ℝ,
      (∀ i y, |f i y| ≤ allowance U) ∧ (∀ i, Centered (P ∘ i) r (f i)) ∧
        ∀ y, total v (accepted P f) y = total v (accepted P b) y - total u (accepted P b) y :=
  matched_lift w' d j (allowance_spec h).1.le p (fun i => (g i).moments) l

theorem portion_next {ρ : Fin n → Law E} {a b f : (Fin n → E) → ℝ}
    (h : 1 ≤ U) (w : Remainder ρ r U a) (g : Portion μ ρ r U R a b)
    (k : ∀ y, |f y| ≤ allowance U) (e : Centered ρ r f) :
    Remainder ρ r (4*U) (fun y => 2*a y - b y + f y) := by
  refine ⟨fun y => ?_,fun s t v u => ?_⟩
  · obtain ⟨l,m⟩ := abs_le.mp (k y)
    obtain ⟨_,c,_,o⟩ := allowance_spec h
    obtain ⟨p,q⟩ := w.mem y
    obtain ⟨i,j⟩ := g.mem y
    constructor <;> linarith only [l,m,c,o,p,q,i,j,h]
  have r' := w.moments t v u
  have y := g.moments t v u
  have z := e t v u
  simp only [ProbDist.expect,← mul_assoc] at z
  simp only [two_mul,mul_add,mul_sub,add_mul,sub_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  linarith only [r',y,z]

omit [Fintype F] in
theorem total_next (w : ∀ y, total v (accepted P f) y =
    total v (accepted P b) y - total u (accepted P b) y)
    (a : (Fin n → F) → (Fin n → E) → ℝ) (y : Fin n → E) :
    total u (accepted P b) y +
      total v (accepted P (fun i x => 2 * a i x - b i x + f i x)) y =
        2 * total v (accepted P a) y := by
  have q : total v (accepted P (fun i x => 2 * a i x - b i x + f i x)) y =
      2 * total v (accepted P a) y - total v (accepted P b) y + total v (accepted P f) y := by
    simp only [total,combine,Draw.eval,Function.comp_def,accepted,two_mul,mul_add,mul_sub,
      ProbDist.expect_add,ProbDist.expect_sub]
  rw [q,w]
  ring

end Rati.Condensation.Law.Marginal

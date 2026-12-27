/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.SampleSubprobability
import Rati.Condensation.LiftDecomposition

/-!
# Exact correction using the part set aside

The frequent case uses a short list of tables. The infrequent
case uses the full distribution with a signed, bounded adjustment.
Both cases implement exactly the same small marginals.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal
open Real Set Rati.Learning

variable {E F D : Type} [Fintype E] [Fintype F] {n r : ℕ}
    {w : Law F} {P : F → Law E} {μ : Law E} {t : F → D} {η R C : ℝ}
    {a : (Fin n → F) → (Fin n → E) → ℝ}

abbrev Book (F : Type) (n : ℕ) := Draw (Table F n)

def total (v : Book F n) (b : (Fin n → F) → (Fin n → E) → ℝ) :=
  combine v (fun d => combine (flatten d) b)

def Full (w : Law F) (v : Book F n) :=
  ∀ f, v.eval (fun q => (flatten q).eval f) = (w.iid n).p.expect f

theorem Full.base {v : Book F n} (h : Full w v) (p : Mixture w P μ) (x) :
    total v (block P) x = (μ.iid n).p x :=
  (h (fun j => block P j x)).trans (p.words x)

omit [Fintype F] [Fintype E] in
theorem total_add (v : Book F n) (b c : (Fin n → F) → (Fin n → E) → ℝ) (x) :
    total v (fun h y => b h y + c h y) x = total v b x + total v c x := by
  simp only [total,combine,Draw.eval,Function.comp_def,ProbDist.expect_add]

variable {v u : Book F n}

theorem book_law (d : ∀ i, Valid w t r (v.get i))
    (p : Mixture w P μ) (m : ∀ h, Trim μ r η R (P ∘ h) (a h)) :
    Agree r (total v (accepted P a)) (fun x => (1 - η) * (μ.iid n).p x) := by
  intro s b f y
  rw [total,combine_test]
  exact (v.law.p.expect_congr fun i => (d i).accepted_law p m b f y).trans
    (v.law.p.expect_const _)

theorem reserve (e : η ∈ Ioc (0 : ℝ) (1 / 2)) (c : 1 ≤ C)
    (b : ∀ v y, μ.p y / (P v).p y ≤ C)
    (p : Mixture w P μ) (m : ∀ h, Trim μ r η R (P ∘ h) (a h))
    (d : ∀ i, Valid w t r (v.get i)) (g : Full w v)
    (j : ∀ i, Valid w t r (u.get i))
    (l : ∀ x, |(total v (accepted P a) x - total u (accepted P a) x) / (μ.iid n).p x| ≤
      η / 2 / liftCost r n C) :
    ∃ q : (Fin n → F) → (Fin n → E) → ℝ, (∀ h x, 0 ≤ q h x) ∧
      (∀ h, Agree r (q h) (fun x => η * block P h x)) ∧
      ∀ x, total u (accepted P a) x + total v q x = (μ.iid n).p x := by
  have h : Agree r (total v (accepted P a)) (total u (accepted P a)) :=
    fun _ y f z => (book_law d p m y f z).trans (book_law j p m y f z).symm
  have o : 0 < liftCost r n C := zero_lt_one.trans_le (lift_one c)
  obtain ⟨f,k,h',y⟩ := (h.sub_centered (μ := μ)).lift p c b
    (div_nonneg (half_pos e.1).le o.le) l
  rw [div_mul_cancel₀ _ o.ne'] at k
  let q := fun i x => block P i x * (1 - a i x + f i x)
  refine ⟨q,fun i x => mul_nonneg ((tensor _).p.nonneg _)
    (by linarith only [((m i).mem x).2,(abs_le.mp (k i x)).1]),?_,?_⟩
  · intro i s b' z a'
    have r' := (m i).moments b' z a'
    have c' := h' i b' z a'
    simp only [sub_mul,one_mul,Finset.sum_sub_distrib] at r'
    simp only [ProbDist.expect,← mul_assoc] at c'
    simp only [q,block,mul_add,mul_sub,mul_one,add_mul,sub_mul,Finset.sum_add_distrib,
      Finset.sum_sub_distrib]
    linarith only [r',c']
  intro x
  have A (i z) : accepted P a i z + q i z = block P i z + block P i z * f i z := by
    unfold accepted q
    ring
  have r' := total_add v (accepted P a) q x
  simp_rw [A] at r'
  rw [total_add,g.base p] at r'
  have Z : total v (fun h z => block P h z * f h z) x =
      total v (accepted P a) x - total u (accepted P a) x := by
    refine (g (fun h => block P h x * f h x)).trans ((y x).trans ?_)
    exact mul_div_cancel₀ _ ((μ.iid n).pos x).ne'
  linarith only [r',Z]

end Rati.Condensation.Law.Marginal

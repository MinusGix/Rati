/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.LayerCorrect

/-!
# Combining stages without revealing the fine label

A partial design represents a specified state distribution.
It already has the desired small marginals in every public row.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal
open Real Set Rati.Learning

variable {E F D : Type} [Fintype E] [Fintype F] {n r : ℕ}
    {w : Law F} {P : F → Law E} {μ : Law E} {t : F → D} {U C I B x R : ℝ}
    {a b f : (Fin n → F) → (Fin n → E) → ℝ}
    {v u : Book F n}

structure Represents (w : Law F) (P : F → Law E) (t : F → D) (r : ℕ)
    (q : (Fin n → E) → ℝ) (d : Draw (Layer F E n)) : Prop where
  valid : ∀ i, Valid w t r (d.get i).1 ∧ Correct P r (d.get i).2
  source : ∀ g, d.eval (fun l => output l g) = ∑ x, q x * g x

theorem from_matched {q : (Fin n → F) → (Fin n → E) → ℝ}
    (j : ∀ i, Valid w t r (u.get i))
    (e : ∀ i y, 0 ≤ q i y)
    (g : ∀ i, Agree r (q i) (block P i)) :
    ∃ d, Represents w P t r (total u q) d ∧ d.cost ≤ log u.size := by
  obtain ⟨a',v',w'⟩ := layer (P := P) (r := r) (a := q) zero_lt_one e
    (fun i => by simpa only [one_mul] using g i)
  refine ⟨u.map (fun z => (z,a')),⟨fun i => ⟨j i,v'⟩,fun x => ?_⟩,u.cost_bound⟩
  exact (one_mul _).symm.trans (w' u x)

theorem from_book (j : ∀ i, Valid w t r (u.get i))
    (e : ∀ i y, 0 ≤ b i y)
    (g : ∀ i, Agree r (accepted P b i) (block P i)) :
    ∃ d, Represents w P t r (total u (accepted P b)) d ∧ d.cost ≤ log u.size :=
  from_matched j (fun i y => mul_nonneg ((tensor _).p.nonneg _) (e i y)) g

variable {q j o : (Fin n → E) → ℝ} {d k : Draw (Layer F E n)}

theorem Represents.blend {a : ℝ} (h : a ∈ Ioo (0 : ℝ) 1)
    (m : Represents w P t r q d) (l : Represents w P t r j k)
    (e : ∀ y, a * q y + (1 - a) * j y = o y) :
    ∃ f, Represents w P t r o f ∧ f.cost ≤ log 2 + (a * d.cost + (1 - a) * k.cost) := by
  refine ⟨d.mix k h,⟨Draw.mix_all d k h
    (p := fun x => Valid w t r x.1 ∧ Correct P r x.2) m.valid l.valid,?_⟩,?_⟩
  · intro g
    rw [Draw.mix_eval,m.source,l.source,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ => by linarith only [congrArg (· * g y) (e y)]
  exact d.mix_cost_le k h

theorem Represents.mix (m : Represents w P t r q d) (l : Represents w P t r j k)
    (e : ∀ y, q y + j y = 2 * o y) :
    ∃ f, Represents w P t r o f ∧ f.cost ≤ log 2 + (d.cost + k.cost) / 2 := by
  obtain ⟨f,u,v⟩ := m.blend (a := 1/2) (o := o) (by constructor <;> norm_num) l
    (fun y => by linarith only [e y])
  exact ⟨f,u,by linarith only [v]⟩

theorem Represents.finish (a : Represents w P t r (μ.iid n).p.prob d) : Design w P μ t r d :=
  ⟨a.valid,a.source⟩

theorem halve (p : Regular w P μ I B C) (s : Scale n r x) (h : 1 ≤ U)
    (w' : Full w v) (d' : ∀ i, Valid w t r (v.get i))
    (j : ∀ i, Remainder (P ∘ i) r U (a i)) :
    ∃ (d : Draw (Layer F E n)) (b : (Fin n → F) → (Fin n → E) → ℝ)
        (q : (Fin n → E) → ℝ),
      Represents w P t r q d ∧
      d.cost ≤ stageCost (Fintype.card E) n r C U (threshold n I B C x U) ∧
      (∀ i, Remainder (P ∘ i) r (4*U) (b i)) ∧
      ∀ y, q y + total v (accepted P b) y = 2 * total v (accepted P a) y := by
  choose g l using fun i => (j i).portion (μ := μ) s h p.size
    (fun j => p.lower (i j)) (fun j => p.info (i j)) (fun j => p.bound (i j))
  obtain ⟨u,r',c,m⟩ := sample_portion h p.size (exp_pos _).le p.mean w' d' j l
  obtain ⟨f,k,e,z⟩ := portion_lift w' d' r' h p l m
  obtain ⟨d,y,b⟩ := from_book (P := P) (b := g) r' (fun i x => ((l i).mem x).1)
    (fun i => (l i).moments)
  exact ⟨d,_,_,y,b.trans c,fun i => portion_next h (j i) (l i) (k i) (e i),total_next z a⟩

end Rati.Condensation.Law.Marginal

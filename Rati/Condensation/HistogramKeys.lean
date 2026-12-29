/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.HistogramBound
import Rati.Learning.StationaryRatio

/-!
# Two categorical laws that separate all histograms at every length

The reference law is uniform. In the second law the unnormalized
weight of each letter is a different prime. At fixed length the
likelihood ratio is proportional to the product of these weights.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Histogram
open Real Set Rati.Learning Law ProbDist

variable {E : Type} [Fintype E] {n : ℕ}

/-- This grouping works at zero probabilities as well. -/
theorem group (w : Sample E n) (P : ProbDist E ℝ) :
    P.iid n w = ∏ a, P a ^ (counts n w a).val := by
  classical
  rw [ProbDist.iid_apply,← Finset.prod_fiberwise Finset.univ w (fun i => P (w i))]
  apply Finset.prod_congr rfl
  intro a _
  have e : (∏ i ∈ Finset.univ.filter (fun i => w i = a), P (w i)) =
      ∏ _i ∈ Finset.univ.filter (fun i => w i = a), P a :=
    Finset.prod_congr rfl fun i hi => congrArg P (Finset.mem_filter.mp hi).2
  rw [e,Finset.prod_const]
  simp [counts]

/-- The same two tests can be used for every block length. -/
def Separates (P Q : ProbDist E ℝ) : Prop :=
  (∀ e, 0 < P e) ∧ ∀ n (w v : Sample E n),
    Q.iid n w / P.iid n w = Q.iid n v / P.iid n v → counts n w = counts n v

omit [Fintype E] in
theorem multiplicity (f : E → ℕ) (prime : ∀ e, Nat.Prime (f e)) (inj : Function.Injective f)
    (w : Sample E n) (a : E) :
    (∏ i, f (w i)).factorization (f a) = (counts n w a).val := by
  classical
  rw [Nat.factorization_prod_apply (fun i _ => (prime (w i)).ne_zero)]
  simp_rw [fun x => (prime x).factorization,Finsupp.single_apply,inj.eq_iff]
  simp [counts,eq_comm]

variable [Nonempty E]

theorem prime_tests (f : E → ℕ) (prime : ∀ e, Nat.Prime (f e)) (inj : Function.Injective f) :
    ∃ Q : ProbDist E ℝ, (∀ e, 0 < Q e) ∧
      (∀ e, Q e = (f e : ℝ) / ∑ a, (f a:ℝ)) ∧ Separates ProbDist.uniform Q := by
  let g := fun e => (f e : ℝ)
  have pos (e) : 0 < g e := Nat.cast_pos.mpr (prime e).pos
  have u : 0 < ∑ e, g e := Finset.sum_pos (fun e _ => pos e) Finset.univ_nonempty
  let Q := ofNonnegWeights g (fun e => (pos e).le) u
  have hp (e : E) : (0:ℝ) < ProbDist.uniform e := by rw [uniform_apply]; positivity
  refine ⟨Q,fun e => div_pos (pos e) u,fun _ => rfl,hp,fun n w v eq => ?_⟩
  have b (y : Sample E n) : Q.iid n y = (↑(∏ i, f (y i)) : ℝ) / (∑ e, g e)^n := by
    simp [Q,ProbDist.iid_apply,Finset.prod_div_distrib,g]
  have c : (ProbDist.uniform (R:=ℝ)).iid n v = ProbDist.uniform.iid n w := by
    simp [ProbDist.iid_apply]
  have a : (0:ℝ) < ProbDist.uniform.iid n w := by
    rw [ProbDist.iid_apply]
    exact Finset.prod_pos fun i _ => hp (w i)
  rw [c,div_left_inj₀ a.ne',b,b,div_left_inj₀ (pow_pos u n).ne'] at eq
  have m : ∏ i, f (w i) = ∏ i, f (v i) := by exact_mod_cast eq
  funext e
  apply Fin.ext
  rw [← multiplicity f prime inj,← multiplicity f prime inj,m]

theorem tests (E : Type) [Fintype E] [Nonempty E] :
    ∃ Q : ProbDist E ℝ, (∀ e, 0 < Q e) ∧ Separates ProbDist.uniform Q := by
  let f := fun e => Infinite.natEmbedding Nat.Primes (Fintype.equivFin E e).val
  have h : Function.Injective f :=
    (Infinite.natEmbedding Nat.Primes).injective.comp
      (Fin.val_injective.comp (Fintype.equivFin E).injective)
  obtain ⟨Q,p,_,s⟩ := prime_tests (fun e => (f e).val) (fun e => (f e).property)
    (Subtype.val_injective.comp h)
  exact ⟨Q,p,s⟩

end Rati.Condensation.TwoReader.Histogram

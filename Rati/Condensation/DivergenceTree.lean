/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.DivergenceMessage
import Rati.Condensation.DivergenceWindow

/-!
# Adaptive permutations of product references

Relabel each letter by a permutation chosen from the message
and the preceding original letters. Relative entropy adds along
the tree. If the relabelings preserve the source then every
likelihood window has exactly its original product probability.
-/

noncomputable section
namespace Rati.Condensation.Law.Relative
open Real Set Rati.Learning

open Local Marginal

variable {E F S : Type} [Fintype E] [Fintype F] {n : ℕ}

theorem telescope (g : Finset (Fin n) → ℝ) :
    ∑ i : Fin n, (g (insert i (Finset.Iio i)) - g (Finset.Iio i)) =
      g Finset.univ - g ∅ := by
  let A := fun k : ℕ => Finset.univ.filter (fun i : Fin n => i.val < k)
  have a : A n = Finset.univ := by ext; simp [A]
  have b : A 0 = ∅ := by simp [A]
  have e (i : Fin n) : A i.val = Finset.Iio i := by
    ext j
    simp only [A,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_Iio,Fin.lt_def]
  have l (i : Fin n) : A (i.val+1) = insert i (Finset.Iio i) := by
    ext j
    simp only [A,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,
      Finset.mem_Iio,Fin.ext_iff,Fin.lt_def]
    omega
  have d := Fin.sum_univ_eq_sum_range (fun j => g (A (j+1)) - g (A j)) n
  rw [Finset.sum_range_sub (fun j => g (A j)),a,b] at d
  simpa only [l,e] using d

/-- The full set of letters strictly before a given position. -/
abbrev prefixData (E S : Type) (i : Fin n) := (↥(Finset.Iio i) → E) × S

variable (τ : (i : Fin n) → prefixData E S i → E ≃ E) (P : Law E)

def triangular (a : S) : (Fin n → E) ≃ (Fin n → E) :=
  Equiv.ofBijective (fun x i => τ i (atSet id (Finset.Iio i) x,a) (x i)) (by
    apply Finite.injective_iff_bijective.mp
    intro x y h
    funext i
    induction i using Fin.strong_induction_on with
    | h i ih =>
      have b : atSet id (Finset.Iio i) x = atSet id (Finset.Iio i) y :=
        funext fun j => ih _ (Finset.mem_Iio.mp j.property)
      have t := congrFun h i
      dsimp only at t
      rw [b] at t
      exact (τ i _).injective t)

def permuted (σ : E ≃ E) : Law E where
  p := {
    prob := fun x => P.p (σ x)
    nonneg := fun _ => P.p.nonneg _
    sum_eq_one := (Equiv.sum_comp σ P.p.prob).trans P.p.sum_eq_one }
  pos := fun _ => P.pos _

def reference (a : S) := permuted (P.iid n) (triangular τ a)

theorem window_tree (μ : Law E) (a : S) (α : ℝ)
    (g : ∀ i h x, μ.p (τ i h x) = μ.p x) :
    windowMass (reference τ P a) (μ.iid n) α = windowMass (P.iid n) (μ.iid n) α := by
  refine window_permute _ _ _ (triangular τ a) (fun x => ?_) (fun _ => rfl)
  rw [iid_apply,iid_apply]
  exact Finset.prod_congr rfl fun i _ => g i (atSet id (Finset.Iio i) x,a) (x i)

theorem chain (ν : Law F) (z : F → Fin n → E) (s : F → S) :
    ν.p.expect (fun v => divergence (ν.posterior z s (s v)) (reference τ P (s v)).p.prob) =
      ∑ i, ν.p.expect (fun v => divergence (ν.posterior (fresh z i)
        (reveal z s (Finset.Iio i)) (reveal z s (Finset.Iio i) v))
        (permuted P (τ i (reveal z s (Finset.Iio i) v))).p.prob) := by
  have b := telescope (fun A => ν.given (atSet z A) s)
  simp only [step,add_sub_cancel_right,Local.all,Local.empty,sub_zero] at b
  let κ := fun i a => permuted P (τ i a)
  have c (i) := expected ν (fresh z i) (reveal z s (Finset.Iio i)) (κ i)
  rw [expected]
  simp_rw [show ∀ i v, permuted P (τ i (reveal z s (Finset.Iio i) v)) =
    κ i (reveal z s (Finset.Iio i) v) from fun _ _ => rfl,c]
  rw [Finset.sum_sub_distrib,b,← expect_partial]
  refine congrArg (· - ν.given z s) (ν.p.expect_congr fun v => ?_)
  change -log (∏ i, P.p (triangular τ (s v) (z v) i)) = _
  rw [log_prod (fun i _ => (P.pos _).ne'),← Finset.sum_neg_distrib]
  rfl

end Rati.Condensation.Law.Relative

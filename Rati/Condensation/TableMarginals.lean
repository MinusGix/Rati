/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ProductView
import Rati.Condensation.SparseTables
import Rati.Condensation.TrimLikelihood
import Rati.Condensation.MarginalLift

/-!
# State marginals in a thinned table

Averaging the trimmed likelihood through a single valid table
already gets every required state marginal exactly right.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal
open Real Set Rati.Learning

variable {E F D : Type} [Fintype E] [Fintype F] {n r : ℕ}
    {w : Law F} {P : F → Law E} {μ : Law E} {t : F → D} {η R : ℝ}

def combine {X Y : Type*} (d : Draw X) (b : X → Y → ℝ) (y : Y) :=
  d.eval (fun x => b x y)

theorem combine_test {X Y : Type*} [Fintype Y] (d : Draw X) (b : X → Y → ℝ)
    (u : Y → ℝ) :
    ∑ y, combine d b y * u y = d.eval (fun x => ∑ y, b x y * u y) := by
  simp only [combine,Draw.eval,ProbDist.expect,Function.comp_apply,Finset.sum_mul,
    Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

def block (P : F → Law E) (h : Fin n → F) (x : Fin n → E) := (tensor (P ∘ h)).p x

def accepted (P : F → Law E) (a : (Fin n → F) → (Fin n → E) → ℝ)
    (h : Fin n → F) (x : Fin n → E) := block P h x * a h x

theorem Mixture.mean_word (p : Mixture w P μ) (u : (Fin n → E) → ℝ) :
    (w.iid n).p.expect (fun h => (tensor (P ∘ h)).p.expect u) = (μ.iid n).p.expect u := by
  have e := combine_test (Draw.ofLaw (w.iid n)) (block P) u
  exact e.symm.trans (Finset.sum_congr rfl fun x _ => congrArg (· * u x) (p.words x))

variable {a : (Fin n → F) → (Fin n → E) → ℝ} {d : Table F n}

theorem Valid.accepted_law (v : Valid w t r d)
    (p : Mixture w P μ) (m : ∀ h, Trim μ r η R (P ∘ h) (a h)) :
    Agree r (combine (flatten d) (accepted P a)) (fun x => (1 - η) * (μ.iid n).p x) := by
  intro s b f u
  have g (h) : ∑ x, accepted P a h x * f x =
      (1 - η) * (tensor (P ∘ h)).p.expect f := by
    refine ((m h).moments b f u).trans ?_
    simp only [ProbDist.expect,Finset.mul_sum,mul_assoc]
  rw [combine_test]
  simp_rw [g]
  have l : (flatten d).eval (fun h => (tensor (P ∘ h)).p.expect f) = (μ.iid n).p.expect f :=
    (v.local_law b _ (u.tensor_expect P)).trans (p.mean_word f)
  unfold Draw.eval at l ⊢
  simp only [Function.comp_def,ProbDist.expect_const_mul] at l ⊢
  rw [l]
  simp only [ProbDist.expect,Finset.mul_sum,mul_assoc]

omit [Fintype F] in
theorem accepted_bound (d : Table F n)
    (m : ∀ h, Trim μ r η R (P ∘ h) (a h)) (x : Fin n → E) :
    combine (flatten d) (accepted P a) x ∈ Icc 0 (R * (μ.iid n).p x) := by
  exact ⟨Finset.sum_nonneg fun i _ => mul_nonneg ((flatten d).law.p.nonneg i)
    (mul_nonneg ((tensor _).p.nonneg _) ((m _).mem x).1),
    ((flatten d).law.p.expect_mono (f := fun i => accepted P a ((flatten d).get i) x)
      (fun i => (m _).cap x)).trans_eq ((flatten d).law.p.expect_const _)⟩

end Rati.Condensation.Law.Marginal

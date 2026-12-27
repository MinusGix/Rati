/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ConditionalCopies
import Rati.Condensation.ShuffleTests

/-!
# Entropy and the price of a visible tag

A disjoint union can have a different public alphabet in each
summand. The tag is observable and its entropy is paid once.
-/

noncomputable section
namespace Rati.Condensation.Law
open Real Set Rati.Learning

variable {K X Q T F : Type} [Fintype K] [Fintype F]
  {B S : K → Type} [∀ i, Fintype (B i)] (w : Law K) (σ : ∀ i, Law (B i))

def tagged (s : ∀ k, B k → S k) (a : Σ k, B k) : Σ k, S k := ⟨a.1,s a.1 a.2⟩

omit [Fintype K] [∀ i, Fintype (B i)] in
theorem tagged_factors {y : (Σ i, B i) → X} {s : ∀ k, B k → S k}
    (h : ∀ k, Function.FactorsThrough (fun a => y ⟨k, a⟩) (s k)) :
    Function.FactorsThrough y (tagged s) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ e
  have u : i = j := congrArg Sigma.fst e
  subst j
  exact h i (by simpa [tagged] using e)

theorem tagged_H (s : ∀ k, B k → S k) :
    (w.compound σ).H (tagged s) = w.H id + w.p.expect (fun i => (σ i).H (s i)) := by
  have h := w.compound_given σ (tagged s)
  have g (k) : (σ k).H (fun a => tagged s ⟨k, a⟩) = (σ k).H (s k) :=
    (σ k).H_congr (by simp [tagged])
  simp_rw [g] at h
  have b : (w.compound σ).H (fun a => (tagged s a,a.1)) = (w.compound σ).H (tagged s) :=
    (w.compound σ).H_congr fun _ _ =>
      ⟨fun t => (Prod.mk.inj t).1,fun t => Prod.ext t (congrArg (@Sigma.fst K S) t)⟩
  rw [given,b,show (w.compound σ).H Sigma.fst = w.H id from (w.compound_fst σ).H id] at h
  exact sub_eq_iff_eq_add'.mp h

theorem tagged_given (x : (Σ i, B i) → X) (s : ∀ k, B k → S k) :
    (w.compound σ).given x (tagged s) =
      w.p.expect (fun i => (σ i).given (fun a => x ⟨i,a⟩) (s i)) := by
  have r : (w.compound σ).given x (tagged s) =
      (w.compound σ).given x (fun a => (tagged s a,a.1)) :=
    (w.compound σ).given_congr _ fun _ _ =>
      ⟨fun t => Prod.ext t (congrArg (@Sigma.fst K S) t),fun t => (Prod.mk.inj t).1⟩
  rw [r,compound_given_pair]
  exact w.p.expect_congr fun k => (σ k).given_congr _ (by simp [tagged])

theorem split_H {μ : Law F} {e : (Σ i, B i) → F} (h : (w.compound σ).Push μ e)
    {t : F → T} (d : ∀ a b, t (e a) = t (e b) ↔ a.1 = b.1) :
    w.H id = μ.H t := by
  rw [← h.H]
  exact ((w.compound_fst σ).H id).symm.trans ((w.compound σ).H_congr fun a b => (d a b).symm)

theorem split_given {μ : Law F} {e : (Σ i, B i) → F} (h : (w.compound σ).Push μ e)
    {t : F → T} (d : ∀ a b, t (e a) = t (e b) ↔ a.1 = b.1) (x : F → X) (q : F → Q) :
    w.p.expect (fun i => (σ i).given (fun a => x (e ⟨i,a⟩)) (fun a => q (e ⟨i,a⟩))) =
      μ.given x (fun a => (q a,t a)) := by
  rw [← h.given]
  exact (w.compound_given_pair σ (x ∘ e) (q ∘ e)).symm.trans
    ((w.compound σ).given_congr _ (by simp [d]))

theorem given_loss_le_entropy (μ : Law F) (x : F → X) (q : F → Q) (t : F → T) :
    μ.given x q - μ.H t ≤ μ.given x (fun a => (q a,t a)) := by
  have h : μ.H (fun i => (x i,q i)) ≤ μ.H (fun i => (x i,q i,t i)) :=
    μ.H_mono fun _ _ a => congrArg (fun w => (w.1,w.2.1)) a
  unfold given
  linarith only [h,μ.H_pair_le q t]

theorem sum_expect {I : Type} [Fintype I] (x : I → K → ℝ) :
    (∑ i, w.p.expect (x i)) = w.p.expect (fun a => ∑ i, x i a) := by
  simp only [ProbDist.expect,Finset.mul_sum]
  rw [Finset.sum_comm]

end Rati.Condensation.Law

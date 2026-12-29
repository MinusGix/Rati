/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.ParityFittedOverhead
import Rati.Condensation.ParityFittedMean

/-!
# A deterministic table on one set of equally noisy words

The law within the set is arbitrary. An input with no disagreements
gets the original bit on both sides. The other sets use the auxiliary
trial and its deterministic cover.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Fitted
open Real Set TwoReader Masks Rati.Learning Law ProbDist
open Universal

variable {n : ℕ} {u t c : ℝ}

def errors (i : Bool) (w b : Input n) := ∑ j, bitLoss i (w j) (b j)

def Layer (n : ℕ) (u t r : ℝ) : Prop :=
  ∀ {A : Type} [Fintype A] (μ : Law A) (z : A → Input n),
    (∀ a, frequency (z a) = u) →
    ∃ s : A → Input n, μ.H s ≤ n*r + fee n ∧
      ∀ i, μ.p.expect (fun a => errors i (z a) (s a)) ≤ n*t

theorem Fit.layer (g : Fit u t) (hn : 0 < n) : Layer n u t (price u t) := by
  intro A _ μ z count
  have eq (a : A) : (n : ℝ) * u = CountSimulation.count (pattern (z a)) := by
    rw [← count a,by_count _ hn]
  obtain ⟨f,h,c⟩ := μ.decision_word (fun a j => g.row (z a j)) g.guess
    (fun i a j => bitLoss i (z a j))
    (fun i a j b => by unfold bitLoss miss; split <;> simp)
    z (fun i a j => by simp [bitLoss,miss])
  refine ⟨f,h.trans_eq ?_,fun i => (c i).trans_eq ?_⟩
  · have hb : Fintype.card BitPair = 4 := by decide
    simp_rw [fun a => g.price_word (z a) (eq a)]
    rw [expect_const,hb,Fintype.card_bool]
    rfl
  simp_rw [fun a => g.loss_word (z a) (eq a) i]
  rw [expect_const]

theorem exact_layer (hn : 0 < n) : Layer n 0 0 (price 0 0) := by
  intro A _ μ z h
  have agree (a : A) (j : Fin n) : (z a j).1 = (z a j).2 := by
    have he : (different (z a)).card = 0 := by
      have hh := by_count (z a) hn
      rw [h,mul_zero,CountSimulation.count_eq] at hh
      exact_mod_cast hh.symm
    have no : j ∉ different (z a) := by simp [Finset.card_eq_zero.mp he]
    simpa [different,pattern] using no
  refine ⟨z,?_,fun i => ?_⟩
  · have finer : Function.FactorsThrough z (fun a j => (z a j).1) := by
      intro a b eq
      funext j
      exact Prod.ext (congrFun eq j) (by rw [← agree,← agree]; exact congrFun eq j)
    refine (μ.H_mono finer).trans ((μ.H_card _).trans ?_)
    have hp : price 0 0 = log 2 := by norm_num [price,cap,crossEntropy]
    rw [hp,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat,log_pow]
    exact le_add_of_nonneg_right (fee_nonneg hn)
  simp [errors,bitLoss,miss,expect]

theorem layer (hn : 0 < n) (hc : c ∈ Ioc (0 : ℝ) (1 / 2)) (hu : u ∈ Icc (0 : ℝ) 1) :
    Layer n u (c*u) (price u (c*u)) := by
  rcases hu.1.eq_or_lt with e|e
  · rw [← e,mul_zero]
    exact exact_layer hn
  obtain ⟨g⟩ := fit hu.2 (mul_pos hc.1 e) (by nlinarith only [e,hc.2])
  exact g.layer hn

end Rati.Condensation.NoisyParity.Words.Fitted

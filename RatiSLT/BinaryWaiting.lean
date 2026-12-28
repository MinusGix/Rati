/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.BinaryStream
import Rati.Learning.FirstPassage
import Rati.Learning.StreamDeadlines

/-!
# Waiting times under independent binary experiments

The probability of still waiting for a prefix event has a natural
scale given by the KL divergence from the fair law to the actual
experiment. We use natural logarithms throughout.
-/

noncomputable section
namespace Rati.SLT.BinaryEvidence.Waiting

open Rati.Learning Classification BinaryRegression DiscountProbe MeasureTheory Filter Set

def tail (u : ℕ → ℝ) (E : Events) (n : ℕ) :=
  (streamLaw u).real {s | (n : WithTop ℕ) < PrefixEvent.first E s}

def info (u : ℕ → ℝ) (n : ℕ) := ∑ i ∈ Finset.range n, (u i) ^ 2

def cost (u : ℕ → ℝ) (n : ℕ) := ∑ i ∈ Finset.range n, Real.log (Real.cosh (u i))

def total (u : ℕ → ℝ) (n : ℕ) (a : Row n) := ∑ i : Fin n, u i * sign (a i)

variable {u v : ℕ → ℝ} {n k : ℕ} {E : Events}

theorem tail_eq (u : ℕ → ℝ) (E : Events) (n : ℕ) :
    tail u E n = (truth u n).chance (fun a => ¬ PrefixEvent.byTime E n a) := by
  refine Eq.trans ?_ (stream_chance u n {a | ¬ PrefixEvent.byTime E n a})
  unfold tail
  congr 1
  ext s
  exact not_le.symm.trans (not_congr (PrefixEvent.first_le E s n))

theorem tail_deadline (u : ℕ → ℝ) (E : Events) (n : ℕ) :
    tail u E n = 1 - (streamLaw u).real (PrefixEvent.deadline E n) := by
  have he : {s | (n : WithTop ℕ) < PrefixEvent.first E s} = (PrefixEvent.deadline E n)ᶜ := by
    ext s
    exact not_le.symm.trans (not_congr (PrefixEvent.first_le E s n))
  have hm : MeasurableSet (PrefixEvent.deadline E n) :=
    (ProbDist.measurable_prefix n) MeasurableSet.of_discrete
  rw [tail, he, measureReal_compl hm, probReal_univ]

theorem tail_limit (u : ℕ → ℝ) (E : Events) :
    Tendsto (tail u E) atTop (nhds (1 - (streamLaw u).real (PrefixEvent.ever E))) := by
  simp_rw [show tail u E = _ from funext (tail_deadline u E)]
  exact tendsto_const_nhds.sub (PrefixEvent.deadline_limit E (streamLaw u))

theorem info_eq (u : ℕ → ℝ) (n : ℕ) : info u n = strength (fun i : Fin n => u i) :=
  (Fin.sum_univ_eq_sum_range (fun i => u i ^ 2) n).symm

theorem cost_eq (u : ℕ → ℝ) (n : ℕ) :
    cost u n = klDiv (truth 0 n) (truth u n) := by
  simp only [cost, truth, kl_eq, Pi.zero_apply, kl_choice]
  exact (Fin.sum_univ_eq_sum_range (fun i => Real.log (Real.cosh (u i))) n).symm

theorem cost_le (u : ℕ → ℝ) (n : ℕ) : cost u n ≤ info u n / 2 := by
  rw [cost_eq, info_eq, truth, truth]
  have h := kl_global (0 : Fin n → ℝ) (fun i => u i)
  rw [sub_zero] at h
  exact h

theorem cost_ge (hu : ∀ i, |u i| ≤ 1) (n : ℕ) : curvature * info u n ≤ cost u n := by
  rw [info_eq, cost_eq]
  have h := (kl_bounds (u := (0 : Fin n → ℝ)) (v := fun i => u i)
    (by simp) (fun i => hu i)).1
  rw [sub_zero] at h
  exact h

theorem total_log (u : ℕ → ℝ) (a : Row n) :
    Real.log (truth u n a) - Real.log (truth 0 n a) = total u n a - cost u n := by
  rw [cost_eq]
  have he := BinaryRegression.log_ratio (0 : Fin n → ℝ) (fun i => u i) a
  simp only [sub_zero, projection, Pi.zero_apply, Real.tanh_zero] at he
  exact he

theorem total_plus (u v : ℕ → ℝ) (a : Row n) :
    total (u+v) n a = total u n a + total v n a := by
  simp only [total, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem truth_ratio (u v : ℕ → ℝ) (a : Row n) :
    truth u n a = Real.exp (total (u-v) n a + cost v n - cost u n) * truth v n a := by
  have he := total_plus (u-v) v a
  rw [sub_add_cancel] at he
  have hp (w : ℕ → ℝ) : 0 < truth w n a := law_pos _ _
  refine Real.log_injOn_pos (hp u) (mul_pos (Real.exp_pos _) (hp v)) ?_
  change Real.log (truth u n a) = Real.log (Real.exp _ * truth v n a)
  rw [Real.log_mul (Real.exp_pos _).ne' (hp v).ne', Real.log_exp]
  linarith only [total_log u a, total_log v a, he]

end Rati.SLT.BinaryEvidence.Waiting

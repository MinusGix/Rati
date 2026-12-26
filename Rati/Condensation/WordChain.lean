/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.WordEntropy
import Rati.Condensation.ProductEntropy

/-!
# A randomly sampled coordinate and the entropy chain rule
-/

noncomputable section
namespace Rati.Condensation.Law
open Real Set Rati.Learning

variable {E X Y Z S : Type} [Fintype E] {n : ℕ} (μ : Law E)
    (x : Fin n → E → X) (s : E → S)

/-- The label and the prefix of length k, padded on the right. -/
def history (k : ℕ) (w : E) :=
  (s w, fun j : Fin n => if j.val < k then some (x j w) else none)

omit [Fintype E] in
theorem history_eq (k : ℕ) (w v : E) :
    history x s k w = history x s k v ↔
      s w = s v ∧ ∀ j : Fin n, j.val < k → x j w = x j v := by
  simp only [history,Prod.mk.injEq,funext_iff]
  refine and_congr_right fun _ => ⟨fun h j lt => ?_,fun h j => ?_⟩
  · simpa [lt] using h j
  by_cases l : j.val < k
  · simp [l,h j l]
  simp [l]

omit [Fintype E] in
theorem history_mono {y : Fin n → E → Y} (h : ∀ i, Function.FactorsThrough (x i) (y i))
    (k : ℕ) : Function.FactorsThrough (history x s k) (history y s k) := by
  intro a b e
  rw [history_eq] at e ⊢
  exact ⟨e.1,fun i le => h i (e.2 i le)⟩

private theorem next_entropy (i : Fin n) :
    μ.given (x i) (history x s i.val) =
      μ.H (history x s (i.val+1)) - μ.H (history x s i.val) := by
  rw [given]
  refine congrArg (· - _) (μ.H_congr fun a b => ?_)
  rw [Prod.mk.injEq,history_eq,history_eq]
  refine ⟨fun h => ⟨h.2.1,fun j lt => ?_⟩,fun h =>
    ⟨h.2 i (Nat.lt_succ_self _),h.1,fun j lt => h.2 j (Nat.lt_succ_of_lt lt)⟩⟩
  rcases (Nat.lt_succ_iff.mp lt).eq_or_lt with e|l
  · rw [Fin.ext e,h.1]
  exact h.2.2 j l

/-- Conditional chain rule for a word. -/
theorem given_chain :
    (∑ i, μ.given (x i) (history x s i.val)) = μ.given (fun w i => x i w) s := by
  have a : μ.H (history x s 0) = μ.H s := μ.H_congr (by simp [history_eq])
  have b : μ.H (history x s n) = μ.H (fun w => ((fun i => x i w),s w)) := by
    apply μ.H_congr
    intro u v
    simp [history_eq,funext_iff,and_comm]
  simp_rw [next_entropy]
  rw [Fin.sum_univ_eq_sum_range (fun i => μ.H (history x s (i+1)) - μ.H (history x s i)),
    Finset.sum_range_sub (fun i => μ.H (history x s i)),b,a,given]

/-- A uniformly chosen position. -/
def position (n : ℕ) [NeZero n] : Law (Fin n) where
  p := ProbDist.uniform
  pos i := by rw [ProbDist.uniform_apply]; positivity

/-- Conditioning also on the independent tag averages the conditional
entropies of the labelled experiments. -/
theorem prod_given_tag {K : Type} [Fintype K] (ν : Law K)
    (y : E × K → Y) (z : E × K → Z) :
    (μ.prod ν).given y (fun w => (z w,w.2)) =
      ∑ i, ν.p i * μ.given (fun w => y (w,i)) (fun w => z (w,i)) := by
  have eq : (μ.prod ν).H (fun w => (y w,z w,w.2)) =
      (μ.prod ν).H (fun w => ((y w,z w),w.2)) :=
    (μ.prod ν).H_congr (by simp [and_assoc])
  have h : (μ.prod ν).given y (fun w => (z w,w.2)) =
      (μ.prod ν).given (fun w => (y w,z w)) Prod.snd -
      (μ.prod ν).given z Prod.snd := by
    rw [given,given,given,eq]
    ring
  rw [h,prod_given_snd,prod_given_snd,← Finset.sum_sub_distrib]
  simp only [given,mul_sub]

variable [NeZero n]

/-- In the product space the last coordinate records the chosen position. -/
theorem sampled_given (y : E × Fin n → Y) (z : E × Fin n → Z) :
    n * (μ.prod (position n)).given y (fun w => (z w,w.2)) =
      ∑ i, μ.given (fun w => y (w,i)) (fun w => z (w,i)) := by
  let ν := position n
  rw [prod_given_tag,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have k : ν.p i = (n : ℝ)⁻¹ := by simp [ν,position,ProbDist.uniform_apply]
  rw [k,← mul_assoc,mul_inv_cancel₀ (by exact_mod_cast NeZero.ne n),one_mul]

/-- Reveal the past of the joint report to the auxiliary. -/
def sampledHistory (w : E × Fin n) := (history x s w.2.val w.1,w.2)

theorem sampled_chain :
    n * (μ.prod (position n)).given (fun w => x w.2 w.1) (sampledHistory x s) =
      μ.given (fun w i => x i w) s := by
  unfold sampledHistory
  rw [sampled_given]
  exact μ.given_chain x s

theorem sampled_le {y : Fin n → E → Y} (h : ∀ i, Function.FactorsThrough (y i) (x i)) :
    n * (μ.prod (position n)).given (fun w => y w.2 w.1) (sampledHistory x s) ≤
      μ.given (fun w i => y i w) s := by
  unfold sampledHistory
  rw [sampled_given,← μ.given_chain y s]
  exact Finset.sum_le_sum fun i _ => μ.given_le _ (history_mono y s h i.val)

variable {F : Type} [Fintype F] {ν : Law F}

theorem sample_push (p : Fin n → E → F) (h : ∀ i, μ.Push ν (p i)) :
    (μ.prod (position n)).Push ν (fun w => p w.2 w.1) := by
  classical
  intro a
  rw [mass,Fintype.sum_prod_type,Finset.sum_comm]
  have line (i : Fin n) : (∑ w, if p i w = a then (μ.prod (position n)).p (w,i) else 0) =
      ν.p a * (position n).p i := by
    rw [← h i a,mass,Finset.sum_mul]
    exact Finset.sum_congr rfl fun w _ => by split <;> simp [prod_apply]
  simp only [line,← Finset.mul_sum,(position n).p.sum_eq_one,mul_one]

end Rati.Condensation.Law

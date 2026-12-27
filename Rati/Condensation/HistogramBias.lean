/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.HistogramPosterior
import Rati.Condensation.TaggedSignals

/-!
# The cost of revealing a histogram at one letter

An occurrence compared with itself contributes at most the
alphabet size to the mean likelihood ratio. Every comparison
with an independent position contributes exactly one.
-/

noncomputable section
namespace Rati.Condensation.Law
open Real Set Rati.Learning

variable {F E : Type} [Fintype F] (ν : Law F) (x : F → E) (n : ℕ)

def prepend (F : Type) (n : ℕ) : ((Fin n → F) × F) ≃ (Fin (n+1) → F) :=
  (Equiv.prodComm _ _).trans (Fin.consEquiv (fun _ : Fin (n+1) => F))

omit [Fintype F] in
@[simp] theorem prepend_zero (w : (Fin n → F) × F) : prepend F n w 0 = w.2 := by simp [prepend]

omit [Fintype F] in
@[simp] theorem prepend_succ (w : (Fin n → F) × F) (i : Fin n) :
    prepend F n w i.succ = w.1 i := by
  simp [prepend]

theorem iid_prepend : ((ν.iid n).prod ν).Push (ν.iid (n+1)) (prepend F n) := by
  apply push_equiv
  intro w
  rw [prod_apply,iid_apply,iid_apply,Fin.prod_univ_succ]
  simp [mul_comm]

/-- From the viewpoint of a randomly drawn label, the mean
inverse probability is the number of distinct labels occurring. -/
theorem inverse_bound [Fintype E] :
    ν.p.expect (fun u => 1 / ν.mass x (x u)) ≤ Fintype.card E := by
  rw [ProbDist.expect,← ν.group_on x Finset.univ (fun _ => Finset.mem_univ _)
    (fun a => 1 / ν.mass x a)]
  refine (Finset.sum_le_sum (g := fun _ => (1:ℝ)) ?_).trans_eq (by simp)
  intro a _
  by_cases b : ν.mass x a = 0
  · simp [b]
  rw [mul_one_div,div_self b]

open Classical in
private theorem cross (i : Fin n) :
    (ν.iid (n+1)).p.expect (fun w => (if x (w i.succ) = x (w 0) then 1 else 0) /
      ν.mass x (x (w 0))) = 1 := by
  let f := fun w : Fin (n+1) → F => (if x (w i.succ) = x (w 0) then (1:ℝ) else 0) /
    ν.mass x (x (w 0))
  change (ν.iid _).p.expect f = _
  rw [ProbDist.expect,← (ν.iid_prepend n).expect f,Fintype.sum_prod_type,Finset.sum_comm]
  refine Eq.trans ?_ ν.p.sum_eq_one
  apply Finset.sum_congr rfl
  intro a _
  let g := fun u => (if x u = x a then (1:ℝ) else 0) / ν.mass x (x a)
  have m : ν.p.expect g = 1 := by
    have b : ν.p.expect g = ν.mass x (x a) / ν.mass x (x a) := by
      simp [g,ProbDist.expect,Law.mass,Finset.sum_div,mul_ite,← mul_div_assoc]
    rw [b,div_self (ν.mass_pos x a).ne']
  have e : (ν.iid n).p.expect (fun u => g (u i)) = 1 :=
    ((ν.iid_at n i).expect g).trans m
  refine Eq.trans ?_ (show ν.p a * (ν.iid n).p.expect (fun u => g (u i)) = ν.p a by rw [e,mul_one])
  rw [ProbDist.expect,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  simp [f,g,prod_apply,mul_left_comm,mul_assoc]

variable [Fintype E]

private theorem mean_ratio :
    let ρ := ν.iid (n+1)
    let q := counts (E := F) (n+1)
    let z := fun w : Fin (n+1) → F => x (w 0)
    (n + 1 : ℕ) * ρ.p.expect (fun w => ρ.posterior z q (q w) (z w) / ν.mass x (z w)) ≤
      (Fintype.card E : ℝ) + n := by
  classical
  intro ρ q z
  let f := fun i (w : Fin (n+1) → F) =>
    (if x (w i) = x (w 0) then (1:ℝ) else 0) / ν.mass x (x (w 0))
  rw [← ProbDist.expect_const_mul]
  have h (w) : ((n + 1 : ℕ) : ℝ) * (ρ.posterior z q (q w) (z w) / ν.mass x (z w)) =
      ∑ i, f i w := by
    rw [← mul_div_assoc,ν.posterior_counts x 0 w (z w),Finset.sum_div]
  simp_rw [h]
  rw [← ρ.sum_expect f,Fin.sum_univ_succ]
  have b (i : Fin n) : ρ.p.expect (f i.succ) = 1 := cross ν x n i
  simp_rw [b]
  have a : ρ.p.expect (f 0) = ν.p.expect (fun u => 1 / ν.mass x (x u)) := by
    unfold f
    simp only [↓reduceIte,ProbDist.expect]
    exact (ν.iid_at _ 0).expect (fun u => 1 / ν.mass x (x u))
  rw [a]
  exact add_le_add (ν.inverse_bound x) (by simp)

theorem histogram_bias :
    (n + 1 : ℕ) * (ν.H x -
      (ν.iid (n+1)).given (fun w => x (w 0)) (counts (n+1))) ≤ Fintype.card E - (1 : ℝ) := by
  let ρ := ν.iid (n+1)
  let q := counts (E := F) (n+1)
  let z := fun w : Fin (n+1) → F => x (w 0)
  have r : ν.H x = ρ.p.expect (fun w => -log (ν.mass x (z w))) :=
    ((ν.iid_at _ 0).expect (fun v => -log (ν.mass x (x v)))).symm
  have e : ν.H x - ρ.given z q ≤
      ρ.p.expect (fun w => ρ.posterior z q (q w) (z w) / ν.mass x (z w)) - 1 := by
    rw [r,given_log,← ρ.p.expect_const 1,← ProbDist.expect_sub,← ProbDist.expect_sub]
    apply ρ.p.expect_mono
    intro w
    have a := ρ.posterior_pos z q w
    have b : 0 < ν.mass x (z w) := ν.mass_pos x (w 0)
    have u := log_le_sub_one_of_pos (div_pos a b)
    rw [log_div a.ne' b.ne'] at u
    linarith only [u]
  refine (mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (n+1))).trans ?_
  have h := mean_ratio ν x n
  dsimp only at h
  unfold ρ z q
  norm_num at h ⊢
  linarith only [h]

end Rati.Condensation.Law

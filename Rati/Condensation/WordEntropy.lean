/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ConditionalCharge

/-!
# Independent repetitions of a finite law

Marginal probabilities multiply. Both conditional entropy and its
pointwise log charge add.
-/

noncomputable section
namespace Rati.Condensation.Law
open Real Set Rati.Learning

variable {E F X Y : Type} [Fintype E] [Fintype F] (μ : Law E)
    (n : ℕ)

/-- Apply the same observation at every position of a word. -/
def word (x : E → X) (w : Fin n → E) (i : Fin n) := x (w i)

/-- The product source, on its positive support. -/
def iid : Law (Fin n → E) where
  p := {
    prob := fun w => ∏ i, μ.p (w i)
    nonneg := fun w => Finset.prod_nonneg fun i _ => μ.p.nonneg (w i)
    sum_eq_one := by
      rw [← Fintype.prod_sum (fun (_ : Fin n) (a : E) => μ.p a)]
      simp [μ.p.sum_eq_one] }
  pos := fun w => Finset.prod_pos (s := Finset.univ) fun i _ => μ.pos (w i)

theorem iid_apply (w : Fin n → E) : (μ.iid n).p w = ∏ i, μ.p (w i) := rfl

/-- Different tests are allowed at different positions. -/
theorem iid_factor (f : Fin n → E → ℝ) :
    (μ.iid n).p.expect (fun w => ∏ i, f i (w i)) =
      ∏ i, μ.p.expect (f i) := by
  rw [ProbDist.expect]
  simp only [iid_apply,← Finset.prod_mul_distrib,ProbDist.expect]
  exact (Fintype.prod_sum (fun i a => μ.p a * f i a)).symm

theorem iid_at (i : Fin n) : (μ.iid n).Push μ (fun w => w i) := by
  classical
  intro a
  let f (j : Fin n) (v : E) : ℝ := if j = i then (if v = a then 1 else 0) else 1
  have k (w : Fin n → E) : (∏ j, f j (w j)) = if w i = a then 1 else 0 := by
    rw [Finset.prod_eq_single i]
    · simp [f]
    · exact fun j _ hj => by simp [f,hj]
    simp
  have l : (∏ j, μ.p.expect (f j)) = μ.p a := by
    rw [Finset.prod_eq_single i]
    · simp [ProbDist.expect,f]
    · exact fun j _ hj => by simp [f,hj]
    simp
  have h := (μ.iid_factor n f).trans l
  simp only [k,ProbDist.expect] at h
  simpa [mass,mul_ite] using h

theorem iid_mass (x : E → X) (a : Fin n → X) :
    (μ.iid n).mass (word n x) a = ∏ i, μ.mass x (a i) := by
  classical
  have r := μ.iid_factor n (fun i w => if x w = a i then 1 else 0)
  simp only [Finset.prod_ite_zero,Finset.mem_univ,true_implies,Finset.prod_const_one] at r
  simpa [ProbDist.expect,mass,mul_ite,word,funext_iff] using r

theorem Push.iid {μ : Law E} {ν : Law F} {p : F → E} (push : ν.Push μ p) (n : ℕ) :
    (ν.iid n).Push (μ.iid n) (word n p) := by
  intro a
  rw [iid_mass,iid_apply]
  exact Finset.prod_congr rfl fun i _ => push _

theorem iid_expect_sum (f : E → ℝ) :
    (μ.iid n).p.expect (fun w => ∑ i, f (w i)) = n * μ.p.expect f := by
  rw [ProbDist.expect]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [fun i => (μ.iid_at n i).expect f]
  simp [ProbDist.expect]

theorem iid_H (x : E → X) : (μ.iid n).H (word n x) = n * μ.H x := by
  have e (w : Fin n → E) :
      -log ((μ.iid n).mass (word n x) (word n x w)) =
        ∑ i, -log (μ.mass x (x (w i))) := by
    rw [iid_mass]
    unfold word
    rw [log_prod (fun i _ => (μ.mass_pos x (w i)).ne'),Finset.sum_neg_distrib]
  rw [H]
  simp_rw [e]
  exact μ.iid_expect_sum n (fun v => -log (μ.mass x (x v)))

omit [Fintype E] in
theorem word_pair_iff (x : E → X) (y : E → Y) (a b : Fin n → E) :
    word n (fun w => (x w,y w)) a = word n (fun w => (x w,y w)) b ↔
      (word n x a,word n y a) = (word n x b,word n y b) := by
  simp only [Prod.mk.injEq,funext_iff,word,forall_and]

theorem iid_given (x : E → X) (y : E → Y) :
    (μ.iid n).given (word n x) (word n y) = n * μ.given x y := by
  rw [given,given,← (μ.iid n).H_congr (word_pair_iff n x y),iid_H,iid_H,mul_sub]

/-- The charge of a word is additive even before taking expectations. -/
theorem iid_charge (x : E → X) (y : E → Y) (w : Fin n → E) :
    (μ.iid n).charge (word n x) (word n y) w = ∑ i, μ.charge x y (w i) := by
  let z := fun a => (x a,y a)
  have h : (μ.iid n).mass (fun v => (word n x v,word n y v)) (word n x w,word n y w) =
      (μ.iid n).mass (word n z) (word n z w) := by
    apply Finset.sum_congr rfl
    intro v _
    by_cases e : word n z v = word n z w
    · rw [ite_eq_left e,ite_eq_left ((word_pair_iff n x y v w).mp e)]
    rw [ite_eq_right e,ite_eq_right (mt (word_pair_iff n x y v w).mpr e)]
  rw [charge,h,iid_mass,iid_mass]
  unfold word
  rw [log_prod (fun i _ => (μ.mass_pos y (w i)).ne'),
    log_prod (fun i _ => (μ.mass_pos z (w i)).ne'),← Finset.sum_sub_distrib]
  rfl

end Rati.Condensation.Law

/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.TapeTransfer

/-!
# Reproducing an interaction by centered indicator functions

In a direction whose conditional average vanishes, the usual
point evaluation kernel can be centered without changing the result.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Tape
open Real Set Rati.Learning

open Classical in
def pointWeight {E : Type} [Fintype E] (μ : Law E) (x v : E) : ℝ :=
  if v = x then (μ.p v)⁻¹ else 0

variable {E F U J : Type} [Fintype E] [Fintype F] [Fintype U]
    {w : Law F} {κ : Law U} {μ : Law E} {z : J → F → U → E} {C M : ℝ}
    {n r : ℕ} {s : Finset (Fin n)} {f : (Fin n → E) → ℝ} {j : Fin n → J}

open Classical in
theorem point_mass (μ : Law E) (x v : E) :
    μ.p v * pointWeight μ x v = if v = x then 1 else 0 := by
  by_cases e : v = x <;> simp [pointWeight,e,(μ.pos x).ne']

theorem point_eval (μ : Law E) (x : E) :
    μ.p.expect (pointWeight μ x) = 1 := by
  classical
  simp [ProbDist.expect,point_mass]

theorem point_word (μ : Law E) (x : Fin n → E) (f : (Fin n → E) → ℝ) :
    (μ.iid n).p.expect (fun v => f v * ∏ i, pointWeight μ (x i) (v i)) = f x := by
  classical
  have k (v : Fin n → E) : (μ.iid n).p v * ∏ i, pointWeight μ (x i) (v i) =
      if v = x then 1 else 0 := by
    rw [iid_apply,← Finset.prod_mul_distrib]
    simp [point_mass,Fintype.prod_boole,funext_iff]
  simp only [ProbDist.expect,mul_left_comm ((μ.iid n).p _),k]
  simp

theorem reproduce (a : ZeroOn μ s f) (x : Fin n → E) :
    (μ.iid n).p.expect (fun v => f v *
      ∏ i, (pointWeight μ (x i) (v i) - if i ∈ s then 1 else 0)) = f x := by
  induction s using Finset.induction_on with
  | empty => simpa using point_word μ x f
  | @insert i s e ih =>
    let p := fun (v : Fin n → E) k => pointWeight μ (x k) (v k) - if k ∈ s then 1 else 0
    let g := fun v => ∏ k ∈ Finset.univ.erase i, p v k
    have l : Uses (Finset.univ.erase i) g := fun _ _ t => Finset.prod_congr rfl
      fun k h => by simp only [p,t k h]
    have m (v : Fin n → E) : (∏ k, (pointWeight μ (x k) (v k) -
        if k ∈ insert i s then 1 else 0)) = (∏ k, p v k) - g v := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase _ (p v) (Finset.mem_univ i)]
      have h : ∏ k ∈ Finset.univ.erase i, (pointWeight μ (x k) (v k) -
          if k ∈ insert i s then 1 else 0) = g v := by
        refine Finset.prod_congr rfl fun k u => ?_
        simp [p,(Finset.mem_erase.mp u).1]
      rw [h]
      simp [p,e,g,sub_mul]
    have u := l.zero_of_avg (fun _ => μ) (by simp) (a i (by simp))
    rw [tensor_const] at u
    simp_rw [m,mul_sub]
    rw [ProbDist.expect_sub,u,sub_zero]
    exact ih fun k h => a k (Finset.mem_insert_of_mem h)

end Rati.Condensation.Law.Marginal.Tape

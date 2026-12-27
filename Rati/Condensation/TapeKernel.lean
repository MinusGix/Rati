/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.TapeReproduce

/-!
# Tensor products of signed exchanges

A probe replaces point evaluation only on an active coordinate.
The loss of size is exponential in the number of active coordinates,
independent of the length of the remaining word.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Tape
open Real Set Rati.Learning

variable {E F U J : Type} [Fintype E] [Fintype F] [Fintype U]
    {w : Law F} {κ : Law U} {μ : Law E} {z : J → F → U → E} {C M : ℝ}
    {n r : ℕ} {s : Finset (Fin n)} {f : (Fin n → E) → ℝ} {j : Fin n → J}
    {d : J → F → U → E → ℝ}

def project (z : J → F → U → E) (j : Fin n → J) (y : Fin n → F) (u : Fin n → U) :=
  fun i => z (j i) (y i) (u i)

def kernel (μ : Law E) (z : J → F → U → E) (d : J → F → U → E → ℝ)
    (j : Fin n → J) (s : Finset (Fin n)) (i : Fin n) (y : F) (u : U) (v : E) :=
  if i ∈ s then (μ.p v)⁻¹ * d (j i) y u v else pointWeight μ (z (j i) y u) v

theorem Source.factor (a : Source w κ μ z) (j : Fin n → J) (g : Fin n → E → ℝ) :
    (w.iid n).p.expect (fun y => (κ.iid n).p.expect (fun u =>
      ∏ i, g i (project z j y u i))) = ∏ i, μ.p.expect (g i) := by
  have b (y : Fin n → F) := κ.iid_factor n (fun i u => g i (z (j i) (y i) u))
  simp only [project,b]
  exact (w.iid_factor n (fun i y => κ.p.expect (fun u => g i (z (j i) y u)))).trans
    (Finset.prod_congr rfl fun i _ => a _ _)

theorem point_factor (μ : Law E) (x v : Fin n → E) :
    pointWeight (μ.iid n) x v = ∏ i, pointWeight μ (x i) (v i) := by
  classical
  simp [pointWeight,Finset.prod_ite_zero,funext_iff,iid_apply]

theorem Source.point (a : Source w κ μ z) (j : Fin n → J) (x : Fin n → E) :
    (w.iid n).p.expect (fun y => (κ.iid n).p.expect (fun u =>
      pointWeight (μ.iid n) x (project z j y u))) = 1 := by
  simp_rw [point_factor]
  simpa only [point_eval,Finset.prod_const_one] using a.factor j (fun i => pointWeight μ (x i))

theorem Probes.evaluate (h : Probes w κ μ z d C) (a : Source w κ μ z)
    (j : Fin n → J) (s : Finset (Fin n)) (i : Fin n) (x v : E) :
    w.p.expect (fun y => κ.p.expect (fun u =>
      kernel μ z d j s i y u v * pointWeight μ x (z (j i) y u))) =
      pointWeight μ x v - if i ∈ s then 1 else 0 := by
  classical
  by_cases l : i ∈ s
  · simp only [kernel,l,↓reduceIte,mul_assoc,ProbDist.expect_const_mul,
      h.change (j i) v (pointWeight μ x),point_eval]
    rw [← mul_assoc,inv_mul_cancel₀ (μ.pos v).ne',one_mul]
  simp only [kernel,l,↓reduceIte,sub_zero]
  rw [a (j i) (fun u => pointWeight μ u v * pointWeight μ x u)]
  by_cases e : v = x
  · subst v
    simp [ProbDist.expect,pointWeight,ite_mul,mul_ite,← mul_assoc,(μ.pos x).ne']
  simp [ProbDist.expect,pointWeight,ite_mul,mul_ite,e]

theorem Probes.word (h : Probes w κ μ z d C) (a : Source w κ μ z)
    (j : Fin n → J) (s : Finset (Fin n)) (x v : Fin n → E) :
    (w.iid n).p.expect (fun y => (κ.iid n).p.expect (fun u =>
      (∏ i, kernel μ z d j s i (y i) (u i) (v i)) *
        pointWeight (μ.iid n) x (project z j y u))) =
      ∏ i, (pointWeight μ (x i) (v i) - if i ∈ s then 1 else 0) := by
  let g := fun (i : Fin n) y u => kernel μ z d j s i y u (v i) * pointWeight μ (x i) (z (j i) y u)
  simp_rw [point_factor,← Finset.prod_mul_distrib]
  have b (y : Fin n → F) := κ.iid_factor n (fun i u => g i (y i) u)
  refine Eq.trans ((w.iid n).p.expect_congr b) ?_
  exact (w.iid_factor n (fun i y => κ.p.expect (g i y))).trans
    (Finset.prod_congr rfl fun i _ => h.evaluate a j s i (x i) (v i))

theorem Probes.bound (h : Probes w κ μ z d C)
    (j : Fin n → J) (s : Finset (Fin n)) (y : Fin n → F) (u : Fin n → U) :
    (μ.iid n).p.expect (fun v => |∏ i, kernel μ z d j s i (y i) (u i) (v i)|) ≤ C ^ s.card := by
  simp_rw [Finset.abs_prod]
  rw [iid_factor μ n (fun i v => |kernel μ z d j s i (y i) (u i) v|),
    ← Finset.prod_const (s := s),← Fintype.prod_ite_mem s (fun _ => C)]
  apply Finset.prod_le_prod₀ (fun i _ => expect_nonnegative μ.p fun _ => abs_nonneg _)
  intro i _
  by_cases l : i ∈ s
  · simpa only [ProbDist.expect,kernel,l,↓reduceIte,abs_mul,abs_inv,
      abs_of_pos (μ.pos _),← mul_assoc,mul_inv_cancel₀ (μ.pos _).ne',one_mul] using
      h.size (j i) (y i) (u i)
  have k (v) : 0 ≤ pointWeight μ (z (j i) (y i) (u i)) v := by
    unfold pointWeight
    split <;> [exact inv_nonneg.mpr (μ.p.nonneg v); exact le_rfl]
  simp only [kernel,l,↓reduceIte,abs_of_nonneg (k _),point_eval,le_refl]

end Rati.Condensation.Law.Marginal.Tape

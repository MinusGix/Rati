/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ProfileGrid
import Rati.Condensation.TransferWeights

/-!
# Lifting a moment vector to weights on finitely many embeddings

The chosen embeddings may be redundant. Translate a right inverse
so the mean vector maps to a single atom at the original embedding.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Arithmetic
open Finset Function Rati.Learning

open Consensus
variable {I J K D X : Type} [Fintype J] [Fintype I] [Fintype X] [Fintype D]
    {κ : Law D} {P : Spectrum κ K} {μ : Law X} {b : J → ℝ} {β : K → J → ℂ}
    {i : I → Aut} {u : I → ℂ} {v : J → ℂ} {N : ℕ}

def moment (i : I → Aut) (u : I → ℂ) (x : ℝ) := ∑ z, u z * act (i z) x

def Moments (i : I → Aut) (u : I → ℂ) (b : J → ℝ) (v : J → ℂ) :=
  ∀ j, moment i u (b j) = v j

theorem Moments.form (m : Moments i u b v) {x : ℝ} {c : J → ℤ}
    (e : ∑ j, (c j : ℝ) * b j = x) : moment i u x = normed c v := by
  unfold moment
  simp only [← InLattice.act_eq e,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => by rw [← m j,moment,mul_sum]; simp only [mul_left_comm (c j : ℂ)]

theorem Moments.grid (m : Moments i u b v) (g : ∀ j, Mesh N (v j))
    {x : ℝ} (e : InLattice b x) : Mesh N (moment i u x) := by
  obtain ⟨c,d⟩ := e
  rw [m.form d]
  exact Mesh.sum fun j _ => Mesh.times (c j) (g j)

theorem Moments.total (m : Moments i u b v) {c : J → ℤ} (z : normed c v = 1)
    (e : ∑ j, (c j : ℝ) * b j = 1) : ∑ j, u j = 1 := by
  simpa only [moment,map_one,mul_one] using (m.form e).trans z

def grouped [DecidableEq K] (P : Spectrum κ K) (i : I → Aut) (u : I → ℂ) :=
  push u (hit ∘ P.node ∘ i)

theorem Moments.grouped [DecidableEq K] (m : Moments i u b v) (l : Decodes P b β) :
    Arithmetic.grouped P i u = decode β v := by
  funext k
  simp only [Arithmetic.grouped,push,comp_apply,← l _ _,decode,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => by rw [← m j,moment,mul_sum]; simp only [mul_left_comm (β k j)]

variable [DecidableEq I] {o : I} {d : J → I → ℂ}

def liftAt (o : I) (d : J → I → ℂ) (b : J → ℝ) (v : J → ℂ) (z : I) :=
  hit o z + ∑ j, (v j - b j) * d j z

theorem liftAt_moments [DecidableEq J] (l : i o = ident)
    (t : ∀ j k, ∑ z, d j z * act (i z) (b k) = if j = k then 1 else 0) (v : J → ℂ) :
    Moments i (liftAt o d b v) b v := by
  intro k
  simp only [moment,liftAt,add_mul,sum_add_distrib,hit,ite_mul,one_mul,zero_mul,
    sum_ite_eq,mem_univ,ite_true,l,sum_mul]
  rw [sum_comm]
  simp only [mul_assoc,← mul_sum,t,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,
    ite_true]
  rw [act_apply,ident_apply,add_sub_cancel]

omit [Fintype I] in
theorem liftAt_mean {M : X → J → ℂ} (m : Calibrated μ b M) (o : I) (d : J → I → ℂ) (z : I) :
    av μ ident (fun x => liftAt o d b (M x) z) = hit o z := by
  simp only [liftAt,av_add,av_const,av_sum,av_mul,av_sub,m _ ident,act_apply,ident_apply,
    sub_self,zero_mul,sum_const_zero,add_zero]

end Rati.Condensation.Law.Marginal.Arithmetic

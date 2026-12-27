/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Condensation.DualCorrection
public import Rati.Condensation.MeshRounding
public import Rati.Condensation.GridRepair

/-!
# Finite local interpolation with a common denominator

A block is fixed once the degree and the desired pointwise
accuracy are fixed. The same block will be used on every slot.
The entries can be signed or complex. Their moments on the
specified grid are real.
-/

@[expose] public section
noncomputable section
namespace Rati.Condensation.Law.Marginal.Consensus
open Finset Function

open Polynomial Filter Topology
variable {Q : ℤ[X]} {p ε : ℝ} {s g N : ℕ}

/-- An exact dual on the nodes with uniformly small leakage. -/
structure Block (Q : ℤ[X]) (K N : ℕ) (ε : ℝ) where
  size : ℕ
  precision : ℕ
  u : Input size → Node Q → ℂ
  exact_rows : Exact u
  near : ∀ x, ∃ i : Interior Q, ∀ j, ‖u x j - hit i.val j‖ ≤ ε
  real : ∀ x i, Visible i → ((u x i).re : ℂ) = u x i
  grid : ∀ x k, k ≤ K → Mesh (N^precision) (moment (point Q) (u x) k)

namespace Anchor

variable (a : Anchor Q s g) (v : Input s → Node Q → ℂ)

def rounded (M : ℕ) (x : Input s) :=
  a.project fun j : Fin Q.natDegree => snap M (window (point Q) s (v x) j)

theorem rounded_total (M : ℕ) (x : Input s) : ∑ i, a.rounded v M x i = 1 :=
  a.correct_total _

theorem rounded_grid (h : Bias Q p) (M : ℕ) (d : 0 < M) (x : Input s)
    (k : ℕ) (t : k < s + Q.natDegree) :
    Mesh (M*g) (moment (point Q) (a.rounded v M x) k) :=
  a.project_grid h (fun _ => snap_grid d _) k t

theorem rounded_limit (h : Bias Q p) (b : Approximation v ε) (l : 1 < N) :
    Tendsto (fun r : ℕ => a.rounded v (N^r)) atTop (𝓝 v) := by
  apply tendsto_pi_nhds.mpr
  intro x
  have c : Tendsto (fun r : ℕ => fun j : Fin Q.natDegree =>
      snap (N^r) (window (point Q) s (v x) j)) atTop
      (𝓝 (window (d := Q.natDegree) (point Q) s (v x))) :=
    tendsto_pi_nhds.mpr fun j => snap_tendsto l (b.real x _)
  have d := (a.continuous_project.tendsto _).comp c
  rw [a.project_window h (b.total x)] at d
  exact d

theorem close (h : Bias Q p) (b : Approximation v (ε / 2)) (c : 0 < ε) (l : 1 < N) :
    ∃ r : ℕ, ∀ w, ∃ i : Interior Q, ∀ j,
      ‖a.repair (a.rounded v (N^r)) w j - hit i.val j‖ ≤ ε := by
  have d := (a.continuous_repair.tendsto _).comp (a.rounded_limit v h b l)
  have e : ∀ᶠ r : ℕ in atTop, ∀ w j,
      ‖a.repair (a.rounded v (N^r)) w j - a.repair v w j‖ < ε / 2 := by
    refine eventually_all.mpr fun w => eventually_all.mpr fun j => ?_
    simp only [← dist_eq_norm]
    exact Metric.tendsto_nhds.mp (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp d w) j)
      _ (half_pos c)
  obtain ⟨r,f⟩ := e.exists
  refine ⟨r,fun w => ?_⟩
  obtain ⟨i,t⟩ := b.near (left s (s + Q.natDegree) w)
  refine ⟨i,fun j => (norm_sub_le_norm_sub_add_norm_sub _ (a.repair v w j) _).trans ?_⟩
  have z := t j
  rw [← a.repair_eq v b.toExact] at z
  exact (add_le_add (f w j).le z).trans (add_halves _).le

end Anchor

/-- The required denominator itself has an integer polynomial inverse
modulo the defining polynomial. A single choice of g allows every
radix divisible by g, including both 2 and 3 if g is one. -/
theorem Bias.interpolate (h : Bias Q p) (K : ℕ) (c : 0 < ε) :
    ∃ g : ℕ, 0 < g ∧ IsCoprime Q (C (g:ℤ)) ∧
      ∀ N : ℕ, 1 < N → g ∣ N → Nonempty (Block Q K N ε) := by
  obtain ⟨s,m,v,b⟩ := h.approximate (half_pos c) K
  obtain ⟨g,d,r,⟨a⟩⟩ := h.anchor s
  refine ⟨g,d,r,fun N l u => ?_⟩
  obtain ⟨e,t⟩ := a.close v h b c l
  have n := Nat.zero_lt_of_lt l
  have w : g * (N^e * g) ∣ N^(e+2) := by
    rw [pow_succ',pow_succ]
    exact mul_dvd_mul u (mul_dvd_mul_left _ u)
  have y (x) (k : ℕ) (z : k < s + Q.natDegree) :
      Mesh (N^(e+2)) (moment (point Q) (a.repair (a.rounded v (N^e)) x) k) :=
    (a.repair_grid _ h k z (fun x => a.rounded_grid v h _ (pow_pos n e) x k z) x).scale w
  exact ⟨⟨_,e+2,_,a.repair_exact _ h (a.rounded_total v _),t,
    fun x _ j => h.real_of_grid (pow_pos n _) (fun k z => y x k
      (z.trans_le (Nat.le_add_left _ _))) j,
    fun x k z => y x k ((z.trans m).trans_lt (Nat.lt_add_of_pos_right h.pos))⟩⟩

end Rati.Condensation.Law.Marginal.Consensus

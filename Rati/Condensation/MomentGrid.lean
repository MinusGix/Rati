/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.LatticeAnchor
import Rati.Condensation.IntegralRepair
import Rati.Condensation.MeshRounding

/-!
# Simultaneous grid approximation with two exact constraints

First restore all column means by an integer projection. Then
normalize each row with the reciprocal of the content of one.
Both corrections fix the desired limit.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Arithmetic
open Finset Function Rati.Learning

open Consensus Filter Topology
variable {X J : Type} [Fintype X] [Fintype J] {μ : Law X} {b : J → ℝ}
    {c : J → ℤ} {a : J → ℂ} {g N : ℕ}

def Calibrated (μ : Law X) (b : J → ℝ) (M : X → J → ℂ) :=
  ∀ j i, av μ i (fun x => M x j) = act i (b j)

def normed (c : J → ℤ) (v : J → ℂ) := ∑ j, (c j : ℂ) * v j

def adjust (c : J → ℤ) (a v : J → ℂ) (j : J) := v j + (1 - normed c v) * a j

theorem adjust_normed (l : normed c a = 1) (v : J → ℂ) :
    normed c (adjust c a v) = 1 := by
  unfold normed at l ⊢
  simp only [adjust,mul_add,sum_add_distrib,mul_left_comm _ (1 - normed c v),
    ← mul_sum,l,mul_one]
  exact add_sub_cancel ..

theorem adjust_grid {v : J → ℂ} (h : ∀ j, Mesh N (v j)) (q : ∀ j, Mesh g (a j)) (j : J) :
    Mesh (N*g) (adjust c a v j) :=
  ((h j).scale (dvd_mul_right ..)).add
    ((Mesh.one.sub (Mesh.sum fun k _ => Mesh.times (c k) (h k))).mul (q j))

theorem Calibrated.adjusted {M : X → J → ℂ} (e : Calibrated μ b M)
    (u : ∑ j, (c j : ℝ) * b j = 1) (a : J → ℂ) :
    Calibrated μ b (fun x => adjust c a (M x)) := by
  intro j i
  simp only [adjust,normed,av_add,av_mul,av_sub,av_const,av_sum,av_scale,e _ i,
    InLattice.act_eq u,map_one,sub_self,zero_mul,add_zero]

theorem calibrated_grid (l : 1 < N) (d : g ∣ N)
    (u : ∑ j, (c j : ℝ) * b j = 1) (q : ∀ j, Mesh g (a j)) (z : normed c a = 1)
    (f : X → J → ℤ) (e : Calibrated μ b (fun x j => f x j))
    (T : X → J → ℂ) (h : Calibrated μ b T) (r : ∀ x j, ((T x j).re : ℂ) = T x j)
    (p : ∀ x, normed c (T x) = 1) :
    ∃ M : ℕ → X → J → ℂ, Tendsto M atTop (𝓝 T) ∧
      ∀ k, Calibrated μ b (M k) ∧ (∀ x, normed c (M k x) = 1) ∧
        ∀ x j, Mesh (N^(k+1)) (M k x j) := by
  obtain ⟨P,y,w⟩ := integral_projection μ
  let A (v : X → J → ℂ) (x : X) (j : J) :=
    repair P (fun u => f u j) (fun u => v u j) x
  let F (v : X → J → ℂ) (x : X) := adjust c a (A v x)
  have m : Continuous F := by unfold F A adjust normed repair; fun_prop
  have t : F T = T := by
    have h' : A T = T := by
      funext x j
      exact congrFun (repair_fixed w (f := fun u => f u j) (g := fun u => T u j)
        (fun i => (e j i).trans (h j i).symm)) x
    funext x j
    simp only [F,h',adjust,p,sub_self,zero_mul,add_zero]
  let S (k : ℕ) (x : X) (j : J) := snap (N^k) (T x j)
  have v : Tendsto S atTop (𝓝 T) :=
    tendsto_pi_nhds.mpr fun x => tendsto_pi_nhds.mpr fun j => snap_tendsto l (r x j)
  have s := (m.tendsto _).comp v
  rw [t] at s
  refine ⟨F ∘ S,s,fun k => ⟨Calibrated.adjusted ?_ u a,fun _ => adjust_normed z _,?_⟩⟩
  · intro j i
    exact (repair_avg y _ _ i).trans (e j i)
  intro x j
  have o (x j) : Mesh (N^k) (S k x j) := snap_grid (pow_pos (by omega) k) _
  have y' (j) : Mesh (N^k) (A (S k) x j) :=
    (o x j).add (Mesh.sum fun b _ => Mesh.times (P x b) ((Mesh.int _).sub (o b j)))
  exact (adjust_grid (c := c) y' q j).scale (by rw [pow_succ]; exact mul_dvd_mul_left _ d)

end Rati.Condensation.Law.Marginal.Arithmetic

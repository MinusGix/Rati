/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Condensation.CoinAffinity
public import Rati.Condensation.RootDamping

/-!
# Uniformly small error after the pilot and damping blocks

The pilot is a genuine choice of an interior node. Damping the
residual on fresh inputs keeps the correction small everywhere,
including at the nonphysical roots.
-/

@[expose] public section
noncomputable section
namespace Rati.Condensation.Law.Marginal.Consensus
open Finset Function

open Polynomial Real Filter Topology
variable {Q : ℤ[X]} {p ε : ℝ} {n : ℕ}

def residual (f : Input n → Interior Q) (i j : Node Q) :=
  hit i j - avg (point Q i) (fun x => hit (f x).val j)

theorem residual_total (f : Input n → Interior Q) (i : Node Q) :
    ∑ j, residual f i j = 0 := by
  unfold residual
  rw [sum_sub_distrib,hit_total,← avg_sum]
  simp only [hit_total,avg_const,sub_self]

theorem residual_le (f : Input n → Interior Q) (b : ∀ x (i : Interior Q),
    ‖mass (point Q i.val) x‖ ≤ ‖mass (point Q (f x).val) x‖) (i : Interior Q) (j : Node Q) :
    ‖residual f i.val j‖ ≤ ∑ k ∈ univ.erase i,
      affinity (point Q i.val) (point Q k.val) ^ n := by
  have e : residual f i.val j = avg (point Q i.val)
      (fun x => hit i.val j - hit (f x).val j) := by rw [avg_sub,avg_const]; rfl
  rw [e,avg]
  simp_rw [← affinity_pow]
  rw [sum_comm (s := univ.erase i)]
  refine (norm_sum_le _ _).trans (sum_le_sum fun x _ => ?_)
  by_cases a : f x = i
  · rw [a,sub_self,mul_zero,norm_zero]
    exact sum_nonneg fun _ _ => sqrt_nonneg _
  have g : ‖hit i.val j - hit (f x).val j‖ ≤ 1 := by
    unfold hit
    split_ifs <;> simp
  rw [norm_mul]
  refine (mul_le_of_le_one_right (norm_nonneg _) g).trans (le_trans ?_
    (single_le_sum (fun _ _ => sqrt_nonneg _) (mem_erase.mpr ⟨a,mem_univ _⟩)))
  apply le_sqrt_of_sq_le
  rw [sq]
  exact mul_le_mul_of_nonneg_left (b x i) (norm_nonneg _)

theorem Bias.pilot (h : Bias Q p) (l : 0 < ε) (m : ℕ) :
    ∃ n ≥ m, ∃ f : Input n → Interior Q, ∃ k : ℕ, ∀ i j (x : Input k),
      ‖damp (point Q i) x * residual f i j‖ < ε := by
  have a : ∀ᶠ n : ℕ in atTop, ∀ i : Interior Q,
      (∑ k ∈ univ.erase i, affinity (point Q i.val) (point Q k.val) ^ n) < ε :=
    eventually_all.mpr fun i => (affinity_row i).eventually (gt_mem_nhds l)
  obtain ⟨n,c,d⟩ := (a.and (eventually_ge_atTop m)).exists
  obtain ⟨f,b⟩ := h.selector n
  suffices g : ∀ᶠ k : ℕ in atTop, ∀ i j (x : Input k),
      ‖damp (point Q i) x * residual f i j‖ < ε from ⟨n,d,f,g.exists⟩
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases u : Visible i
  · refine Eventually.of_forall fun k x => ?_
    have v := damp_norm (point Q i) x
    rw [u.gain_eq,inv_one,one_pow] at v
    rw [norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) v)
      (lt_of_le_of_lt (residual_le f b ⟨i,u⟩ j) (c _))
  exact damp_small (h.gain_gt u) _ l

end Rati.Condensation.Law.Marginal.Consensus

/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.SpectrumDamping
import Rati.Condensation.SpectrumAffinity

/-!
# A pilot with uniformly small residuals on every profile
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Arithmetic
open Finset Function Rati.Learning

open Consensus Real Filter Topology
namespace Spectrum
variable {D K : Type} [Fintype D] {κ : Law D} (P : Spectrum κ K) [Fintype K] [DecidableEq K]
    {n : ℕ} {ε : ℝ}

def residual (f : (Fin n → D) → P.Physical) (i j : K) :=
  hit i j - P.avg i (fun x => hit (f x).val j)

theorem residual_total (f : (Fin n → D) → P.Physical) (i : K) :
    ∑ j, P.residual f i j = 0 := by
  unfold residual
  rw [sum_sub_distrib,hit_total,← P.avg_sum]
  simp only [hit_total,P.avg_const,sub_self]

theorem residual_le (f : (Fin n → D) → P.Physical) (b : ∀ x (i : P.Physical),
    ‖P.mass i.val x‖ ≤ ‖P.mass (f x).val x‖) (i : P.Physical) (j : K) :
    ‖P.residual f i.val j‖ ≤ ∑ k ∈ univ.erase i,
      P.affinity i.val k.val ^ n := by
  have e : P.residual f i.val j = P.avg i.val
      (fun x => hit i.val j - hit (f x).val j) := by rw [P.avg_sub,P.avg_const]; rfl
  rw [e,Spectrum.avg]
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

omit [Fintype K] in
theorem pilot [Finite K] (l : 0 < ε) :
    ∃ n : ℕ, ∃ f : (Fin n → D) → P.Physical, ∃ k : ℕ, ∀ i j (x : Fin k → D),
      ‖P.damp i x * P.residual f i j‖ < ε := by
  let _ := Fintype.ofFinite K
  have a : ∀ᶠ n : ℕ in atTop, ∀ i : P.Physical,
      (∑ k ∈ univ.erase i, P.affinity i.val k.val ^ n) < ε :=
    eventually_all.mpr fun i => (P.affinity_row i).eventually (gt_mem_nhds l)
  obtain ⟨n,c⟩ := a.exists
  obtain ⟨f,b⟩ := P.selector n
  suffices g : ∀ᶠ k : ℕ in atTop, ∀ i j (x : Fin k → D),
      ‖P.damp i x * P.residual f i j‖ < ε from ⟨n,f,g.exists⟩
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases u : P.gain i = 1
  · refine Eventually.of_forall fun k x => ?_
    have v := P.damp_norm i x
    rw [u,inv_one,one_pow] at v
    rw [norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) v)
      (lt_of_le_of_lt (P.residual_le f b ⟨i,u⟩ j) (c _))
  exact P.damp_small (lt_of_le_of_ne (P.gain_ge _) (Ne.symm u)) _ l

end Spectrum

end Rati.Condensation.Law.Marginal.Arithmetic

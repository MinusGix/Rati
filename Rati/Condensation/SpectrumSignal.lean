/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.SpectrumPilot
import Rati.Condensation.SpectrumTests

/-!
# Exact mean and uniform proximity to a physical profile

The pilot makes a hard choice. Two fresh blocks correct its bias,
including at profiles that are only formal complex vectors.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Arithmetic
open Finset Function Rati.Learning

open Consensus BitPoly
namespace Spectrum
variable {D K : Type} [Fintype D] {κ : Law D} (P : Spectrum κ K) [Fintype K] [DecidableEq K]
    {n m k : ℕ} {ε : ℝ}

def kick (u : (Fin m → D) → K → ℂ) (f : (Fin n → D) → P.Physical) (k : ℕ)
    (w : Fin (m + k) → D) (j : K) :=
  ∑ i, u (w ∘ firstBlock m k) i * P.damp i (w ∘ lastBlock m k) * P.residual f i j

theorem kick_total (u : (Fin m → D) → K → ℂ) (f : (Fin n → D) → P.Physical) (k : ℕ)
    (w : Fin (m + k) → D) : ∑ j, P.kick u f k w j = 0 := by
  unfold kick
  rw [sum_comm]
  simp only [← mul_sum,P.residual_total,mul_zero,sum_const_zero]

theorem kick_avg {u : (Fin m → D) → K → ℂ} (e : ∀ i j, P.avg i (fun x => u x j) = hit i j)
    (f : (Fin n → D) → P.Physical) (k : ℕ) (i j : K) :
    P.avg i (fun w => P.kick u f k w j) = P.residual f i j := by
  have t (a : K) := P.avg_block i (fun w => u w a) (P.damp a (n := k))
  simp only [kick,P.avg_sum,P.avg_mul,t,e,hit,ite_mul,one_mul,zero_mul,sum_ite_eq,
    mem_univ,ite_true,P.damp_avg]

theorem kick_bound (u : (Fin m → D) → K → ℂ) (f : (Fin n → D) → P.Physical)
    (a : ∀ i j (x : Fin k → D), ‖P.damp i x * P.residual f i j‖ < ε)
    (w : Fin (m + k) → D) (j : K) :
    ‖P.kick u f k w j‖ ≤ (∑ i, ‖u (w ∘ firstBlock m k) i‖) * ε := by
  rw [kick,sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [mul_assoc,norm_mul]
  exact mul_le_mul_of_nonneg_left (a _ _ _).le (norm_nonneg _)

theorem signal (l : 0 < ε) :
    ∃ (s : ℕ) (v : (Fin s → D) → K → ℂ),
      (∀ i j, P.avg i (fun w => v w j) = hit i j) ∧ (∀ w, ∑ j, v w j = 1) ∧
      ∀ w, ∃ i : P.Physical, ∀ j, ‖v w j - hit i.val j‖ ≤ ε := by
  obtain ⟨m,u,e⟩ := P.tests
  obtain ⟨C,t⟩ := Finite.bddAbove_range fun x => ∑ j, ‖u x j‖
  let L := max 1 C
  have d : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨n,f,k,c⟩ := P.pilot (div_pos l d)
  refine ⟨n + (m + k),fun w j => hit (f (w ∘ firstBlock n (m + k))).val j +
    P.kick u f k (w ∘ lastBlock n (m + k)) j,fun i j => ?_,fun w => ?_,fun w => ?_⟩
  · rw [P.avg_add,P.avg_first i (fun x => hit (f x).val j) (m + k),
      P.avg_last i n (fun w => P.kick u f k w j),P.kick_avg e,residual,add_sub_cancel]
  · simp only [sum_add_distrib,hit_total,P.kick_total,add_zero]
  refine ⟨f (w ∘ firstBlock n (m + k)),fun j => ?_⟩
  rw [add_sub_cancel_left]
  refine (P.kick_bound _ _ c _ _).trans ?_
  rw [← mul_div_assoc,div_le_iff₀ d,mul_comm ε]
  exact mul_le_mul_of_nonneg_right ((t (Set.mem_range_self _)).trans (le_max_right _ _)) l.le

end Spectrum

end Rati.Condensation.Law.Marginal.Arithmetic

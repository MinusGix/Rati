/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.SpectrumWords

/-!
# Distinguishing physical profiles by maximum likelihood

The overlap of different product laws decays geometrically. A
single selector works simultaneously for every physical profile.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Arithmetic
open Finset Function Rati.Learning

open Consensus Real Filter Topology
namespace Spectrum
variable {D K : Type} [Fintype D] {κ : Law D} (P : Spectrum κ K)

def affinity (k j : K) := ∑ d, √(‖P.q k d‖ * ‖P.q j d‖)

theorem affinity_pow (k j : K) (n : ℕ) :
    ∑ x : Fin n → D, √(‖P.mass k x‖ * ‖P.mass j x‖) = P.affinity k j ^ n := by
  simp only [mass,norm_prod,← prod_mul_distrib,
    Real.sqrt_prod _ (fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  rw [← Fintype.prod_sum (fun _ : Fin n => fun d => √(‖P.q k d‖ * ‖P.q j d‖))]
  simp [affinity]

private theorem amgm {a b : ℝ} (u : 0 ≤ a) (v : 0 ≤ b) :
    √(a * b) ≤ (a + b) / 2 ∧ (a ≠ b → √(a * b) < (a + b) / 2) :=
  ⟨Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith only [sq_nonneg (a - b)]⟩,fun h =>
    (Real.sqrt_lt (by positivity) (by positivity)).mpr
      (by nlinarith only [sq_pos_of_ne_zero (sub_ne_zero.mpr h)])⟩

theorem affinity_lt {i j : P.Physical} (b : i ≠ j) : P.affinity i.val j.val < 1 := by
  have a : ∃ d, ‖P.q i.val d‖ ≠ ‖P.q j.val d‖ := by
    by_contra! u
    exact b (Subtype.ext (P.inj (funext fun d => by
      rw [P.inside i,P.inside j]; exact congrArg Complex.ofReal (u d))))
  obtain ⟨d,w⟩ := a
  have r : ∑ x, (‖P.q i.val x‖ + ‖P.q j.val x‖)/2 = 1 := by
    rw [← sum_div,sum_add_distrib]
    change (P.gain _ + P.gain _)/2 = _
    rw [i.property,j.property]
    norm_num
  refine lt_of_lt_of_eq (sum_lt_sum (fun x _ => ?_) ⟨d,mem_univ d,?_⟩) r
  · exact (amgm (norm_nonneg _) (norm_nonneg _)).1
  exact (amgm (norm_nonneg _) (norm_nonneg _)).2 w

variable [Fintype K] [DecidableEq K]

theorem affinity_row (i : P.Physical) :
    Tendsto (fun n : ℕ => ∑ j ∈ univ.erase i, P.affinity i.val j.val ^ n) atTop (𝓝 0) := by
  have a (j : P.Physical) (l : j ∈ univ.erase i) :
      Tendsto (fun n : ℕ => P.affinity i.val j.val ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (sum_nonneg fun _ _ => sqrt_nonneg _)
      (P.affinity_lt (ne_of_mem_erase l).symm)
  simpa only [sum_const_zero] using tendsto_finsetSum _ a

omit [Fintype K] [DecidableEq K] in
theorem selector [Finite K] (n : ℕ) :
    ∃ f : (Fin n → D) → P.Physical, ∀ x (i : P.Physical),
      ‖P.mass i.val x‖ ≤ ‖P.mass (f x).val x‖ := by
  let _ := Fintype.ofFinite K
  let : Nonempty P.Physical := ⟨P.center⟩
  choose f _ t using fun x : Fin n → D =>
    univ.exists_max_image (fun i : P.Physical => ‖P.mass i.val x‖) univ_nonempty
  exact ⟨f,fun x i => t x i (mem_univ _)⟩

end Spectrum

end Rati.Condensation.Law.Marginal.Arithmetic

/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.RankProfiles

/-! # When ordinary counts can imitate logarithmic frequencies

A strictly decreasing price makes the deployment curve monotone.
To recover the reference rule uniformly it suffices to recover it
pointwise on the open interval. A single cutoff cannot do this.
-/

noncomputable section
namespace Rati.Learning.NormalRank
open ProbabilityTheory MeasureTheory Filter Set
open scoped ENNReal Topology

variable {x y p : ℝ}
open Occupation

variable {w X Y : ℕ → ℝ}
variable {q : ℕ → ℝ} {f : ℝ → ℝ}
open Tube
variable {T Z : ℕ → ℝ} {l r : ℝ}
variable {F : ℝ → ℝ} {ι : Type*} {A : ι → ℕ → ℝ} {g : ι → ℝ → ℝ}

def UniformAgreement (X : ℕ → ℝ) (f : ℝ → ℝ) :=
  ∃ φ : ℕ → ℕ, StrictMono φ ∧ TendstoUniformlyOn (fun n p =>
    fraction count (fun i => X i < f p) (φ n)) (fun p => 1 - p) atTop (Icc 0 1)

theorem reference_shares : PriceShares (fun p => 1 - p) := by
  refine ⟨fun _ _ _ _ h => sub_le_sub_left h 1, fun p hp => ?_⟩
  exact ⟨sub_nonneg.mpr hp.2.le, sub_le_self _ hp.1.le⟩

theorem agreement_iff (hf : StrictAntiOn f (Icc 0 1)) :
    UniformAgreement X f ↔ CountCurve X f (fun p => 1 - p) := by
  constructor
  · rintro ⟨φ, hφ, ht⟩
    exact ⟨φ, hφ, fun _ hp => ht.tendsto_at (Ioo_subset_Icc_self hp)⟩
  rintro ⟨φ, hφ, ht⟩
  let A := fun n p => 1 - fraction count (fun i => X i < f p) (φ n)
  have hh : QuantileCurve atTop A id (Icc 0 1) := by
    refine ⟨Eventually.of_forall (fun n => ⟨?_, ?_⟩), monotone_id.monotoneOn _, mapsTo_id _,
      fun p hp => ⟨p, Ioo_subset_Icc_self hp, rfl, ?_⟩⟩
    · intro l hl r hr hle
      exact sub_le_sub_left (fraction_mono count_weights.nonneg
        (fun _ hi => hi.trans_le (hf.antitoneOn hl hr hle)) _) _
    · intro p _
      have hp := fraction_mem count_weights.nonneg (fun i => X i < f p) (φ n)
      exact ⟨sub_nonneg.mpr hp.2, sub_le_self _ hp.1⟩
    simpa only [A, id_eq, Function.comp_def, sub_sub_cancel] using (ht p hp).const_sub 1
  refine ⟨φ, hφ, Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hh.uniform ε hε] with i hi p hp
  have he := hi p hp
  rw [Real.dist_eq, show 1 - p - fraction count (fun i => X i < f p) (φ i) = A i p - p by
    unfold A; ring, abs_sub_comm]
  exact he

theorem cutoff_obstruction (r v : ℝ) :
    ¬ ∀ p ∈ Ioo (0 : ℝ) 1, 1 - p = cutoff r v p := by
  intro h
  rcases le_total (1 / 2) r with hr | hr
  · have he := h (1 / 4) (by constructor <;> norm_num)
    rw [cutoff, ite_eq_left (show 1 / 4 < r by linarith only [hr])] at he
    norm_num at he
  have he := h (3 / 4) (by constructor <;> norm_num)
  rw [cutoff, ite_eq_right (show ¬ 3 / 4 < r by linarith only [hr]),
    ite_eq_left (show r < 3 / 4 by linarith only [hr])] at he
  norm_num at he

end Rati.Learning.NormalRank

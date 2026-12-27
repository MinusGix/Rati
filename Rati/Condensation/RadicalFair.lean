/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.RadicalCopy
import Rati.Condensation.RationalSupply
import Rati.Condensation.BlockPinning

/-!
# Uniform tags need not give copies of the source
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Marginal BitPoly
variable {σ : Law Bool} {d : ℕ}

/-- The all-true word gives a fair bit. -/
theorem half_draw (l : 0 < d) (e : σ.p true ^ d = 1 / 2) :
    σ.DrawsUniform 2 := by
  let f : (Fin d → Bool) → Fin 2 := fun w => if w = (fun _ => true) then 0 else 1
  have h : (σ.iid d).mass f 0 = 1/2 := by
    rw [mass,Finset.sum_eq_single (fun _ => true)]
    · simp [f,iid_apply,e]
    · intro w _ u
      simp [f,u]
    · simp
  have a := (σ.iid d).mass_sum f
  rw [Fin.sum_univ_two] at a
  refine ⟨d,l,f,fun i => ?_⟩
  fin_cases i <;> norm_num <;> linarith only [h,a]

/-- Extracting a fair bit suffices for a linear number of fair tags.
The same source can fail even at order two for its own law. -/
theorem cube_gap (e : σ.p true ^ 3 = 1 / 2) :
    FreeFraction (ExactCode σ (fun _ => id) (withTag σ id (uniformOn Bool))) ∧
    ¬ ∃ n : ℕ, 0 < n ∧ Supplies σ σ n 2 := by
  have p : HasDenominator (2 ^ 1) (uniformOn Bool).p := by
    exact fun d => ⟨1,by rw [uniformOn_uniform.value]; norm_num⟩
  obtain ⟨L,l,h⟩ := draw_supply_rate (half_draw (by decide) e) (by decide) p
  refine ⟨⟨L,l,fun n r a b => tag_iff.mpr (h a b)⟩,fun w => ?_⟩
  obtain ⟨k,v⟩ := (half_orders_iff (by decide) e).mp (copy_orders_iff.mpr w)
  cases k with
  | zero => contradiction
  | succ k => rw [pow_succ] at v; omega

theorem half_exists (l : 0 < d) : ∃ σ : Law Bool, σ.p true ^ d = 1 / 2 := by
  have c : Continuous (fun p : ℝ => p ^ d) := continuous_id.pow d
  obtain ⟨p,h,e⟩ := intermediate_value_Icc (zero_le_one' ℝ) c.continuousOn
    (show (1/2 : ℝ) ∈ Icc (0 ^ d) (1 ^ d) by norm_num [l.ne'])
  have v : p ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨h.1.lt_of_ne ?_,h.2.lt_of_ne ?_⟩ <;> rintro rfl <;> norm_num [l.ne'] at e
  exact ⟨toss p v,e⟩

end Rati.Condensation.TwoReader.Experiment

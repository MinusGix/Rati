/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityParallelAtom
import Rati.Condensation.ParityTrialCosts

/-!
# Exact uniform cutoff and certified bounds for the smallest usable atom
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Parallel
open Real Set Priority Priority.Diagonal Rati.Learning

open Rati.Condensation.Bracket

def pivotLo : ℚ := 0.110027864438359550
def pivotHi : ℚ := 0.110027864438359553
def atomLo : ℚ := 0.275741734921303224
def atomHi : ℚ := 0.275741734921303231

private def l : Noise := ⟨pivotLo,by norm_num [pivotLo],by norm_num [pivotLo]⟩
private def r : Noise := ⟨pivotHi,by norm_num [pivotHi],by norm_num [pivotHi]⟩

private theorem half_bit : Holds (scale (1/2) (ln 2)) (log 2 / 2) := by
  rw [show log 2 / 2 = ((1/2 : ℚ) : ℝ) * log 2 by push_cast; ring]
  exact Trial.two.scale (by norm_num)

theorem pivot_bracket : pivot.p ∈ Ioo (pivotLo : ℝ) pivotHi := by
  have a := (binary_spec (Trial.noise_mem (n := l) (p := pivotLo) rfl)).lt
    half_bit (by decide +kernel)
  have b := half_bit.lt (binary_spec (Trial.noise_mem (n := r) (p := pivotHi) rfl))
    (by decide +kernel)
  rw [← pivot_eq] at a b
  exact ⟨lt_of_not_ge fun le => a.not_ge (flip_le (m := l) le),
    lt_of_not_ge fun le => b.not_ge (flip_le (n := r) le)⟩

theorem atom_bracket : atomCut ∈ Ioo (atomLo : ℝ) atomHi := by
  have a : atomLo ∈ Ioo (0 : ℚ) 1 := by decide +kernel
  have b : atomHi ∈ Ioo (0 : ℚ) 1 := by decide +kernel
  have u := (Trial.cost_estimates (n := r) (p := pivotHi) rfl a a).2.1
  have v := (Trial.cost_estimates (n := l) (p := pivotLo) rfl b b).2.1
  refine ⟨(atom_test (Trial.unit a)).mp ?_,?_⟩
  · exact (side_mono (m := r) pivot_bracket.2.le (Trial.unit a)).trans_lt
      (u.lt half_bit (by decide +kernel))
  apply lt_of_not_ge
  intro le
  have cap := (side_rises pivot).monotoneOn ⟨(Trial.unit b).1,le.trans atomCut_mem.2⟩
    atomCut_mem le
  exact (half_bit.lt v (by decide +kernel)).not_ge
    ((side_mono (n := l) pivot_bracket.1.le (Trial.unit b)).trans (cap.trans_eq atomCut_eq))

theorem uniform_atom (U : Type) [Fintype U] [Nonempty U] :
    (∃ i, (uniform U).p i < atomCut) ↔ 4 ≤ Fintype.card U := by
  simp only [uniform,ProbDist.uniform_apply]
  have p : 0 < (Fintype.card U : ℝ) := by exact_mod_cast Fintype.card_pos
  have a : 1 / 4 < atomCut := lt_trans (by norm_num [atomLo]) atom_bracket.1
  have b : atomCut < 1 / 3 := atom_bracket.2.trans (by norm_num [atomHi])
  constructor
  · rintro ⟨_,h⟩
    by_contra! lt
    have cap : (Fintype.card U : ℝ) ≤ 3 := by exact_mod_cast (show Fintype.card U ≤ 3 by omega)
    have e := one_div_le_one_div_of_le p cap
    simp only [one_div] at h e b
    exact (h.trans b).not_ge e
  intro ge
  have low : (4 : ℝ) ≤ Fintype.card U := by exact_mod_cast ge
  have e := one_div_le_one_div_of_le (by norm_num) low
  exact ⟨Classical.arbitrary _,by simpa only [one_div] using e.trans_lt a⟩

/-- It suffices for one end to have four uniform outcomes. -/
theorem uniform_iff (U V : Type) [Fintype U] [Fintype V] [Nonempty U] [Nonempty V] :
    (∃ n, Wins n (uniform U) (uniform V)) ↔ 4 ≤ max (Fintype.card U) (Fintype.card V) := by
  rw [atom_iff,uniform_atom,uniform_atom,le_max_iff]

end Rati.Condensation.NoisyParity.Masks.Parallel

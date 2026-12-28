/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.StableFrequency
import RatiSLT.ReportFrequency

/-! # Disagreement on long information intervals -/

noncomputable section
namespace Rati.SLT.NormalBand
open MeasureTheory Rati.Learning ProbabilityTheory Set Filter Rati.Learning.Occupation
open scoped Topology

variable {w X Y : ℕ → ℝ} {f g : ℝ → ℝ} {x y : ℝ}
open Rati.Learning.Tube
variable {Z T : ℕ → ℝ}

theorem below_mono (f : ℝ → ℝ) : Monotone (below f) :=
  fun _ _ h => measureReal_mono (fun _ hn => lt_of_lt_of_le hn h)

namespace IncreasingReport

/-- A nonempty interval of absolute scores supports a strict reversal. -/
theorem straddles (hf : IncreasingReport f) (hg : IncreasingReport g)
    (h : below g y < below f x) : ∃ z, f z < x ∧ y < g z := by
  obtain ⟨a, ha, ha'⟩ := exists_between h
  obtain ⟨z, hz, he⟩ := realize ((show 0 ≤ below g y from measureReal_nonneg).trans_lt ha)
    (ha'.trans_le (show below f x ≤ 1 from measureReal_le_one))
  refine ⟨z, lt_of_not_ge fun hn => ?_, lt_of_not_ge fun hn => ?_⟩
  · exact ha'.not_ge ((below_mono f hn).trans_eq ((hf.at_value hz.le).trans he))
  exact ha.not_ge (((hg.at_value hz.le).trans he).symm.trans_le (below_mono g hn))

theorem deployment (hf : IncreasingReport f) (hw : ClockWeights T w)
    (hc : Clock T) (hz : ∀ z, Windows Z T z)
    (he : Tendsto (fun i => X i - f (Z i)) atTop (𝓝 0)) (hx : f 0 < x) :
    AllFrequencies w (fun i => X i < x) := by
  obtain ⟨b, hb⟩ := (hf.top.eventually (eventually_gt_atTop x)).exists
  exact hw.threshold hc hz hf.continuous he hx hb

theorem reversal (hf : IncreasingReport f) (hg : IncreasingReport g)
    (hw : ClockWeights T w) (hc : Clock T) (hz : ∀ z, Windows Z T z)
    (he : Tendsto (fun i => X i - f (Z i)) atTop (𝓝 0))
    (he' : Tendsto (fun i => Y i - g (Z i)) atTop (𝓝 0))
    (h : below g y < below f x) :
    AllFrequencies w (fun i => X i < x ∧ y < Y i) := by
  obtain ⟨z, hx, hy⟩ := hf.straddles hg h
  obtain ⟨b, hb⟩ := (hf.top.eventually (eventually_gt_atTop x)).exists
  exact hw.frequencies hc hz ((StableAt.lt hf.continuous he hx).and
    (StableAt.gt hg.continuous he' hy))
    ((StableAt.gt hf.continuous he hb).mono fun _ hi hu => hi.not_ge hu.1.le)

/-- With a strict probability gap, the opposite reversal is eventually
impossible, even with both ties broken in its favor. -/
theorem ordered (hf : IncreasingReport f) (hg : IncreasingReport g)
    (he : Tendsto (fun i => X i - f (Z i)) atTop (𝓝 0))
    (he' : Tendsto (fun i => Y i - g (Z i)) atTop (𝓝 0))
    (h : below g y < below f x) :
    ∀ᶠ i in atTop, Y i ≤ y → X i < x := by
  obtain ⟨z, hx, hy⟩ := hf.straddles hg h
  filter_upwards [he.eventually (gt_mem_nhds (sub_pos.mpr hx)),
    he'.eventually (lt_mem_nhds (sub_neg.mpr hy))] with i hi hj hiy
  have ht : g (Z i) < g z := by linarith only [hj, hiy]
  linarith only [hi, hf.lt.mpr (hg.lt.mp ht)]

end IncreasingReport

end Rati.SLT.NormalBand

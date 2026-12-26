/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityExactFlags

/-!
# One formula and its exact remaining table condition

Both tails are analytic. On the interior it suffices to check a
single inequality for tables with a frequent label. The external
checker runs three covers. None of its outputs is imported as a proof.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks
open Real Priority TwoReader

theorem pinScore_budget (n : Noise) : pinScore n ∈ budgets n := by
  rcases le_total n.p star.p with low | high
  · rw [pinScore_before n low]
    exact end_mem n
  exact (pinScore_pinned n high).1

/-- This test works on either side of the change of optimizer. -/
theorem pinScore_table_iff (n : Noise) :
    optimum n = pinScore n ↔ PinnedTableBound n (pinScore n) :=
  optimum_eq_iff_table (optimum_le_pinScore n) (by linarith only [(pinScore_budget n).2])

theorem pinScore_of_low (n : Noise) (low : binEntropy n.p ≤ log 2 / 2) :
    optimum n = pinScore n := by
  obtain ⟨_,_,_,_,μ,ν,_,_,_,dec,eq⟩ := optimum_attained n
  exact le_antisymm (optimum_le_pinScore n)
    ((pinScore_budget n).2.trans ((low_noise_lower (law n μ ν).push_id dec low).trans_eq eq))

/-- The unrestricted formula is equivalent to this one table test
on the open middle interval. Neither endpoint needs a certificate. -/
theorem pinScore_formula_iff :
    (∀ n : Noise, optimum n = pinScore n) ↔
    ∀ n : Noise, 0.11 < n.p → n.p < 3 / 10 → PinnedTableBound n (pinScore n) := by
  refine ⟨fun all n _ _ => (pinScore_table_iff n).mp (all n),?_⟩
  intro tables n
  rcases le_or_gt n.p 0.11 with lo | a
  · exact pinScore_of_low n (low_of_le lo)
  rcases lt_or_ge n.p (3/10) with b | hi
  · exact (pinScore_table_iff n).mpr (tables n a b)
  exact Weak.optimum_eq_pinScore n hi

/-- The same boundary in the form used by the three checker modes.
The first hypothesis is the threshold check. The other two runs cover
the moving value on either side of one fifth. -/
theorem pinScore_all_iff :
    (∀ n : Noise, optimum n = pinScore n) ↔
    FourReportBound ∧ ∀ n : Noise, star.p < n.p → n.p < 3 / 10 →
      PinnedTableBound n (pinScore n) := by
  have e := pinScore_sharp_iff (stop := 3/10) (by linarith only [star.hp.2])
  constructor
  · intro all
    obtain ⟨a,b⟩ := e.mp (fun n _ => all n)
    exact ⟨a,fun n lo hi => b n lo hi.le⟩
  rintro ⟨a,b⟩ n
  rcases lt_or_ge n.p (3/10) with lt | hi
  · refine e.mpr ⟨a,?_⟩ n lt.le
    intro m high bound
    rcases bound.eq_or_lt with eq | h
    · exact (pinScore_table_iff m).mp (Weak.optimum_eq_pinScore m eq.ge)
    exact b m high h
  exact Weak.optimum_eq_pinScore n hi

/-- The proposed value itself always has a binary-mask realization.
No verification hypothesis is needed for this direction. -/
theorem pinScore_binary (n : Noise) :
    ∃ (μ ν : Law Bool) (s : World Bool Bool → Bool × Bool),
      Decodes obs (raw obs s) ∧ worst (law n μ ν) obs (raw obs s) = pinScore n := by
  rcases lt_or_ge n.p star.p with low | high
  · let μ := uniform Bool
    obtain ⟨s,_,_,cost⟩ := attainable n μ μ
    let f (w : World Bool Bool) := (s w,false)
    refine ⟨μ,μ,f,raw_decodes _ _,?_⟩
    rw [pinScore_before n low.le,← target_eq n (low.le.trans star.hp.2),← cost,
      raw_worst,raw_worst]
    have eq : ∀ a b, f a = f b ↔ s a = s b := by simp [f]
    have c (i : Bool) : (law n μ μ).given f (obs i) = (law n μ μ).given s (obs i) :=
      congrArg (· - (law n μ μ).H (obs i)) ((law n μ μ).H_congr (by simp [eq]))
    rw [objective,objective,c,c,(law n μ μ).H_congr eq]
  obtain ⟨μ,ν,dec,eq,_⟩ := (pinScore_pinned n high).realize
  exact ⟨μ,ν,priority id id,dec,eq⟩

end Rati.Condensation.NoisyParity.Masks

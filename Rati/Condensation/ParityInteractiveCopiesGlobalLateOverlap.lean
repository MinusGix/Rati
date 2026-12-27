/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveCopiesGlobalLatePeak

/-!
# A reply that is safest under either choice of competitor
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive.Copies.Global.Late
open Real Set Priority Priority.Diagonal TwoReader Rati.Learning Dialogue

namespace LawData
variable (l : LawData)

/-- The advantage with a free opening starts strictly before
the fixed-opening tie. It suffices to know q < 1-2p and
the coarse bound q ≤ 3/20. -/
theorem overlap : l.onset < Uncertain.tieFraction l.n := by
  have r := zero_lt_one.trans (Uncertain.denominator l.n)
  have b : balanced l.n = l.q := (Uncertain.late l.high).symm
  rw [onset,Uncertain.tieFraction,div_lt_div_iff₀ l.up r,b]
  have c : 2*l.n.p < l.t := by
    have k : l.q < 1-2*l.n.p := rate_lt_corr l.n
    unfold t
    linarith only [k]
  have a : 2*l.t*l.t+l.t-2 > 0 := by nlinarith only [l.tmin,sq_nonneg (l.t-17/20)]
  have d := mul_pos (sub_pos.mpr c) (show 0 < 2*l.t*l.t+l.t-1 by linarith only [a])
  have f := mul_pos (sub_pos.mpr l.tmax) a
  have h : (1-l.n.p)*l.s < l.t*(1-(1+l.t)*l.n.p) := by
    unfold s
    linarith only [d,f]
  rw [show 2-l.q = 1+l.t by linarith only [l.sum],rise]
  linarith only [mul_lt_mul_of_pos_left h l.tpos]

/-- A reply attains the best worst loss both with its opening
fixed and against the full menu. Only the rare disagreement
mark works under both benchmarks short of complete uncertainty. -/
theorem safest {μ : Law Bool} {i : Binary.Report} (e : μ.p i.2 = l.q) (m : Mode) :
    (Uncertain.Protects l.n μ i (Uncertain.contamination l.n l.c) m
        (Uncertain.rareCap l.q (Uncertain.total l.c) (Uncertain.disagreement l.n l.c)) ∧
      l.loss (decide (m = .rare)) = l.loss true) ↔
      m = .rare ∨ m = .both ∧ l.c = 1 := by
  rw [q,(Uncertain.late_policy e l.high l.range).2]
  by_cases a : m = .rare
  · simp [a]
  rw [decide_eq_false a,eq_comm (a := l.loss false),l.tie_iff,or_iff_right a,or_iff_right a]
  refine ⟨fun ⟨⟨g,k⟩,v⟩ => ⟨g,v.resolve_left (l.overlap.trans_le k).not_ge⟩,?_⟩
  rintro ⟨g,k⟩
  exact ⟨⟨g,(Uncertain.fraction_mem l.n).2.le.trans k.ge⟩,.inr k⟩

end LawData

end Rati.Condensation.NoisyParity.Masks.Interactive.Copies.Global.Late

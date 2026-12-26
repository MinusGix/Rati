/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityParallelStart

/-!
# When fixed finite private laws help immediately
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Parallel
open Real Set Priority Priority.Diagonal Local TwoReader Words.Silence

variable {U V : Type} [Fintype U] [Fintype V] {n m : Noise}
  {μ : Law U} {ν : Law V}

/-- The two laws can realize the common rate at the first crossing. -/
def Fits (μ : Law U) (ν : Law V) :=
  Weak.HasEvent μ (balanced threshold) ∧ Weak.HasEvent ν (balanced threshold)

/-- One fixed pair of marks works all the way up to the unmasked
switch, including that switch. -/
theorem Fits.wins (fit : Fits μ ν) (up : threshold.p < n.p) (lo : n.p ≤ pivot.p) :
    Wins n μ ν := by
  rw [Wins,plain_bit lo]
  refine ⟨_,marks n fit.1 fit.2,?_⟩
  have h := balanced_half threshold
  have d := flip_lt up
  have shift := (carry_trial up.le h h).2.2.1
  have k : side threshold.p (balanced threshold) = binEntropy threshold.p := equal_cost
  have s : side n.p (balanced threshold) < binEntropy n.p := by
    linarith only [k,d,shift,mul_lt_of_lt_one_left (sub_pos.mpr d) (balanced_lt_one threshold)]
  have j := joint_noise up.le h h
  rw [balanced_joint,k] at j
  exact max_lt (max_lt s s) (j.trans_lt d)

/-- Equality of the earliest possible onset forces the two event
probabilities. The gate and other joint rules are unavailable. -/
theorem start_eq : start μ ν = threshold.p ↔ Fits μ ν := by
  constructor
  · intro e
    obtain ⟨c,a,b⟩ := (competes_iff threshold_lt_pivot).mpr
      (show start μ ν ≤ threshold.p from e.le)
    rw [← before (n := threshold) le_rfl] at b
    have k := (table_iff threshold (Axis.ofMask μ) (Axis.ofMask ν) c.1 c.2).mp
      (maxExcess_le.mp b)
    rcases k with ⟨_,bit,_⟩|⟨_,tests⟩
    · exact (a bit).elim
    exact tests.events
  intro fit
  refine le_antisymm (le_of_not_gt fun lt => ?_) (start_mem μ ν).1
  obtain ⟨p,u,v⟩ := exists_between lt
  have a := v.le.trans (start_mem μ ν).2
  let k : Noise := ⟨p,threshold.pos.trans u,a.trans_lt pivot.small⟩
  exact v.not_ge (fit.wins (n := k) u a).after_start.le

theorem onset_iff :
    (∀ ε : ℝ, 0 < ε → ∃ n : Noise,
      n.p ∈ Ioo threshold.p (threshold.p + ε) ∧ Wins n μ ν) ↔ Fits μ ν := by
  constructor
  · intro near
    apply start_eq.mp
    refine le_antisymm (le_of_not_gt fun lt => ?_) (start_mem μ ν).1
    obtain ⟨n,h,k⟩ := near _ (sub_pos.mpr lt)
    linarith only [h.2,k.after_start]
  intro fit ε pos
  obtain ⟨p,l,r⟩ := exists_between
    (lt_min (lt_add_of_pos_right threshold.p pos) threshold_lt_pivot)
  obtain ⟨a,b⟩ := lt_min_iff.mp r
  exact ⟨⟨p,threshold.pos.trans l,b.trans pivot.small⟩,⟨l,a⟩,fit.wins l b.le⟩

end Rati.Condensation.NoisyParity.Masks.Parallel

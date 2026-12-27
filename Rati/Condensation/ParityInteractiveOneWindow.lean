/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveOneFixed
import Rati.Condensation.ParityParallelAtomBounds
import Rati.Condensation.ParityParallelRange

/-!
# The exact saving interval for one message and prescribed laws
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive.OneWay
open Real Set Priority Priority.Diagonal Local Parallel TwoReader

open Words.Silence

variable {U V : Type} [Fintype U] [Fintype V]
  {μ : Law U} {ν : Law V} {n : Noise}

theorem free_le (n : Noise) (μ : Law U) (ν : Law V) :
    Interactive.price n 1 ≤ fixed n μ ν := by
  obtain ⟨z,k,e⟩ := (fixed_min n μ ν).1
  exact (Interactive.minimum n 1).2 ⟨_,(Interactive.protocol 1).of_available k,e⟩

theorem fixed_ge (n : Noise) (μ : Law U) (ν : Law V) :
    Parallel.value n ≤ fixed n μ ν := by
  obtain ⟨w,h,e⟩ := (solo_min n μ).1
  obtain ⟨z,k,f⟩ := (solo_min n ν).1
  exact le_min ((available_lower h).trans_eq e) ((available_lower k).trans_eq f)

theorem separate (h : fixed n μ ν < plain n) : Wins n μ ν := by
  rcases min_lt_iff.mp h with l|l
  · obtain ⟨q,r,a,e⟩ := solo_events n μ
    have z := Weak.HasEvent.empty ν
    exact ⟨_,reveals n a ⟨z,z,by norm_num⟩,e.trans_lt l⟩
  obtain ⟨q,r,a,e⟩ := solo_events n ν
  have z := Weak.HasEvent.empty μ
  refine ⟨_,reveals n ⟨z,z,by norm_num⟩ a,?_⟩
  have b : maxExcess (revealCosts n 0 0 q r) = maxExcess (charges n q r) := by
    simp only [charges,revealCosts,maxExcess]
    rw [rect_swap,max_comm (revealPrice _ _ _)]
  exact (b.trans e).trans_lt l

private theorem least_unit (μ : Law U) :
    leastAtom μ (uniform Unit) = μ.p (smallest μ) := by
  rw [leastAtom,min_eq_left]
  simpa [uniform] using μ.p.le_one (smallest μ)

/-- Once silence is competitive, a second separate sender can
never extend the range of noise with a saving. -/
theorem late (hi : pivot.p ≤ n.p) : fixed n μ ν < plain n ↔ Wins n μ ν := by
  refine ⟨separate,fun k => ?_⟩
  rw [fixed_lt]
  have a := (high_iff hi).mp k
  rcases le_total (μ.p (smallest μ)) (ν.p (smallest ν)) with l|l
  · refine .inl ((high_iff hi).mpr ?_)
    rwa [least_unit,← show leastAtom μ ν = _ from min_eq_left l]
  refine .inr ((high_iff hi).mpr ?_)
  rwa [least_unit,← show leastAtom μ ν = _ from min_eq_right l]

/-- The lower endpoint can depend on every event of both laws. -/
def firstNoise (μ : Law U) (ν : Law V) :=
  min (start μ (uniform Unit)) (start ν (uniform Unit))

theorem early (lo : n.p ≤ pivot.p) : fixed n μ ν < plain n ↔ firstNoise μ ν < n.p := by
  rw [fixed_lt,firstNoise,min_lt_iff]
  exact or_congr (early_iff lo) (early_iff lo)

theorem range (μ : Law U) (ν : Law V) :
    firstNoise μ ν ∈ Icc switchNoise.p pivot.p := by
  refine ⟨le_of_not_gt fun h => ?_,(min_le_left _ _).trans (start_mem _ _).2⟩
  exact (lt_irrefl switchNoise.p) (OneWay.helps_iff.mp
    ((free_le _ _ _).trans_lt ((early order.2.le).mpr h)))

/-- The lower endpoint may change with a second sender.
The upper endpoint is exactly the same rarest-atom test. -/
theorem interval :
    fixed n μ ν < plain n ↔ n.p ∈ Ioo (firstNoise μ ν) (stop μ ν).p := by
  refine ⟨fun h => ⟨?_,(separate h).before_stop⟩,fun h => ?_⟩
  · rcases le_or_gt n.p pivot.p with l|l
    · exact (early l).mp h
    exact (range μ ν).2.trans_lt l
  rcases le_total n.p pivot.p with l|l
  · exact (early l).mpr h.1
  exact (late l).mpr ((high_iff l).mpr (before_stop.mp h.2))

/-- An atom which is ever useful to separate senders is already
useful to one of them alone, possibly at another noise. -/
theorem ever :
    (∃ n, fixed n μ ν < plain n) ↔ leastAtom μ ν < atomCut := by
  rw [← nonempty_iff]
  exact ⟨fun ⟨n,k⟩ => ⟨n,separate k⟩,fun ⟨_,k⟩ => ⟨_,(late le_rfl).mpr k.center⟩⟩

end Rati.Condensation.NoisyParity.Masks.Interactive.OneWay

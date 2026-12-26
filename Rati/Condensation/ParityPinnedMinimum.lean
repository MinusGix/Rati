/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityPinning
import Rati.Condensation.ParityMaskMinimum
import Rati.Condensation.ParityInterpolation

/-!
# From the priority solution to the unrestricted minimum

The binary priority rule gives an unconditional upper bound. For the
converse the only remaining hypothesis concerns small tables with one
frequent label. The interval verification is separate from Lean.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks
open Real TwoReader Priority

/-- This is the additional table claim for a given noise and score.
The label need only have surprise below twice the proposed score. -/
def PinnedTableBound (n : Noise) (t : ℝ) : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (x : Axis I) (y : Axis J) (s : I × J → Fin 16),
    Fintype.card I ≤ 4 → Fintype.card J ≤ 4 →
    (∃ z, 0 < (Axis.table n x y).mass s z ∧ -log ((Axis.table n x y).mass s z) < 2*t) →
    t ≤ Axis.cost n x y s

/-- A sufficient certificate for the table claim. The offsets may be
the true values, or affine bounds valid on a whole interval of noise. -/
theorem pinned_of_prices {n : Noise} {t : ℝ} (cap : 2 * t ≤ -log (1 - 0.356))
    (cover : ∀ {I J : Type} [Fintype I] [Fintype J] (x : Axis I) (y : Axis J)
      (s : I × J → Fin 16), Fintype.card I ≤ 4 → Fintype.card J ≤ 4 →
        ∀ z, 1 - (Axis.table n x y).mass s z < 0.356 →
          ∃ (w : Prices) (u v : ℝ), t ≤ u ∧ v ≤ log 2 - binEntropy n.p - t ∧
            0 ≤ w.adjusted u v (Axis.table n x y) Prod.fst Prod.snd s z) :
    PinnedTableBound n t := by
  rintro I J _ _ x y s hi hj ⟨z,pos,small⟩
  have le := (log_lt_log_iff (by norm_num : (0 : ℝ) < 1-0.356) pos).mp
    (neg_lt_neg_iff.mp (small.trans_le cap))
  have rare : 1 - (Axis.table n x y).mass s z < 0.356 := by linarith
  obtain ⟨w,u,v,hu,hv,ok⟩ := cover x y s hi hj z rare
  exact w.exclude_adjusted n x y s z hu hv rare ok

theorem Axis.frequent_below {n : Noise} {t : ℝ} (cap : 2 * t ≤ binEntropy n.p)
    {I J S : Type} [Fintype I] [Fintype J]
    {x : Axis I} {y : Axis J} {s : I × J → S} (cheap : Axis.cost n x y s < t) :
    ∃ z, 0 < (Axis.table n x y).mass s z ∧ -log ((Axis.table n x y).mass s z) < 2*t := by
  obtain ⟨U,V,_,_,μ,ν,f,le,mass,_⟩ := Axis.to_masks n x y s
  have lt := le.trans_lt cheap
  rw [objective,max_lt_iff,max_lt_iff] at lt
  obtain ⟨e,h⟩ := common_label_of_le (law n μ ν).push_id f cap
    (by simp only [Function.comp_id]; linarith only [lt.1.1,lt.1.2])
  exact ⟨f e,by rw [← mass]; exact ⟨(law n μ ν).mass_pos f e,h⟩⟩

/-- Any attainable upper bound within the AND budget is sharp exactly
when the frequent-label table bound holds at this score. -/
theorem optimum_eq_iff_table {n : Noise} {t : ℝ} (upper : optimum n ≤ t)
    (cap : 2 * t ≤ binEntropy n.p) : optimum n = t ↔ PinnedTableBound n t := by
  constructor
  · intro eq I J _ _ x y s hi hj _
    rw [← eq]
    exact csInf_le (Padded.compact_scores n).bddBelow ((Padded.mem_scores n).mpr
      ⟨I,J,inferInstance,inferInstance,x,y,s,hi,hj,rfl⟩)
  · intro bound
    refine le_antisymm upper ?_
    obtain ⟨U,V,_,_,μ,ν,f,_,_,dec,eq⟩ := optimum_attained n
    obtain ⟨I,J,_,_,x,y,s,hi,hj,le⟩ := Axis.reduce_model (law n μ ν).push_id dec
    apply le_trans _ (le.trans_eq eq)
    exact le_of_not_gt (fun lt => lt.not_ge (bound x y s hi hj (Axis.frequent_below cap lt)))

namespace Priority.Pinned
variable {n : Noise} {t : ℝ} (root : Pinned n t)
include root

theorem upper : optimum n ≤ t := by
  obtain ⟨μ,ν,dec,eq,_⟩ := root.realize
  exact (optimum_le (law n μ ν).push_id dec).trans_eq eq

theorem frequent {I J S : Type} [Fintype I] [Fintype J]
    {x : Axis I} {y : Axis J} {s : I × J → S} (cheap : Axis.cost n x y s < t) :
    ∃ z, 0 < (Axis.table n x y).mass s z ∧ -log ((Axis.table n x y).mass s z) < 2*t :=
  Axis.frequent_below (by linarith only [root.1.2]) cheap

/-- Exact gap between the unconditional priority result and its
unrestricted counterpart, allowing arbitrary finite extensions. -/
theorem optimum_eq_iff : optimum n = t ↔ PinnedTableBound n t :=
  optimum_eq_iff_table root.upper (by linarith only [root.1.2])

end Priority.Pinned

theorem optimum_le_pinScore (n : Noise) : optimum n ≤ pinScore n := by
  rcases le_total n.p star.p with low | high
  · rw [pinScore_before n low, ← target_eq n (low.trans star.hp.2)]
    exact (optimum_bounds n).2
  exact (pinScore_pinned n high).upper

/-- The two finite checks together are equivalent to the single score
formula up to any specified endpoint at or above the crossing. -/
theorem pinScore_sharp_iff {stop : ℝ} (enough : star.p ≤ stop) :
    (∀ n : Noise, n.p ≤ stop → optimum n = pinScore n) ↔
    FourReportBound ∧ ∀ n : Noise, star.p < n.p → n.p ≤ stop →
      PinnedTableBound n (pinScore n) := by
  constructor
  · intro exactScore
    refine ⟨sharp_iff.mpr ?_,fun n high hi =>
      (pinScore_pinned n high.le).optimum_eq_iff.mp (exactScore n hi)⟩
    intro n
    refine ⟨?_,helps_of_above n⟩
    intro win
    by_contra! low
    have lt := (helps_iff_optimum_lt n).mp win
    rw [exactScore n (low.trans enough),pinScore_before n low,
      target_eq n (low.trans star.hp.2)] at lt
    exact lt.false
  · rintro ⟨before,after⟩ n hi
    rcases le_or_gt n.p star.p with low | high
    · rw [pinScore_before n low, ← target_eq n (low.trans star.hp.2)]
      exact (optimum_eq_iff n before).mpr low
    exact (pinScore_pinned n high.le).optimum_eq_iff.mpr (after n high hi)

end Rati.Condensation.NoisyParity.Masks

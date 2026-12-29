/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RatiSLTExamples.RewardLinks
import Rati.Learning.BinaryLinkExamples

/-!
# Equal single-bit accuracy, different population thresholds

The j-th person's bit reaches its recipient with guessing advantage
proportional to j to the power −β. A receiver who knows which bits
were erased can learn up to β = 1. With unmarked flips the sharp
endpoint is β = 1/2, even with a central sender and feedback.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Saturating
open Rati.Learning MeasureTheory Set Filter BinaryEvidence ProbePlan
open ProbeResponse BinaryEvidence.HistoryModel ProbabilityTheory Panel.OneBit
open scoped Topology

open Channel.TwoState BinaryLink Panel

variable {β : ℝ}

def errorRate (β : ℝ) (j : ℕ) := (1 - decay β (j + 1)) / 2

theorem errorRate_mem (hb : 0 ≤ β) (j : ℕ) : errorRate β j ∈ Icc (0 : ℝ) (1 / 2) := by
  have b := (abs_le.mp (abs_decay_le_one hb (Nat.succ_pos j))).2
  have a : 0 ≤ decay β (j + 1) := by unfold decay; positivity
  unfold errorRate
  constructor <;> linarith

def flips (hb : 0 ≤ β) (i : ℕ) (j : Fin i) := symmetric _ (errorRate_mem hb j.val)

def erasures (hb : 0 ≤ β) (i : ℕ) (j : Fin i) := erase _ (errorRate_mem hb j.val)

theorem total_flips (hb : 0 ≤ β) (i : ℕ) :
    total (flips hb i) = DiscountProbe.strength (cumulative (decay β) i) := by
  unfold BinaryLink.total DiscountProbe.strength
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [flips, flip_strength]
  unfold errorRate cumulative
  ring

theorem total_erasures (hb : 0 ≤ β) (i : ℕ) :
    total (erasures hb i) = DiscountProbe.strength (cumulative (decay (β / 2)) i) := by
  unfold BinaryLink.total DiscountProbe.strength
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [erasures, erasure_strength, cumulative, decay_sq, show 2 * (β / 2) = β by ring]
  unfold errorRate decay
  ring

theorem flips_iff (hb : 0 ≤ β) :
    Tendsto (fun i => total (flips hb i)) atTop atTop ↔ β ≤ 1 / 2 := by
  simp_rw [total_flips]
  exact cumulative_decay_diverges_iff _

theorem erasures_iff (hb : 0 ≤ β) :
    Tendsto (fun i => total (erasures hb i)) atTop atTop ↔ β ≤ 1 := by
  simp_rw [total_erasures]
  rw [cumulative_decay_diverges_iff]
  constructor <;> intro h <;> linarith

variable {K : Set (ℝ × ℝ)} [CompactSpace K] {α : ℝ}
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace.SeparableSpace X] {f : K → X}

/-- At each stage i take i people and i actions per person. Everyone
sends a single bit. In the separating range independent local tests
succeed through erasures, while arbitrary central encoders with feedback
fail through flips of the same one-bit guessing accuracy. -/
theorem local_beats_feedback (ha : 0 < α) (hy : ∀ w : K, 0 ≤ w.val.2)
    (hf : Continuous f) (hi : (range f).Infinite) (hz : RespectsZero f)
    (hb : β ∈ Ioc (1 / 2 : ℝ) 1) :
    let hb' : 0 ≤ β := by linarith [hb.1]
    Survey.Local (restricted α K).panel (featureLaw f) id
      (fun i => Fin (i + 1)) (erasures hb') ∧
    ¬ Central (flips hb') ((restricted α K).panel.experiments id id) (featureLaw f) := by
  dsimp only
  have hb' : 0 ≤ β := by linarith [hb.1]
  rw [reward_local_iff ha hy hf hi, reward_central_iff (N := id) (n := id)
    (Y := fun _ => Bool) (L := flips hb') ha hy hf hi, flips_iff, erasures_iff]
  refine ⟨⟨hz, tendsto_id, hb.2, ?_⟩, fun t => hb.1.not_ge t.2.2⟩
  simp only [Fintype.card_fin]
  exact tendsto_atTop_mono (fun i => Nat.le_succ i) tendsto_id

end Rati.SLT.DiscountProbe.Saturating

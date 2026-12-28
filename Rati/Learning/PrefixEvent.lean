/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.ListRecovery
import Rati.Learning.SampleStream

/-!
# Passing from finite deadlines to an unbounded search

Success at any time is a countable union of cylinder events. The
probabilities of success by finite deadlines increase to its probability.
-/

noncomputable section
namespace Rati.Learning.Classification
open Function Set Filter Topology MeasureTheory ProbDist

variable {E : Type*}

/-- A condition evaluated on each newly available prefix. -/
abbrev PrefixEvent (E : Type*) := Reports E Prop

namespace PrefixEvent

variable (P : PrefixEvent E)

/-- Whether the condition has held at least once by time `n`. -/
def byTime (n : ℕ) (w : Fin n → E) :=
  ∃ k, ∃ h : k ≤ n, P k (w ∘ Fin.castLE h)

/-- All streams on which the condition ever holds. -/
def ever : Set (ℕ → E) := {x | ∃ n, P n (samplePrefix n x)}

theorem byTime_prefix (n : ℕ) (x : ℕ → E) :
    P.byTime n (samplePrefix n x) ↔ ∃ k ≤ n, P k (samplePrefix k x) := by
  constructor
  · rintro ⟨k,h,hk⟩
    exact ⟨k,h,hk⟩
  rintro ⟨k,h,hk⟩
  exact ⟨k,h,hk⟩

theorem byTime_ever (n : ℕ) :
    {x | P.byTime n (samplePrefix n x)} ⊆ P.ever := by
  intro x hx
  obtain ⟨k,_,hk⟩ := (P.byTime_prefix n x).mp hx
  exact ⟨k,hk⟩

theorem ever_mono {Q : PrefixEvent E} (h : ∀ n w, P n w → Q n w) :
    P.ever ⊆ Q.ever := by
  rintro x ⟨n,hn⟩
  exact ⟨n,h n _ hn⟩

variable [MeasurableSpace E] [MeasurableSingletonClass E]

theorem measurable_ever [Countable E] : MeasurableSet P.ever := by
  rw [ever, Set.ofPred_exists]
  exact MeasurableSet.iUnion fun n =>
    (measurable_prefix n) (show MeasurableSet {w | P n w} from MeasurableSet.of_discrete)

variable [Fintype E]

theorem byTime_le (p : ProbDist E ℝ) (n : ℕ) :
    (p.iid n).chance (P.byTime n) ≤ p.stream.real P.ever := by
  rw [← p.prefix_chance_real]
  exact measureReal_mono (P.byTime_ever n)

theorem tendsto_byTime (p : ProbDist E ℝ) :
    Tendsto (fun n => (p.iid n).chance (P.byTime n)) atTop (𝓝 (p.stream.real P.ever)) := by
  let S (n : ℕ) := {x | P.byTime n (samplePrefix n x)}
  have hm : Monotone S := by
    intro i j hij x hx
    obtain ⟨k,hk,h⟩ := (P.byTime_prefix i x).mp hx
    exact (P.byTime_prefix j x).mpr ⟨k,hk.trans hij,h⟩
  have he : (⋃ n, S n) = P.ever := by
    refine Subset.antisymm (iUnion_subset P.byTime_ever) ?_
    rintro x ⟨k,hk⟩
    exact mem_iUnion.mpr ⟨k,(P.byTime_prefix k x).mpr ⟨k,le_rfl,hk⟩⟩
  have ht := tendsto_measure_iUnion_atTop (μ := p.stream) hm
  rw [he] at ht
  have hl := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp ht
  exact hl.congr' (Eventually.of_forall fun n => p.prefix_chance_real n (P.byTime n))

end PrefixEvent

end Rati.Learning.Classification

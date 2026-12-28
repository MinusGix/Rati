/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.StreamProduct
import Rati.Learning.EmpiricalFrequency
import Rati.Learning.Measure

/-!
# Finite samples on a common probability space

An event observed by time `n` has exactly the probability used in the
finite-sample theory. No independence between different prefixes is needed.
-/

noncomputable section
namespace Rati.Learning.ProbDist
open MeasureTheory Set Filter Topology

variable {E : Type*} [Fintype E] [MeasurableSpace E] (p : ProbDist E ℝ)

/-- Draw forever from one fixed population. -/
def stream : Measure (ℕ → E) := Measure.infinitePi fun _ : ℕ => p.toPMF.toMeasure

instance : IsProbabilityMeasure p.stream := by unfold stream; infer_instance

variable [MeasurableSingletonClass E]

theorem measure_chance (P : E → Prop) :
    p.toPMF.toMeasure {x | P x} = ENNReal.ofReal (p.chance P) := by
  classical
  rw [PMF.toMeasure_apply _ MeasurableSet.of_discrete, tsum_fintype, chance, expect,
    ENNReal.ofReal_sum_of_nonneg (fun x _ => mul_nonneg (p.nonneg x)
      (by split <;> norm_num))]
  exact Finset.sum_congr rfl fun x _ => by by_cases h : P x <;> simp [h]

theorem map_prefix (n : ℕ) :
    p.stream.map (samplePrefix n) = (p.iid n).toPMF.toMeasure := by
  apply Measure.ext_of_singleton
  intro w
  rw [stream, prefix_singleton, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    toPMF_apply, iid_apply, ENNReal.ofReal_prod_of_nonneg (fun i _ => p.nonneg (w i))]
  exact Finset.prod_congr rfl fun i _ =>
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)

theorem prefix_chance (n : ℕ) (P : (Fin n → E) → Prop) :
    p.stream {x | P (samplePrefix n x)} = ENNReal.ofReal ((p.iid n).chance P) := by
  rw [← measure_chance, ← map_prefix, Measure.map_apply (measurable_prefix n)
    MeasurableSet.of_discrete]
  rfl

/-- The real probability of a prefix event. -/
theorem prefix_chance_real (n : ℕ) (P : (Fin n → E) → Prop) :
    p.stream.real {x | P (samplePrefix n x)} = (p.iid n).chance P := by
  rw [measureReal_def, prefix_chance, ENNReal.toReal_ofReal (chance_nonneg _ _)]

variable {sizes : ℕ → ℕ} {Q : ∀ i, (Fin (sizes i) → E) → Prop}

/-- Bound the probability of ever seeing an event along an arbitrary schedule.
No assumptions on monotonicity or independence of the checks are needed. -/
theorem checks_le {b : ℕ → ℝ} (hb : Summable b)
    (h : ∀ i, (p.iid (sizes i)).chance (Q i) ≤ b i) :
    p.stream.real {x | ∃ i, Q i (samplePrefix (sizes i) x)} ≤ ∑' i, b i := by
  have hn (i : ℕ) : 0 ≤ b i := (chance_nonneg _ _).trans (h i)
  have he : p.stream {x | ∃ i, Q i (samplePrefix (sizes i) x)} ≤
      ENNReal.ofReal (∑' i, b i) := by
    rw [ofPred_exists, ENNReal.ofReal_tsum_of_nonneg hn hb]
    apply (measure_iUnion_le _).trans
    apply tsum_le_tsum
    intro i
    dsimp only
    rw [prefix_chance]
    exact ENNReal.ofReal_le_ofReal (h i)
  rw [measureReal_def,← ENNReal.toReal_ofReal (tsum_nonneg hn)]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top he

theorem ae_checks (h : Summable fun i => (p.iid (sizes i)).chance (Q i)) :
    ∀ᵐ x ∂p.stream, ∀ᶠ i in atTop, ¬ Q i (samplePrefix (sizes i) x) := by
  apply ae_eventually_notMem (s := fun i => {x | Q i (samplePrefix (sizes i) x)})
  simp only [prefix_chance]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => (p.iid (sizes i)).chance_nonneg (Q i)) h]
  exact ENNReal.ofReal_ne_top

/-- The first Borel–Cantelli lemma, stated entirely in terms of finite samples. -/
theorem ae_prefix {P : ∀ n, (Fin n → E) → Prop}
    (h : Summable fun n => (p.iid n).chance (P n)) :
    ∀ᵐ x ∂p.stream, ∀ᶠ n in atTop, ¬ P n (samplePrefix n x) :=
  p.ae_checks (sizes := id) (Q := P) h

/-- Eventual truth on almost every stream implies success probability
tending to one on ordinary finite samples. -/
theorem tendsto_chance {P : ∀ n, (Fin n → E) → Prop}
    (h : ∀ᵐ x ∂p.stream, ∀ᶠ n in atTop, P n (samplePrefix n x)) :
    Tendsto (fun n => (p.iid n).chance (P n)) atTop (𝓝 1) := by
  let S (n : ℕ) := {x | ∀ k ≥ n, P k (samplePrefix k x)}
  have hm : Monotone S := fun _ _ hnk _ hx j hj => hx j (hnk.trans hj)
  have he : p.stream (⋃ n, S n) = 1 := by
    rw [← measure_univ (μ := p.stream)]
    apply measure_congr
    filter_upwards [h] with x hx
    have hx' : x ∈ ⋃ n, S n := mem_iUnion.mpr (eventually_atTop.1 hx)
    exact ⟨fun _ => mem_univ _, fun _ => hx'⟩
  have ht := tendsto_measure_iUnion_atTop (μ := p.stream) hm
  rw [he] at ht
  have hl : Tendsto (fun n => ENNReal.ofReal ((p.iid n).chance (P n))) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le ht tendsto_const_nhds ?_ ?_
    · intro n
      dsimp only [Function.comp_apply]
      rw [← prefix_chance]
      exact measure_mono fun _ hx => hx n le_rfl
    intro n
    dsimp only
    rw [← prefix_chance]
    exact prob_le_one
  simpa [Function.comp_def, ENNReal.toReal_ofReal (chance_nonneg _ _)] using
    (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp hl

end Rati.Learning.ProbDist

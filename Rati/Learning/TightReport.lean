/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.HighProbability
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-! # Lifting local limits along a tight statistic

Restrict the high-probability filter to records whose statistic approaches z.
A calculation on this filter can use any other high-probability input from
the same data, with no independence or sufficiency hypotheses. Compactness
then turns these local calculations into a single stochastic approximation.
-/

noncomputable section
namespace Rati.Learning
open MeasureTheory Filter Set
open scoped Topology

variable {ι Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {L : Filter ι} [TopologicalSpace E] {Z : ι → Ω → E}

def atStatistic (P : Measure Ω) [IsProbabilityMeasure P] (L : Filter ι)
    (Z : ι → Ω → E) (z : E) : Filter (ι × Ω) :=
  highProbability P L ⊓ comap (Function.uncurry Z) (𝓝 z)

theorem atStatistic.le (P : Measure Ω) [IsProbabilityMeasure P] (L : Filter ι)
    (Z : ι → Ω → E) (z : E) : atStatistic P L Z z ≤ highProbability P L :=
  inf_le_left

theorem atStatistic.fst (P : Measure Ω) [IsProbabilityMeasure P] (L : Filter ι)
    (Z : ι → Ω → E) (z : E) : Tendsto Prod.fst (atStatistic P L Z z) L :=
  (highProbability.fst P L).mono_left (atStatistic.le P L Z z)

theorem atStatistic.stat (P : Measure Ω) [IsProbabilityMeasure P] (L : Filter ι)
    (Z : ι → Ω → E) (z : E) :
    Tendsto (fun i => Z i.1 i.2) (atStatistic P L Z z) (𝓝 z) :=
  tendsto_comap.mono_left inf_le_right

/-- The compact set may depend on the error probability. Only the
tail of the sequence is constrained. -/
def TightAlong (P : Measure Ω) (L : Filter ι) (Z : ι → Ω → E) : Prop :=
  ∀ ε > (0 : ℝ), ∃ K : Set E, IsCompact K ∧ ∀ᶠ i in L, P.real {ω | Z i ω ∉ K} ≤ ε

theorem TightAlong.eventually (ht : TightAlong P L Z) {p : ι × Ω → Prop}
    (h : ∀ z, ∀ᶠ i in atStatistic P L Z z, p i) :
    ∀ᶠ i in highProbability P L, p i := by
  apply highProbability.of_confidence
  intro ε hε
  obtain ⟨K, hk, he⟩ := ht ε hε
  refine ⟨fun i => Z i.1 i.2 ∈ K, he, ?_⟩
  refine hk.induction_on (p := fun s => ∀ᶠ i in highProbability P L, Z i.1 i.2 ∈ s → p i)
    (Eventually.of_forall fun _ h => h.elim) ?_ ?_ ?_
  · exact fun _ _ hst hs => hs.mono fun i hi hz => hi (hst hz)
  · exact fun _ _ hs ht => (hs.and ht).mono fun _ hi hz => hz.elim hi.1 hi.2
  intro z _
  obtain ⟨s, hs, t, htz, hm⟩ := eventually_inf.mp (h z)
  obtain ⟨u, hu, hu'⟩ := mem_comap.mp htz
  exact ⟨u, mem_nhdsWithin_of_mem_nhds hu, eventually_of_mem hs fun i hi hz =>
    hm i ⟨hi, hu' hz⟩⟩

theorem TightAlong.tendsto (ht : TightAlong P L Z) {F : Type*} {f : ι × Ω → F} {l : Filter F}
    (h : ∀ z, Tendsto f (atStatistic P L Z z) l) : Tendsto f (highProbability P L) l :=
  tendsto_iff_forall_eventually_mem.mpr fun _ hs =>
    ht.eventually fun z => (h z).eventually (eventually_mem_set.mpr hs)

variable {F : Type*} [SeminormedAddCommGroup F] {Y : ι → Ω → F} {g : E → F}

theorem TightAlong.error (ht : TightAlong P L Z) (hg : Continuous g)
    (h : ∀ z, Tendsto (fun i => Y i.1 i.2) (atStatistic P L Z z) (𝓝 (g z))) :
    TendstoInMeasure P (Y - fun i => g ∘ Z i) L 0 := by
  refine (highProbability.constant (a := (0 : F))).mpr (ht.tendsto fun z => ?_)
  simpa only [sub_self, Pi.sub_apply, Function.comp_apply] using
    (h z).sub ((hg.tendsto z).comp (atStatistic.stat P L Z z))

variable [MeasurableSpace E] [OpensMeasurableSpace E] [MeasurableSpace F] [BorelSpace F]
  [SecondCountableTopology F] [L.IsCountablyGenerated] {Ω' : Type*} [MeasurableSpace Ω']
  {Q : Measure Ω'} [IsProbabilityMeasure Q] {X : Ω' → E}

theorem TightAlong.limit (ht : TightAlong P L Z)
    (hZ : TendstoInDistribution Z L X (fun _ => P) Q) (hY : ∀ i, AEMeasurable (Y i) P)
    (hg : Continuous g)
    (h : ∀ z, Tendsto (fun i => Y i.1 i.2) (atStatistic P L Z z) (𝓝 (g z))) :
    TendstoInDistribution Y L (g ∘ X) (fun _ => P) Q :=
  tendstoInDistribution_of_tendstoInMeasure_sub _ _ (hZ.continuous_comp hg)
    (ht.error hg h) hY

end Rati.Learning

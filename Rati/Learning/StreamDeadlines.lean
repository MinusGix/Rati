/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.StreamRegions

/-!
# Necessary conditions at a finite deadline

For any continuously parameterized stream, let a confidence sequence
exclude the truth with probability at most δ. If the probability of ever
reaching m answers is greater than (m+1)δ, one neighborhood of the
entire set of parameters giving this law admits a menu of size m.
-/

noncomputable section
namespace Rati.Learning.Classification

open Function Set Filter MeasureTheory ProbDist
open scoped Topology ENNReal

variable {Θ W E A : Type*} {m : ℕ}

namespace PrefixEvent

def deadline (D : PrefixEvent E) (n : ℕ) :=
  samplePrefix n ⁻¹' {a | D.byTime n a}

theorem deadline_subset (D : PrefixEvent E) (n : ℕ) : D.deadline n ⊆ D.ever :=
  D.byTime_ever n

theorem deadline_limit [MeasurableSpace E] (D : PrefixEvent E)
    (μ : Measure (ℕ → E)) [IsFiniteMeasure μ] :
    Tendsto (fun n => μ.real (D.deadline n)) atTop (𝓝 (μ.real D.ever)) := by
  have hm : Monotone D.deadline := by
    intro i j hij s hs
    obtain ⟨k,hk,h⟩ := (D.byTime_prefix i s).mp hs
    exact (D.byTime_prefix j s).mpr ⟨k,hk.trans hij,h⟩
  have he : (⋃ n, D.deadline n) = D.ever := by
    refine Subset.antisymm (iUnion_subset D.deadline_subset) ?_
    rintro s ⟨k,hk⟩
    exact mem_iUnion.mpr ⟨k,(D.byTime_prefix k s).mpr ⟨k,le_rfl,hk⟩⟩
  have ht := tendsto_measure_iUnion_atTop (μ := μ) hm
  rw [he] at ht
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp ht

theorem ever_full [MeasurableSpace E] (D : PrefixEvent E)
    {μ : Measure (ℕ → E)} [IsProbabilityMeasure μ] (h : ∀ᵐ x ∂μ, x ∈ D.ever) :
    μ.real D.ever = 1 := by
  have he : D.ever =ᵐ[μ] univ := h.mono fun _ hx => iff_of_true hx trivial
  rw [measureReal_congr he, measureReal_def, measure_univ, ENNReal.toReal_one]

end PrefixEvent

theorem finite_menu {S : Set A} (h : ∀ s : Finset A, ↑s ⊆ S → s.card = m + 1 → False) :
    ∃ s : Finset A, s.card ≤ m ∧ S ⊆ ↑s := by
  by_cases hs : S.Finite
  · refine ⟨hs.toFinset, ?_, by simp⟩
    by_contra! he
    obtain ⟨s,ht,hc⟩ := Finset.exists_subset_card_eq he
    exact h s (by simpa using (Finset.coe_subset.mpr ht)) hc
  obtain ⟨s,ht,hc⟩ := Set.Infinite.exists_subset_card_eq hs (m + 1)
  exact (h s ht hc).elim

theorem Regions.deadline_excluded (C : Regions E A) (s : Finset A)
    (h : m < s.card) (n : ℕ) :
    (C.narrows m).deadline n ⊆ ⋃ a ∈ s, (C.excludes a).deadline n := by
  intro x hx
  obtain ⟨j,hj,_,t,hc,ht⟩ := (PrefixEvent.byTime_prefix _ n x).mp hx
  have hs : ¬ (s : Set A) ⊆ ↑t :=
    fun hst => h.not_ge ((Finset.card_le_card (Finset.coe_subset.mp hst)).trans hc)
  obtain ⟨a,ha,he⟩ := not_subset.mp hs
  exact mem_iUnion₂.mpr ⟨a,ha,((C.excludes a).byTime_prefix n x).mpr
    ⟨j,hj,fun ht' => he (ht ht')⟩⟩

variable [MeasurableSpace E] [TopologicalSpace W]

/-- Continuity of each finite experiment, with no product assumption. -/
def PrefixContinuous (P : W → Measure (ℕ → E)) : Prop :=
  ∀ n (S : Set (Fin n → E)), Continuous (fun w => (P w).real (samplePrefix n ⁻¹' S))

variable {P : W → Measure (ℕ → E)} [∀ w, IsProbabilityMeasure (P w)]
  {q : Θ → W} {f : Θ → A} {C : Regions E A} {δ : ℝ} {w : W} {V : Set W}

omit [TopologicalSpace W] in
theorem StreamConfidence.deadline (h : StreamConfidence (P ∘ q) f C δ)
    (θ : Θ) (n : ℕ) : (P (q θ)).real ((C.excludes (f θ)).deadline n) ≤ δ :=
  (measureReal_mono ((C.excludes (f θ)).deadline_subset n)).trans (h θ)

omit [∀ w, IsProbabilityMeasure (P w)] in
theorem PrefixContinuous.neighborhood [Finite E] (hc : PrefixContinuous P)
    (hv : ∀ v ∈ V, P v = P w) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ U : Set W, IsOpen U ∧ V ⊆ U ∧ ∀ v ∈ U, ∀ D : PrefixEvent E,
      (P w).real (D.deadline n) ≤ (P v).real (D.deadline n) + ε := by
  classical
  let H (S : Set (Fin n → E)) (v : W) := (P v).real (samplePrefix n ⁻¹' S)
  let U (S : Set (Fin n → E)) := {v | H S w < H S v + ε}
  refine ⟨⋂ S, U S, isOpen_iInter_of_finite fun S =>
    isOpen_lt continuous_const ((hc n S).add continuous_const), ?_, ?_⟩
  · intro v he
    refine mem_iInter.mpr fun S => ?_
    change H S w < H S v + ε
    unfold H
    rw [hv v he]
    exact lt_add_of_pos_right _ hε
  · intro v ht D
    exact (show H _ w < H _ v + ε from mem_iInter.mp ht {a | D.byTime n a}).le

theorem StreamConfidence.menu [Finite E] (h : StreamConfidence (P ∘ q) f C δ)
    (hc : PrefixContinuous P) (hv : ∀ v ∈ V, P v = P w)
    (hr : ((m : ℝ) + 1) * δ < (P w).real (C.narrows m).ever) :
    MenuAround q f V m := by
  obtain ⟨n,hn⟩ := (((C.narrows m).deadline_limit (P w)).eventually (lt_mem_nhds hr)).exists
  let p := (P w).real ((C.narrows m).deadline n)
  let k := (m : ℝ) + 1
  have hk : 0 < k := by unfold k; positivity
  have he : 0 < p / k - δ := sub_pos.mpr ((lt_div_iff₀' hk).mpr hn)
  obtain ⟨U,ho,hu,ht⟩ := hc.neighborhood hv n (half_pos he)
  let ε := (p / k - δ) / 2
  let S := {a | (P w).real ((C.excludes a).deadline n) ≤ δ + ε}
  have hs : ∃ s : Finset A, s.card ≤ m ∧ S ⊆ ↑s := by
    refine finite_menu fun s hsub hcard => ?_
    have hl : p ≤ k * (δ + ε) := by
      refine (measureReal_mono (μ := P w) (C.deadline_excluded s (by omega : m < s.card)
        n) (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le s _).trans ?_)
      refine (Finset.sum_le_sum (g := fun _ => δ + ε) (fun a ha => hsub ha)).trans_eq ?_
      rw [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    have hlt : δ + ε < p / k := by unfold ε; linarith only [he]
    exact hl.not_gt ((lt_div_iff₀' hk).mp hlt)
  obtain ⟨s,hs,hsub⟩ := hs
  refine ⟨U,ho,hu,s,hs,fun θ hθ => hsub ?_⟩
  exact (ht (q θ) hθ (C.excludes (f θ))).trans (add_le_add_left (h.deadline θ n) ε)

end Rati.Learning.Classification

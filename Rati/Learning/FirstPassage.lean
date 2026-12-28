/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.LastError

/-!
# Stopping times for prefix decisions

Time zero contains no observations. At time `n` exactly the first
`n` letters are visible. An event that never happens has first time
`⊤`.
-/

noncomputable section
namespace Rati.Learning.Classification
open Function Set Filter Topology MeasureTheory ProbDist

variable {E : Type*}

/-- The information available after seeing `n` observations. -/
def sampleFiltration (E : Type*) [MeasurableSpace E] :
    Filtration ℕ (inferInstance : MeasurableSpace (ℕ → E)) where
  seq n := MeasurableSpace.comap (samplePrefix n) inferInstance
  mono' := by
    intro m n h
    let take (w : Fin n → E) := w ∘ Fin.castLE h
    have ht : Measurable take :=
      Measurable.of_eval fun i => measurable_pi_apply (Fin.castLE h i)
    have hl := MeasurableSpace.comap_mono (g := samplePrefix n) ht.comap_le
    rw [MeasurableSpace.comap_comp] at hl
    exact hl
  le' n := (measurable_prefix n).comap_le

namespace PrefixEvent

variable (P : PrefixEvent E)

open Classical in
def first (x : ℕ → E) : WithTop ℕ :=
  if h : ∃ n, P n (samplePrefix n x) then ↑(Nat.find h) else ⊤

theorem first_le (x : ℕ → E) (n : ℕ) :
    P.first x ≤ n ↔ P.byTime n (samplePrefix n x) := by
  classical
  rw [byTime_prefix,first]
  split
  · rename_i h
    change WithTop.some (Nat.find h) ≤ WithTop.some n ↔ _
    rw [WithTop.coe_le_coe]
    exact ⟨fun hl => ⟨_,hl,Nat.find_spec h⟩,fun ⟨_,hk,h'⟩ =>
      (Nat.find_min' h h').trans hk⟩
  rename_i h
  exact ⟨fun hl => (WithTop.not_top_le_coe n hl).elim,
    fun ⟨k,_,hk⟩ => (h ⟨k,hk⟩).elim⟩

theorem first_lt_top (x : ℕ → E) : P.first x < ⊤ ↔ x ∈ P.ever := by
  classical
  unfold first ever
  split <;> simp_all

theorem first_spec {x : ℕ → E} {n : ℕ} (h : P.first x = n) :
    P n (samplePrefix n x) := by
  classical
  unfold first at h
  split at h
  · rename_i he
    have hn : Nat.find he = n := WithTop.coe_injective h
    rw [← hn]
    exact Nat.find_spec he
  simp at h

theorem stopping [MeasurableSpace E] [MeasurableSingletonClass E] [Countable E] :
    IsStoppingTime (sampleFiltration E) P.first := by
  intro n
  refine MeasurableSpace.measurableSet_comap.mpr
    ⟨{w | P.byTime n w},MeasurableSet.of_discrete,?_⟩
  ext x
  exact (P.first_le x n).symm

variable [Fintype E] [MeasurableSpace E] [MeasurableSingletonClass E] {p : ProbDist E ℝ}

theorem first_ae_iff (p : ProbDist E ℝ) :
    (∀ᵐ x ∂p.stream, P.first x < ⊤) ↔ p.stream.real P.ever = 1 := by
  simp only [first_lt_top]
  rw [ae_iff,show {x | x ∉ P.ever} = P.everᶜ by rfl,
    prob_compl_eq_zero_iff P.measurable_ever,measureReal_def]
  exact ⟨fun h => by rw [h,ENNReal.toReal_one],fun h => by
    rw [← ENNReal.ofReal_toReal (measure_ne_top p.stream _), h, ENNReal.ofReal_one]⟩

variable {P}

theorem Exponential.first_tail (h : P.Exponential p) :
    ∃ b ∈ Ioo (0 : ℝ) 1, ∀ᶠ n : ℕ in atTop,
      p.stream.real {x | (n : WithTop ℕ) < P.first x} ≤ b^n := by
  obtain ⟨b,hb,ht⟩ := h
  refine ⟨b,hb,?_⟩
  filter_upwards [ht] with n hn
  rw [← prefix_chance_real] at hn
  refine le_trans (measureReal_mono ?_) hn
  exact fun x hx hp => not_le.mpr hx ((P.first_le x n).mpr
    ((P.byTime_prefix n x).mpr ⟨n,le_rfl,hp⟩))

end PrefixEvent

end Rati.Learning.Classification

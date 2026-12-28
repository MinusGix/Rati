/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.ConfidenceSequence

/-!
# The smallest zero-error confidence sequence

At each history every label that can generate the history with
positive probability must be retained. This is also sufficient,
simultaneously over all histories on a stream.
-/

noncomputable section
namespace Rati.Learning.Classification
open Function Set Filter Topology MeasureTheory ProbDist

variable {Θ E A : Type*} [Fintype E] {K : Channel Θ E ℝ} {f : Θ → A}
  {C : Regions E A} {P : PrefixEvent E}

/-- An event has probability zero exactly when it misses the support. -/
theorem chance_zero_iff (p : ProbDist E ℝ) (Q : E → Prop) :
    p.chance Q = 0 ↔ ∀ e, p e ≠ 0 → ¬ Q e := by
  classical
  rw [chance, expect, Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => mul_nonneg (p.nonneg i) (by split <;> norm_num))]
  simp only [Finset.mem_univ, forall_const]
  constructor
  · intro h i hi hq
    exact hi (by simpa [hq] using h i)
  intro h i
  by_cases hi : p i = 0
  · simp [hi]
  simp [h i hi]

theorem chance_mono_support (p : ProbDist E ℝ) {Q R : E → Prop}
    (h : ∀ e, p e ≠ 0 → Q e → R e) : p.chance Q ≤ p.chance R := by
  classical
  unfold chance expect
  apply Finset.sum_le_sum
  intro e _
  by_cases he : p e = 0
  · simp [he]
  apply mul_le_mul_of_nonneg_left _ (p.nonneg _)
  by_cases hq : Q e
  · simp [hq,h e he hq]
  simp only [ite_eq_right hq]
  split <;> norm_num

/-- All labels compatible with the observed word, including the empty word. -/
def possible (K : Channel Θ E ℝ) (f : Θ → A) : Regions E A :=
  fun n w => {a | ∃ θ, f θ = a ∧ ((K θ).iid n) w ≠ 0}

variable [MeasurableSpace E] [MeasurableSingletonClass E]

theorem PrefixEvent.ever_zero_iff (P : PrefixEvent E) (p : ProbDist E ℝ) :
    p.stream.real P.ever ≤ 0 ↔ ∀ n w, (p.iid n) w ≠ 0 → ¬ P n w := by
  constructor
  · intro h n
    rw [← chance_zero_iff]
    apply le_antisymm _ (chance_nonneg _ _)
    rw [← prefix_chance_real]
    exact le_trans (measureReal_mono (s₂ := P.ever) fun x hx => ⟨n,hx⟩) h
  intro h
  have he (n : ℕ) : (p.iid n).chance (P n) ≤ (fun _ : ℕ => (0 : ℝ)) n :=
    ((chance_zero_iff _ _).mpr (h n)).le
  simpa only [tsum_zero,PrefixEvent.ever,id_eq] using
    p.checks_le (sizes := id) (Q := P) summable_zero he

theorem confidence_zero_iff (K : Channel Θ E ℝ) (f : Θ → A) (C : Regions E A) :
    Confidence K f C 0 ↔ ∀ n w, possible K f n w ⊆ C n w := by
  constructor
  · intro h n w a ha
    obtain ⟨θ,rfl,hθ⟩ := ha
    exact not_not.mp (((C.excludes (f θ)).ever_zero_iff _).mp (h θ) n w hθ)
  intro h θ
  rw [PrefixEvent.ever_zero_iff]
  exact fun n w hw hn => hn (h n w ⟨θ,rfl,hw⟩)

theorem confidence_possible (K : Channel Θ E ℝ) (f : Θ → A) :
    Confidence K f (possible K f) 0 :=
  (confidence_zero_iff _ _ _).mpr fun _ _ => Subset.rfl

end Rati.Learning.Classification

/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.LabelOverlap

/-!
# Pointwise classification and closed sets of laws

The threshold may be crossed by a vanishing margin. At each
law at least the correct answer eventually beats the threshold
strictly. This bounds the number of answers that can *weakly*
meet it there. The corresponding closed sets need only obey
the overlap constraint on laws in the model.
-/

noncomputable section
namespace Rati.Learning.Classification
open Function Set Filter Topology

variable {Θ E A : Type*} [Fintype E]

/-- A separate rule at each sample size, including zero. -/
abbrev Procedure (E A : Type*) := ∀ N : ℕ, Rule (Fin N → E) A

variable (K : Channel Θ E ℝ) (f : Θ → A) (m : ℕ)

/-- Pointwise strict success above the next reciprocal.
No common margin or common starting time is assumed. -/
def Beats : Prop :=
  ∃ C : Procedure E A, ∀ θ, ∀ᶠ N in atTop,
    1 / ((m : ℝ) + 1) < (C N).response (K θ).prob (f θ)

/-- Assign each label a countable union of closed sets containing
its laws. At most `m` such unions may cover any observed law. -/
def ClosedLists : Prop :=
  (range f).Countable ∧
    ∃ F : A → ℕ → Set (E → ℝ), (∀ a n, IsClosed (F a n)) ∧
      (∀ θ, ∃ n, (K θ).prob ∈ F (f θ) n) ∧
      ∀ θ (s : Finset A), (∀ a ∈ s, ∃ n, (K θ).prob ∈ F a n) → s.card ≤ m

variable {K f m}

theorem Beats.closedLists (h : Beats K f m) : ClosedLists K f m := by
  classical
  obtain ⟨C,hC⟩ := h
  let b := 1 / ((m : ℝ) + 1)
  have hb : 0 < b := by unfold b; positivity
  let F (a : A) (j : ℕ) :=
    ⋂ N ≥ j, {p : E → ℝ | b ≤ (C N).response p a}
  have ht (a : A) (θ : Θ) :
      (∃ j, (K θ).prob ∈ F a j) ↔
        ∀ᶠ N in atTop, b ≤ (C N).response (K θ).prob a := by
    simp only [F,mem_iInter,mem_ofPred_eq,eventually_atTop]
  refine ⟨?_,F,fun a _ => isClosed_iInter fun N => isClosed_iInter fun _ =>
    isClosed_le continuous_const ((C N).response_continuous a),
    fun θ => (ht _ _).mpr ((hC θ).mono fun _ hN => hN.le),?_⟩
  · refine Set.Countable.mono ?_ (countable_iUnion fun N => ((C N).finite_responses hb).countable)
    rintro _ ⟨θ,rfl⟩
    obtain ⟨N,hN⟩ := (hC θ).exists
    exact mem_iUnion.mpr ⟨N,K θ,hN.le⟩
  intro θ s hs
  let t := insert (f θ) s
  have hex : ∀ᶠ N in atTop, ∀ a ∈ s, b ≤ (C N).response (K θ).prob a :=
    (eventually_all_finset s).mpr fun a ha => (ht _ _).mp (hs a ha)
  obtain ⟨N,hN,hlt⟩ := (hex.and (hC θ)).exists
  have lower (a : A) (ha : a ∈ t) : b ≤ (C N).response (K θ).prob a := by
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact hlt.le
    exact hN _ ha
  have l := (Finset.sum_lt_sum lower
    ⟨f θ,Finset.mem_insert_self _ _,hlt⟩).trans_le ((C N).response_total _ _)
  rw [Finset.sum_const,nsmul_eq_mul,← div_eq_mul_one_div] at l
  have u : t.card < m + 1 := by
    exact_mod_cast (div_lt_one (by positivity : 0 < (m : ℝ) + 1)).mp l
  exact (Finset.card_le_card (Finset.subset_insert _ _)).trans (Nat.le_of_lt_succ u)

end Rati.Learning.Classification

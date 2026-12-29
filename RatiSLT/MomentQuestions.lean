/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.BatchQuestions
import Rati.Learning.DecisionChain

/-!
# One real answer requiring exactly k questions

The sum of the squares of the first k moments detects every
change in those moments after substitution into backgrounds.
Moment matching witnesses the k successive distinctions.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence LawFamily
open Experiments Real
open scoped ENNReal Topology

open BinaryLink

variable {S : Schedule} {Y : ℕ → Type*} [∀ i, Fintype (Y i)]
    {L : Links S Y}
    {k m : ℕ} {μ ν : Population}

def momentSquares (k : ℕ) (μ : Population) := ∑ i : Fin k, moment (i.val+1) μ ^ 2

theorem continuous_momentSquares (k : ℕ) : Continuous (momentSquares k) :=
  continuous_finsetSum _ fun _ _ => (continuous_moment _).pow 2

def momentTests (k : ℕ) (i : Fin k) : (mixtures Signal).Test :=
  ⟨_, affine_moment (i.val+1)⟩

theorem same_momentSquares :
    (mixtures Signal).Same (momentSquares k) μ ν ↔
      ∀ i : Fin k, moment (i.val+1) μ = moment (i.val+1) ν :=
  Mixtures.same_squares (momentTests k)

theorem first_k_distinctions (i : Fin k) : ∃ μ ν,
    (∀ j < i, (momentTests k j).val μ = (momentTests k j).val ν) ∧
      (momentTests k i).val μ ≠ (momentTests k i).val ν := by
  obtain ⟨μ, ν, h, hn⟩ := moment_pair (Nat.succ_pos i.val)
  exact ⟨μ, ν, fun j hj => h _ (Nat.succ_lt_succ hj), hn⟩

theorem momentSquares_dimension (h : FromMeans m (momentSquares k)) : k ≤ m := by
  have : Nonempty Population := ⟨neutral⟩
  obtain ⟨_, hd, _, _, hv⟩ := h.frame (continuous_momentSquares _) neutral
  exact (hv.chain_bound (momentTests k) (fun _ _ e => same_momentSquares.mp e)
    first_k_distinctions).trans hd

theorem momentSquares_available (hk : 0 < k)
    (h : FromMoments (LinkAvailable S L) (momentSquares k)) : LinkAvailable S L k := by
  by_contra hn
  obtain ⟨μ, ν, e, he⟩ := moment_pair hk
  have hm : (mixtures Signal).Same (momentSquares k) μ ν := by
    intro ρ t ht
    apply h
    intro i _ hi
    have hl : i < k := lt_of_not_ge fun le => hn (hi.lower le)
    rw [affine_moment i _ _ _ ht, affine_moment i _ _ _ ht, e i hl]
  have := same_momentSquares.mp hm ⟨k-1, by omega⟩
  exact he (by simpa only [Nat.sub_add_cancel hk] using this)

/-- There is no need for coins in this example. Assign each question
to one moment, duplicating the last if more slots are offered. -/
theorem momentSquares_menu (hs : Vanishing S) (hk : 0 < k)
    (h : LinkAvailable S L k) (hm : k ≤ m) : Menu L S.individual (Fin m) (momentSquares k) := by
  have : Nonempty Population := ⟨neutral⟩
  have : NeZero m := ⟨(hk.trans_le hm).ne'⟩
  let r (i : Fin m) := min (i.val+1) k
  have hr (i) : Readable L S.individual (moment (r i)) :=
    (h.lower (min_le_right _ _)).readable hs (lt_min (Nat.succ_pos _) hk)
  refine (Readable.menu hr).transfer (g := fun i => moment (r i))
    (fun _ => continuous_moment _) (continuous_momentSquares _) fun μ ν e =>
      (same_momentSquares.mpr fun i => ?_).eq
  simpa only [r, Fin.val_castLE, min_eq_left (show i.val + 1 ≤ k from i.isLt)] using
    e (Fin.castLE hm i)

theorem momentSquares_questions_iff (hs : Vanishing S) (hk : 0 < k) :
    Questions L S.individual (Fin m) (momentSquares k) ↔ LinkAvailable S L k ∧ k ≤ m :=
  ⟨fun h => ⟨momentSquares_available hk
    ((adaptive_iff hs (continuous_momentSquares _)).mp h.adaptive),
      momentSquares_dimension (means_of_questions (continuous_momentSquares _) h)⟩,
    fun h => (momentSquares_menu hs hk h.1 h.2).questions.pointwise⟩

theorem momentSquares_menu_iff (hs : Vanishing S) (hk : 0 < k) :
    Menu L S.individual (Fin m) (momentSquares k) ↔ LinkAvailable S L k ∧ k ≤ m :=
  ⟨fun h => (momentSquares_questions_iff hs hk).mp h.questions.pointwise,
    fun h => momentSquares_menu hs hk h.1 h.2⟩

end Rati.SLT.DiscountProbe.FreshPanel

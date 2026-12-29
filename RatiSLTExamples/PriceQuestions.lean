/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ChoiceMoments
import RatiSLT.MomentQuestions
import RatiSLTExamples.PredictionFloor
import RatiSLTExamples.TwoActionGate

/-!
# Choosing a survey before learning the cost of the prediction

A fixed positive multiplier requires one tailored question. Any
two distinct positive multipliers require two questions, even with
feedback. These two also suffice for every positive multiplier.
The cost determines the decoder after data collection.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence LawFamily
open Experiments Real
open scoped ENNReal Topology

namespace SignPrediction
open BinaryLink

variable {S : Schedule} {Y : ℕ → Type*} [∀ i, Fintype (Y i)] {L : Links S Y}
    {I : Type*} {p : I → ℝ} {c d : ℝ} {μ ν : Population} {k : ℕ}

abbrev prices (p : I → ℝ) (i : I) := utility (p i)

theorem price_gaps (hp : ∀ i, 0 < p i) :
    gapProfile (prices p) μ = gapProfile (prices p) ν ↔ ∀ i, gap (p i) μ = gap (p i) ν := by
  rw [gapProfile_eq]
  refine ⟨fun h i => h i true (essential (hp i) _) false (essential (hp i) _), ?_⟩
  intro h i a _ b _
  have he := h i
  unfold gap at he
  unfold prices
  cases a <;> cases b <;> linarith only [he]

theorem two_prices (hn : c ≠ d) (hc : gap c μ = gap c ν) (hd : gap d μ = gap d ν) :
    moment 1 μ = moment 1 ν ∧ moment 2 μ = moment 2 ν := by
  rw [gap_eq, gap_eq] at hc hd
  have h₁ : (d - c) * (moment 1 μ - moment 1 ν) = 0 := by
    linear_combination ((d-1)/4) * hc - ((c-1)/4) * hd
  have h₂ : (d - c) * (moment 2 μ - moment 2 ν) = 0 := by
    linear_combination ((1+d)/2) * hc - ((1+c)/2) * hd
  have h := sub_ne_zero.mpr (Ne.symm hn)
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp h₁).resolve_left h),
    sub_eq_zero.mp ((mul_eq_zero.mp h₂).resolve_left h)⟩

theorem price_profile (hp : ∀ i, 0 < p i) {i j : I} (hn : p i ≠ p j) :
    gapProfile (prices p) μ = gapProfile (prices p) ν ↔
      moment 1 μ = moment 1 ν ∧ moment 2 μ = moment 2 ν := by
  rw [price_gaps hp]
  refine ⟨fun h => two_prices hn (h i) (h j), fun h _ => ?_⟩
  rw [gap_eq, gap_eq, h.1, h.2]

theorem price_dimension [Nonempty I] [NeZero k] (hp : ∀ i, 0 < p i) :
    FromMeans k (gapProfile (prices p)) ↔ (∀ i j, p i = p j) ∨ 2 ≤ k := by
  classical
  constructor
  · rintro ⟨g, hg, he⟩
    apply or_iff_not_imp_left.mpr
    intro hn
    push Not at hn
    obtain ⟨i, j, hij⟩ := hn
    apply momentSquares_dimension (k := 2)
    refine ⟨g, hg, fun μ ν h => ?_⟩
    have ht := (price_profile hp hij).mp (he μ ν h)
    simp only [momentSquares, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, zero_add,
      one_add_one_eq_two, ht.1, ht.2]
  rintro (he | hk)
  · let i₀ := Classical.arbitrary I
    let Q := reward (p i₀) true - reward (p i₀) false
    refine ⟨fun _ x => Q.eval x.val, fun _ => Q.continuous.comp continuous_subtype_val, ?_⟩
    intro μ ν h
    apply (price_gaps hp).mpr
    intro i
    rw [he i i₀]
    have hq : polynomialAverage Q μ = polynomialAverage Q ν := h 0
    unfold Q at hq
    rw [polynomialAverage_sub] at hq
    exact hq
  refine ⟨fun i => power (i.val+1), fun _ => continuous_power _, ?_⟩
  intro μ ν h
  have h₁ : moment 1 μ = moment 1 ν := h ⟨0, by omega⟩
  have h₂ : moment 2 μ = moment 2 ν := h ⟨1, by omega⟩
  apply (price_gaps hp).mpr
  intro i
  rw [gap_eq, gap_eq, h₁, h₂]

theorem question_budget [Nonempty I] [NeZero k] (hs : Vanishing S) (hp : ∀ i, 0 < p i) :
    PreparedActions L S.individual (fun _ => Fin k) (prices p) ↔
      (∀ i, LinkAvailable S L 1 ∧ (p i = 1 ∨ LinkAvailable S L 2)) ∧
        ((∀ i j, p i = p j) ∨ 2 ≤ k) := by
  refine (prepared_polynomial_iff hs (fun i => reward (p i))).trans ?_
  refine and_congr (forall_congr' fun i => ?_) (price_dimension hp)
  simp_rw [relevant (hp i)]
  constructor
  · intro h
    exact ⟨h _ (Or.inl rfl), or_iff_not_imp_left.mpr fun hn => h _ (Or.inr ⟨rfl, hn⟩)⟩
  rintro ⟨h₁, h₂⟩ j (rfl | ⟨rfl, hn⟩)
  · exact h₁
  exact h₂.resolve_left hn

theorem known_price (hs : Vanishing S) (hc : 0 < c) :
    AssignedActions L S.individual (fun _ => Fin 1) (fun _ : Unit => utility c) ↔
      LinkAvailable S L 1 ∧ (c = 1 ∨ LinkAvailable S L 2) := by
  rw [← prepared_actions_assigned (u := prices (fun _ : Unit => c)) hs
    (fun _ _ => polynomialAverage_continuous _) (fun _ _ => polynomialAverage_affine _)]
  simpa using (question_budget (k := 1) (L := L) hs (p := fun _ : Unit => c) (fun _ => hc))

theorem several_prices [NeZero k] (hs : Vanishing S) (hp : ∀ i, 0 < p i)
    {i j : I} (hn : p i ≠ p j) :
    PreparedActions L S.individual (fun _ => Fin k) (prices p) ↔
      LinkAvailable S L 2 ∧ 2 ≤ k := by
  have : Nonempty I := ⟨i⟩
  rw [question_budget hs hp]
  refine and_congr ⟨fun h => ?_, fun h _ => ⟨h.lower (by decide), .inr h⟩⟩
    (or_iff_right fun e => hn (e i j))
  rcases (h i).2 with he | he
  · exact (h j).2.resolve_left (fun e => hn (he.trans e.symm))
  exact he

theorem all_prices [NeZero k] (hs : Vanishing S) :
    AssignedActions L S.individual (fun _ => Fin k) (prices (fun c : Ioi (0 : ℝ) => c.val)) ↔
      LinkAvailable S L 2 ∧ 2 ≤ k := by
  rw [← prepared_actions_assigned (u := prices (fun c : Ioi (0 : ℝ) => c.val)) hs
    (fun _ _ => polynomialAverage_continuous _) (fun _ _ => polynomialAverage_affine _)]
  exact several_prices hs (fun c => c.property)
    (i := ⟨1, by norm_num⟩) (j := ⟨2, by norm_num⟩) (by norm_num)

open TwoReports

theorem fresh_prices :
    (∀ c > 0, AssignedActions direct twoActions.individual (fun _ => Fin 1)
      (fun _ : Unit => utility c)) ∧
    (∀ c d : ℝ, 0 < c → 0 < d → c ≠ d →
      ¬ PreparedActions direct twoActions.individual (fun _ => Fin 1)
        (prices fun i : Bool => if i then c else d)) ∧
    AssignedActions direct twoActions.individual (fun _ => Fin 2)
      (prices (fun c : Ioi (0 : ℝ) => c.val)) := by
  have h : LinkAvailable twoActions direct 2 := ⟨twoActions_length, direct_enough _⟩
  refine ⟨fun _ hc => (known_price twoActions_vanish hc).mpr
    ⟨h.lower (by decide), .inr h⟩, fun c d hc hd hn => ?_,
    (all_prices twoActions_vanish).mpr ⟨h, le_rfl⟩⟩
  rw [several_prices (p := fun i : Bool => if i then c else d)
    twoActions_vanish (fun i => by cases i <;> simp [hc, hd]) (i := true) (j := false) hn]
  simp

end SignPrediction

end Rati.SLT.DiscountProbe.FreshPanel

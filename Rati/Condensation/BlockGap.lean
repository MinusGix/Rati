/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.StrictBlock

/-!
# A uniform positive gap at fixed block length

A near-minimizer must be close to the two private constraints. Even
unbounded private alphabets cannot remove the full finite-length gap.
-/

noncomputable section
namespace Rati.Condensation.TwoReader
open Real Set Rati.Learning Law

variable {E F X Y B : Type} [Fintype E] [Fintype F]
    (μ : Law E) (x : Bool → E → X) (s : E → B)

/-- Quantitative pinning. If the tension is bounded by v, the slack
of either private coordinate is controlled by v minus the minimum.
There is no division by the minimum, so this also holds at zero. -/
theorem help_slack (i : Bool) {v : ℝ} (h : tension μ x s ≤ v) :
    singleRate μ x * (v - help μ x s i) ≤
      (v - singleRate μ x) * μ.given (x (!i)) (x i) :=
  (tension_slack x μ.push_id (q := s) h).1 i

/-- Symmetric price of the two private-rate constraints. -/
def privateSum := μ.given (x true) (x false) + μ.given (x false) (x true)

theorem privateSum_nonneg : 0 ≤ privateSum μ x :=
  add_nonneg (μ.given_nonneg _ _) (μ.given_nonneg _ _)

theorem slack_sum {v : ℝ} (h : tension μ x s ≤ v) :
    singleRate μ x * (2*v - help μ x s false - help μ x s true) ≤
      (v - singleRate μ x) * privateSum μ x := by
  have a := help_slack μ x s false h
  have b := help_slack μ x s true h
  simp only [Bool.not_true,Bool.not_false] at a b
  unfold privateSum
  linarith only [a,b]

/-- The private gains from a refinement cannot use the same unit of
hidden entropy twice. The refinement need only preserve information. -/
theorem hidden_budget {y : Bool → E → Y}
    (refines : ∀ i, Function.FactorsThrough (x i) (y i))
    (same : info μ y ≤ info μ x) :
    hiddenEntropy μ x s ≤ 2*objective μ y s - help μ x s false - help μ x s true := by
  have a : μ.given s (y false) ≤ objective μ y s := (le_max_left _ _).trans (le_max_left _ _)
  have b : μ.given s (y true) ≤ objective μ y s := (le_max_right _ _).trans (le_max_left _ _)
  unfold help
  linarith only [a,b,same,residual_mono μ s refines,joint_gap μ x s,joint_gap μ y s,
    hiddenEntropy_nonneg μ y s]

/-- Refining the reports retains a fixed fraction of the original
excess over the limiting price for the same public message. -/
theorem message_gap {y : Bool → E → Y}
    (refines : ∀ i, Function.FactorsThrough (x i) (y i))
    (same : info μ y ≤ info μ x) :
    singleRate μ x * (objective μ x s - singleRate μ x) ≤
      (objective μ y s - singleRate μ x) * (singleRate μ x + privateSum μ x) := by
  have h := (tension_refinement μ s refines same).trans (tension_le _ _ _)
  have a := hidden_budget μ x s refines same
  rw [objective_eq_tension μ x s]
  linarith only [slack_sum μ x s h,mul_le_mul_of_nonneg_left
    (add_le_add h a) (singleRate_nonneg μ x)]

/-- Under any refinement preserving mutual information, the new
minimum must retain a fixed proportion of the old excess above the
limiting rate. All quantities on the left use the original source. -/
theorem refinement_gap {ν : Law F} {p : F → E} {y : Bool → F → Y}
    (push : ν.Push μ p) (refines : ∀ i, Function.FactorsThrough (x i ∘ p) (y i))
    (same : info ν y ≤ info μ x) :
    singleRate μ x * (μ.bestExcess x - singleRate μ x) ≤
      (ν.bestExcess y - singleRate μ x) * (singleRate μ x + privateSum μ x) := by
  obtain ⟨G,_,ρ,q,B,t,_,k,_,opt⟩ := minimum ν y
  let u := fun i => x i ∘ (p ∘ q)
  let v := fun i => y i ∘ q
  have r : ρ.Push μ (p ∘ q) := k.comp push
  have eq : info ρ u = info μ x := info_pull r x
  have same' : info ρ v ≤ info ρ u := (info_pull k y).trans_le (same.trans_eq eq.symm)
  have k' : ρ.bestExcess u ≤ objective ρ u t :=
    (best_le (x := u) ρ.push_id (raw_decodes u t)).trans_eq (raw_worst ρ u t)
  have c := (mul_le_mul_of_nonneg_left (sub_le_sub k' le_rfl)
    (singleRate_nonneg ρ u)).trans
      (message_gap ρ u t (y := v) (fun i _ _ e => refines i e) same')
  have b : ρ.bestExcess u = μ.bestExcess x := r.bestExcess x
  have a : singleRate ρ u = singleRate μ x :=
    singleRate_refinement μ x r (fun _ _ _ e => e) eq.le
  have d : privateSum ρ u = privateSum μ x :=
    congrArg₂ (· + ·) (r.given (x true) (x false)) (r.given (x false) (x true))
  rw [raw_worst] at opt
  rw [a,b,d,show objective ρ v t = ν.bestExcess y from opt] at c
  exact c

/-- Fraction of the finite-length gap that private masks cannot remove. -/
def retained := singleRate μ x / (singleRate μ x + privateSum μ x)

theorem retained_pos (no : ¬ HasPerfect x μ) : 0 < retained μ x :=
  div_pos (singleRate_pos μ x no) (add_pos_of_pos_of_nonneg
    (singleRate_pos μ x no) (privateSum_nonneg μ x))

theorem privateSum_words (n : ℕ) :
    privateSum (μ.iid n) (words n x) = n * privateSum μ x := by
  simp only [privateSum,words,iid_given,mul_add]

/-- Any refinement of both words preserving their mutual information
retains a uniform fraction of the unrefined gap. -/
theorem word_refinement_gap {n : ℕ} {ν : Law F} {p : F → Fin n → E} {y : Bool → F → Y}
    (no : ¬ HasPerfect x μ) (hn : 0 < n) (h : ν.Push (μ.iid n) p)
    (f : ∀ i, Function.FactorsThrough (words n x i ∘ p) (y i))
    (g : info ν y ≤ info (μ.iid n) (words n x)) :
    n * singleRate μ x + retained μ x * (blockValue μ x n - n * singleRate μ x) ≤
      ν.bestExcess y := by
  have g := refinement_gap (μ.iid n) (words n x) h f g
  rw [singleRate_words,privateSum_words,← mul_add,mul_assoc,mul_left_comm _ (n : ℝ)] at g
  have pos := add_pos_of_pos_of_nonneg (singleRate_pos μ x no) (privateSum_nonneg μ x)
  rw [retained,← le_sub_iff_add_le',div_mul_eq_mul_div,div_le_iff₀ pos]
  exact le_of_mul_le_mul_left g (Nat.cast_pos.mpr hn)

/-- The bound is uniform in both mask laws and both mask sizes,
with a fraction independent of block length as well. -/
theorem masked_gap {U V : Type} [Fintype U] [Fintype V] (α : Law U) (β : Law V)
    (no : ¬ HasPerfect x μ) {n : ℕ} (hn : 0 < n) :
    n * singleRate μ x + retained μ x * (blockValue μ x n - n * singleRate μ x) ≤
      ((μ.iid n).prod (α.prod β)).bestExcess (masked (words n x)) :=
  word_refinement_gap μ x no hn ((μ.iid n).prod_fst (α.prod β))
    (fun _ _ _ h => congrArg Prod.fst h) (info_masked _ _ _ _).le

open Filter Topology in
/-- A long enough unmasked block beats *every* independently masked
scheme at a fixed smaller length. The cutoff precedes the mask choices. -/
theorem eventually_beats_all_masks (no : ¬ HasPerfect x μ) {n : ℕ} (hn : 0 < n) :
    ∀ᶠ k : ℕ in atTop, ∀ {U V : Type} [Fintype U] [Fintype V] (α : Law U) (β : Law V),
      blockValue μ x k / k <
        ((μ.iid n).prod (α.prod β)).bestExcess (masked (words n x)) / n := by
  have den : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have pos := mul_pos (retained_pos μ x no) (sub_pos.mpr (block_strict μ x no hn))
  have lt := (lt_div_iff₀ den).mpr ((mul_comm (singleRate μ x) (n : ℝ)).trans_lt
    (lt_add_of_pos_right _ pos))
  filter_upwards [(block_limit μ x).eventually (gt_mem_nhds lt)] with k h
  intro U V _ _ α β
  exact h.trans_le (div_le_div_of_nonneg_right (masked_gap μ x α β no hn) den.le)

end Rati.Condensation.TwoReader

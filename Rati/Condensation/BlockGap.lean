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

variable {E F X Y B C : Type} [Fintype E] [Fintype F]
    (μ : Law E) (x : Bool → E → X) (s : E → B)

private theorem forced {ν : Law F} {p : F → E} (push : ν.Push μ p)
    (q : F → C) (i : Bool)
    (side : help ν (fun i => x i ∘ p) q (!i) ≤ singleRate μ x)
    (joint : residualInfo ν (fun i => x i ∘ p) q ≤ singleRate μ x) :
    singleRate μ x ≤ help ν (fun i => x i ∘ p) q i := by
  by_contra! lt
  have h : tension ν (fun i => x i ∘ p) q ≤ singleRate μ x := by
    apply max_le _ joint
    cases i
    · exact max_le lt.le side
    · exact max_le side lt.le
  exact lt.ne ((tied_minimum x push (h.antisymm (singleRate_le x push q))).1 i)

/-- Quantitative pinning. If the tension is bounded by v, the slack
of either private coordinate is controlled by v minus the minimum.
There is no division by the minimum, so this also holds at zero. -/
theorem help_slack (i : Bool) {v : ℝ} (h : tension μ x s ≤ v) :
    singleRate μ x * (v - help μ x s i) ≤
      (v - singleRate μ x) * μ.given (x (!i)) (x i) := by
  let r := singleRate μ x
  have lo : r ≤ tension μ x s := singleRate_le x μ.push_id s
  have low : 0 ≤ r := singleRate_nonneg μ x
  have eq : help μ x (x (!i)) i = μ.given (x (!i)) (x i) := by
    have f : Function.FactorsThrough (x (!i)) (reports x) := by
      cases i
      · exact fun _ _ e => congrArg Prod.snd e
      · exact fun _ _ e => congrArg Prod.fst e
    rw [help,hiddenEntropy,(μ.given_zero_iff _ _).mpr f,sub_zero]
  rcases low.eq_or_lt with zero|pos
  · rw [← show 0 = singleRate μ x from zero,zero_mul,sub_zero]
    exact mul_nonneg (low.trans (lo.trans h)) (μ.given_nonneg _ _)
  rcases (lo.trans h).eq_or_lt with e|lt
  · have opt := (tied_minimum x μ.push_id (lo.antisymm (h.trans_eq e.symm)).symm).1 i
    change help μ x s i = singleRate μ x at opt
    rw [← e,opt]
    simp [r]
  let a := 1-r/v
  have hv : 0 < v := pos.trans lt
  have ha : a ∈ Ioo (0 : ℝ) 1 :=
    ⟨sub_pos.mpr ((div_lt_one hv).mpr lt),sub_lt_self _ (div_pos pos hv)⟩
  have shrink {u : ℝ} (le : u ≤ v) : (1-a)*u ≤ r := by
    rw [show 1-a = r/v from sub_sub_cancel _ _]
    exact (mul_le_mul_of_nonneg_left le (div_pos pos hv).le).trans_eq (div_mul_cancel₀ _ hv.ne')
  obtain ⟨ν,q,p,hq,j⟩ := time_share μ x s (x (!i)) ha
  have k := forced μ x p q i (by
    rw [hq,own_help,mul_zero,add_zero]
    apply shrink
    rw [tension,max_le_iff,max_le_iff] at h
    cases i
    · exact h.1.2
    · exact h.1.1) (by
    rw [j,own_residual,mul_zero,add_zero]
    exact shrink ((le_max_right _ _).trans h))
  rw [hq,eq] at k
  change r ≤ (1-a)*_ + a*_ at k
  unfold a at k
  field_simp at k
  change r * (v - help μ x s i) ≤ (v-r) * _
  linarith only [k]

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

private theorem cost_gap {y : Bool → E → Y}
    (refines : ∀ i, Function.FactorsThrough (x i) (y i))
    (same : info μ y ≤ info μ x) :
    singleRate μ x * (μ.bestExcess x - singleRate μ x) ≤
      (objective μ y s - singleRate μ x) * (singleRate μ x + privateSum μ x) := by
  have h := (tension_refinement μ s refines same).trans (tension_le _ _ _)
  have k : μ.bestExcess x ≤ objective μ x s :=
    (best_le (x := x) μ.push_id (raw_decodes x s)).trans_eq (raw_worst μ x s)
  have a := hidden_budget μ x s refines same
  rw [objective_eq_tension] at k
  linarith only [slack_sum μ x s h,mul_le_mul_of_nonneg_left
    (k.trans (add_le_add h a)) (singleRate_nonneg μ x)]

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
  have c := cost_gap ρ u t (y := v) (fun i _ _ e => refines i e) same'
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

/-- The bound is uniform in both mask laws and both mask sizes,
with a fraction independent of block length as well. -/
theorem masked_gap {U V : Type} [Fintype U] [Fintype V] (α : Law U) (β : Law V)
    (no : ¬ HasPerfect x μ) {n : ℕ} (hn : 0 < n) :
    n * singleRate μ x + retained μ x * (blockValue μ x n - n * singleRate μ x) ≤
      ((μ.iid n).prod (α.prod β)).bestExcess (masked (words n x)) := by
  have g := refinement_gap (μ.iid n) (words n x)
    ((μ.iid n).prod_fst (α.prod β)) (y := masked (words n x))
    (fun _ _ _ h => congrArg Prod.fst h) (info_masked _ _ _ _).le
  rw [singleRate_words,privateSum_words,← mul_add,mul_assoc,mul_left_comm _ (n : ℝ)] at g
  have pos := add_pos_of_pos_of_nonneg (singleRate_pos μ x no) (privateSum_nonneg μ x)
  rw [retained,← le_sub_iff_add_le',div_mul_eq_mul_div,div_le_iff₀ pos]
  exact le_of_mul_le_mul_left g (Nat.cast_pos.mpr hn)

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

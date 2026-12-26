/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.RandomizedLabel
import Rati.Condensation.BlockZero
import Rati.Condensation.BlockMasks

/-!
# Strict separation between one-shot and limiting excess
-/

noncomputable section
namespace Rati.Condensation.TwoReader
open Real Set Rati.Learning Law

/-- A logarithmic gain in one coordinate dominates any fixed linear
cost, including the price of reducing the other two by time sharing. -/
private theorem choose_rates {m r : ℝ} (hm : 0 < m) (hr : 0 < r) (d z : ℝ) :
    ∃ t ∈ Ioo (0 : ℝ) 1, ∃ a ∈ Ioo (0 : ℝ) 1,
      (1-a) * (r + t*d - m*(-t * log t)) + a*z < r ∧
      (1-a) * (r + t*d) < r := by
  let k := (|d| + 1) / r
  have hk : 0 < k := by unfold k; positivity
  have dk : d < k*r := by
    rw [show k*r = |d| + 1 from div_mul_cancel₀ _ hr.ne']
    exact (le_abs_self _).trans_lt (by linarith)
  let c := min (-1) ((-d-k*z-1) / m)
  let t := exp c
  have ht : 0 < t := exp_pos _
  have small : t < 1 := exp_lt_one_iff.mpr ((min_le_left _ _).trans_lt (by norm_num))
  have drop : d + m * log t + k*z < 0 := by
    rw [show log t = c from log_exp c]
    have e := (le_div_iff₀ hm).mp (show c ≤ (-d-k*z-1) / m from min_le_right _ _)
    linarith only [e]
  let a := t*k / (1+t*k)
  have den : 0 < 1+t*k := by positivity
  have ha : 0 < a := div_pos (by positivity) den
  have h1 : a < 1 := (div_lt_iff₀ den).mpr (by linarith)
  refine ⟨t,⟨ht,small⟩,a,⟨ha,h1⟩,?_,?_⟩
  · unfold a
    field_simp
    linarith only [mul_neg_of_pos_of_neg ht drop,mul_pos (mul_pos ht hk) hr]
  unfold a
  field_simp
  linarith only [mul_lt_mul_of_pos_left dk ht]

variable {E F X B : Type} [Fintype E] [Fintype F] (μ : Law E)
    (x : Bool → E → X) (s : E → B)

/-- At any label the first reader cannot determine, randomizing within
one fibre and occasionally revealing the second observation lowers
the worst tension strictly below the original one-shot objective. -/
theorem improve_label (bad : ¬ Function.FactorsThrough s (x false)) :
    singleRate μ x < objective μ x s := by
  classical
  unfold Function.FactorsThrough at bad
  push Not at bad
  obtain ⟨u,v,same,ne⟩ := bad
  let g := fun w => if w = v then u else w
  have keep (a) : x false (g a) = x false a := by
    by_cases h : a = v <;> simp [g,h,same]
  have change : s (g v) ≠ s v := by simpa [g] using ne
  let r := objective μ x s
  have lr : μ.given s (x false) ≤ r := (le_max_left _ _).trans (le_max_left _ _)
  have rr : μ.given s (x true) ≤ r := (le_max_right _ _).trans (le_max_left _ _)
  have jr : info μ x + μ.given s (x false) + μ.given s (x true) - μ.H s ≤ r := le_max_right _ _
  have pos : 0 < r := lt_of_lt_of_le ((μ.given_nonneg s (x false)).lt_of_ne
    (fun e => ne ((μ.given_zero_iff s (x false)).mp e.symm same))) lr
  let L := μ.p.expect (μ.charge s (x false) ∘ g)
  let R := μ.given (s ∘ g) (x true)
  let d := max (L - μ.given s (x false)) (max (R - μ.given s (x true))
    (L - μ.given s (x false) + R - μ.given s (x true) + μ.H s))
  have dl : L - μ.given s (x false) ≤ d := le_max_left _ _
  have dr : R - μ.given s (x true) ≤ d := (le_max_left _ _).trans (le_max_right _ _)
  have dj : L - μ.given s (x false) + R - μ.given s (x true) + μ.H s ≤ d :=
    (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨t,ht,a,ha,drop,small⟩ := choose_rates (μ.pos v) pos d (μ.given (x true) (x false))
  obtain ⟨ν,q,p,l,ent,hid,k⟩ := μ.randomize s keep change ht
  let y := fun i => x i ∘ (Prod.fst : E × Bool → E)
  have h : μ.p v * (-t * log t) ≤ hiddenEntropy ν y q :=
    hid.trans (ν.given_le q fun _ _ e => congrArg (reports x) e)
  have l' : help ν y q false ≤ r + t*d - μ.p v * (-t * log t) := by
    refine sub_le_sub ?_ h
    linarith only [l,lr,mul_le_mul_of_nonneg_left dl ht.1.le]
  have right : help ν y q true ≤ (1-t) * μ.given s (x true) + t * R :=
    k _ (reports x) (fun _ _ e => congrArg Prod.snd e)
  have r' : help ν y q true ≤ r + t*d := by
    linarith only [right,rr,mul_le_mul_of_nonneg_left dr ht.1.le]
  have j' : residualInfo ν y q ≤ r + t*d := by
    have j := joint_gap ν y q
    rw [info_pull p] at j
    unfold help at right
    linarith only [l,j,right,jr,ent,mul_le_mul_of_nonneg_left dj ht.1.le]
  obtain ⟨ρ,w,f,c,j⟩ := time_share ν y q (y true) ha
  have cost : help ν y (y true) false ≤ μ.given (x true) (x false) :=
    (sub_le_self _ (hiddenEntropy_nonneg _ _ _)).trans_eq (p.given _ _)
  refine (singleRate_le x (f.comp p) w).trans_lt ?_
  change tension ρ (fun i => y i ∘ Prod.fst) w < r
  rw [tension,max_lt_iff,max_lt_iff,c,c,j,own_help,own_residual]
  simp only [mul_zero,add_zero]
  have na := sub_nonneg.mpr ha.2.le
  exact ⟨⟨(add_le_add (mul_le_mul_of_nonneg_left l' na)
    (mul_le_mul_of_nonneg_left cost ha.1.le)).trans_lt drop,
    (mul_le_mul_of_nonneg_left r' na).trans_lt small⟩,
    (mul_le_mul_of_nonneg_left j' na).trans_lt small⟩

theorem singleRate_pos (no : ¬ HasPerfect x μ) : 0 < singleRate μ x :=
  (singleRate_nonneg μ x).lt_of_ne fun e => no ((singleRate_zero_iff μ x).mp e.symm)

/-- Unless perfection is possible, no one-shot encoder attains the
limiting rate. The one-shot comparison allows arbitrary hidden seeds. -/
theorem singleRate_lt_best (no : ¬ HasPerfect x μ) : singleRate μ x < μ.bestExcess x := by
  obtain ⟨F,_,ν,p,B,q,_,push,_,opt⟩ := minimum μ x
  rw [raw_worst] at opt
  let y := fun i => x i ∘ p
  by_cases read : Function.FactorsThrough q (y false)
  · refine (singleRate_le_best μ x).lt_of_ne ?_
    intro e
    have min : tension ν y q = singleRate μ x := le_antisymm
      ((tension_le ν y q).trans_eq (opt.trans e.symm)) (singleRate_le x push q)
    have tie := (tied_minimum x push min).1 false
    have zero : ν.given q (y false) = 0 := (ν.given_zero_iff _ _).mpr read
    unfold help at tie
    linarith only [zero,tie,singleRate_pos μ x no,hiddenEntropy_nonneg ν y q]
  have eq : singleRate ν y = singleRate μ x :=
    singleRate_refinement μ x push (fun _ _ _ e => e) (info_pull push x).le
  exact eq.symm.trans_lt ((improve_label ν y q read).trans_eq opt)

/-- Exact criterion for regularization to improve the optimum. -/
theorem singleRate_eq_best_iff : singleRate μ x = μ.bestExcess x ↔ HasPerfect x μ := by
  refine ⟨fun h => Classical.byContradiction fun no =>
    (singleRate_lt_best μ x no).ne h,fun yes => ?_⟩
  exact ((singleRate_zero_iff μ x).mpr yes).trans ((μ.bestExcess_eq_zero_iff x).mpr yes).symm

theorem tension_words (n : ℕ) :
    tension (μ.iid n) (words n x) (word n s) = n * tension μ x s := by
  have c : (μ.iid n).given (reports (words n x)) (word n s) =
      n * μ.given (reports x) s := by
    rw [← μ.iid_given n (reports x) s,given,given]
    apply congrArg (· - _)
    apply (μ.iid n).H_congr
    intro a b
    simp only [Prod.mk.injEq]
    exact and_congr (word_pair_iff n (x false) (x true) a b).symm Iff.rfl
  have j := reports_words μ x n
  have nn := Nat.cast_nonneg (α := ℝ) n
  rw [tension_rates,tension_rates,commonRate,commonRate,c,j]
  simp only [words,iid_given,iid_H,mul_max_of_nonneg _ _ nn,mul_sub,mul_add]

/-- The limiting rate is exactly additive under grouping. -/
theorem singleRate_words (n : ℕ) :
    singleRate (μ.iid n) (words n x) = n * singleRate μ x := by
  apply le_antisymm
  · obtain ⟨F,_,ν,p,q,_,push,opt⟩ := singleRate_attained x μ
    refine (singleRate_le (words n x) (push.iid n) (word n q)).trans_eq ?_
    exact (tension_words ν (fun i => x i ∘ p) q n).trans (congrArg ((n : ℝ) * ·) opt)
  rcases eq_or_ne n 0 with rfl|ne
  · rw [Nat.cast_zero,zero_mul]
    exact singleRate_nonneg _ _
  have : NeZero n := ⟨ne⟩
  obtain ⟨F,_,ν,p,q,_,push,opt⟩ := singleRate_attained (words n x) (μ.iid n)
  exact (tensor_lower x push q).trans_eq opt

/-- Every finite block is strictly above the limiting cost if a single
pair has no perfect model. -/
theorem block_strict (no : ¬ HasPerfect x μ) {n : ℕ} (hn : 0 < n) :
    n * singleRate μ x < blockValue μ x n := by
  rw [← singleRate_words]
  apply singleRate_lt_best
  rw [← singleRate_zero_iff,singleRate_words]
  exact (mul_pos (Nat.cast_pos.mpr hn) (singleRate_pos μ x no)).ne'

/-- This holds for every *individual* pair of private mask laws, of
arbitrary finite size. No uniform gap in the mask alphabets is used. -/
theorem masked_strict {U V : Type} [Fintype U] [Fintype V] (α : Law U) (β : Law V)
    (no : ¬ HasPerfect x μ) {n : ℕ} (hn : 0 < n) :
    n * singleRate μ x <
      ((μ.iid n).prod (α.prod β)).bestExcess (masked (words n x)) := by
  have eq := singleRate_refinement (μ.iid n) (words n x)
    ((μ.iid n).prod_fst (α.prod β)) (y := masked (words n x))
    (fun _ _ _ h => congrArg Prod.fst h) (info_masked _ _ _ _).le
  rw [singleRate_words] at eq
  rw [← eq]
  apply singleRate_lt_best
  rw [← singleRate_zero_iff,eq]
  exact (mul_pos (Nat.cast_pos.mpr hn) (singleRate_pos μ x no)).ne'

open Filter Topology in
/-- Every fixed positive length is eventually beaten per pair. This
makes no monotonicity assertion about adjacent lengths. -/
theorem eventually_better (no : ¬ HasPerfect x μ) {n : ℕ} (hn : 0 < n) :
    ∀ᶠ k : ℕ in atTop, blockValue μ x k / k < blockValue μ x n / n := by
  have h := block_strict μ x no hn
  rw [mul_comm,← lt_div_iff₀ (Nat.cast_pos.mpr hn : (0 : ℝ) < n)] at h
  exact (block_limit μ x).eventually (gt_mem_nhds h)

end Rati.Condensation.TwoReader

/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.CoinCriterion

/-!
# When is there any finite exchange rate?

If the desired coin has uniformly positive variance, a finite
rate exists exactly when indistinguishable states agree on
its mean. This also yields a sharp rate for counts whose ratios
need not converge, including unbounded and zero rates.
-/

noncomputable section
namespace Rati.Learning.SampleConversion
open Set Real Filter Topology CountSimulation Channel.MixtureBudget ProbDist

variable {A B Θ : Type*} [Fintype A] [Fintype B] {K : Channel Θ A ℝ} {L : Channel Θ B ℝ}
    {U : Channel Θ Bool ℝ} {v : ℝ} {M N : ℕ → ℕ}

/-- Even an unlimited supply of independent observations cannot
separate two states with identical source rows. -/
theorem Vanishing.identifies (h : Vanishing K L M N) (hn : Tendsto N atTop atTop)
    {x y : Θ} (he : K x = K y) : L x = L y := by
  classical
  have hu : (L x).triangular (L y) ≤ 0 := by
    by_contra! hp
    let d := (L x).triangular (L y)
    have hd : 0 < d / (1 + d / 2) := by unfold d; positivity
    obtain ⟨i,hi,hni⟩ := ((h _ (div_pos hd (by norm_num : (0:ℝ) < 16))).and
      (hn.eventually (eventually_ge_atTop 1))).exists
    have hh := (resize hi le_rfl hni).counts x y
    have hz : (K x).triangular (K y) = 0 := by
      simp [he, triangular, Rati.Math.Triangular.term_self]
    rw [hz,Nat.cast_one,one_mul,mul_zero,zero_add] at hh
    linarith only [hd, hh]
  ext i
  have ht := (L x).triangular_bounded (L y)
    (z := fun j => if j = i then 1 else 0) (by intro j; split <;> norm_num)
  simp [expect] at ht
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((sq_nonneg _).antisymm (by linarith)).symm)

/-- On a convex family of paired rows, identifying the mean is
equivalent to the existence of a globally unbiased real table. -/
theorem identified_score [Nonempty Θ] (ha : JointlyAffine K U)
    (hid : ∀ x y, K x = K y → U x true = U y true) :
    ∃ f : A → ℝ, ∀ x, (K x).expect f = U x true := by
  let z := Classical.arbitrary Θ
  obtain ⟨g,hg⟩ := Rati.Math.QuadraticExtension.factor (convex_graph ha) ⟨_,z,rfl⟩ (by
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ h
    exact hid x y (by ext i; exact congrFun h i))
  obtain ⟨f,hf⟩ := Rati.Math.QuadraticExtension.coefficients g
  refine ⟨centerScore (K z) f (U z true),fun x => ?_⟩
  rw [centerScore_mean, ← eq_sub_iff_add_eq]
  simp only [expect, ← Finset.sum_sub_distrib, ← sub_mul]
  exact (hf ((K x).prob - (K z).prob)).symm.trans (hg _ ⟨x,rfl⟩ _ ⟨z,rfl⟩)

theorem finite_rate [Nonempty Θ] (ha : JointlyAffine K U) (hv : 0 < v)
    (hu : ∀ x, v ≤ coinVar (U x true)) (hid : ∀ x y, K x = K y → U x true = U y true) :
    ∃ c, 0 ≤ c ∧ Comparison K U c := by
  obtain ⟨f,hf⟩ := identified_score ha hid
  let b := ∑ i, f i ^ 2
  have hb : 0 ≤ b := Finset.sum_nonneg fun _ _ => sq_nonneg _
  obtain ⟨m,hm⟩ := exists_nat_gt (b / v)
  have hm' : 0 < (m : ℝ) := (div_nonneg hb hv.le).trans_lt hm
  have hs (x : Θ) : spread (K x) f ≤ m * coinVar (U x true) := by
    refine le_trans (sub_le_self _ (sq_nonneg _)) ?_
    refine le_trans ?_ (((div_lt_iff₀ hv).mp hm).le.trans
      (mul_le_mul_of_nonneg_left (hu x) hm'.le))
    exact Finset.sum_le_sum fun i _ =>
      mul_le_of_le_one_left (sq_nonneg _) ((K x).le_one i)
  have hc := coins f hm' hv hf hu hs (growing_multiples (by decide : 0 < 1))
    ((atLeast_multiples (a := m) (b := 1) (by decide)).mpr (by simp))
  refine ⟨m,hm'.le,hc.necessary ha hm'.le (growing_multiples (by decide)) ?_⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with i hi
  simp only [mul_one, Nat.cast_mul]
  field_simp

/-- The feasible comparison rates form a closed upper ray as
soon as they form a nonempty set. -/
theorem least_rate (h : ∃ c, 0 ≤ c ∧ Comparison K L c) :
    ∃ r, IsLeast {c | 0 ≤ c ∧ Comparison K L c} r := by
  let S := {c | 0 ≤ c ∧ Comparison K L c}
  have hl : BddBelow S := ⟨0, fun _ hc => hc.1⟩
  have hc : IsClosed S := by
    have he : S = Ici 0 ∩ ⋂ x : Θ, ⋂ y : Θ,
        {c : ℝ | (L x).triangular (L y) ≤ c * (K x).triangular (K y)} := by
      ext c
      simp [S, Comparison]
    rw [he]
    exact isClosed_Ici.inter (isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_le continuous_const (by fun_prop))
  exact ⟨sInf S,hc.csInf_mem h hl,fun _ he => csInf_le hl he⟩

/-- Exact criterion with no regularity conditions on input counts. -/
theorem exchange_iff [Nonempty Θ] (ha : JointlyAffine K U) (hv : 0 < v)
    (hu : ∀ x, v ≤ coinVar (U x true)) (hn : Tendsto N atTop atTop) :
    Vanishing K U M N ↔ ∃ r, 0 ≤ r ∧ Comparison K U r ∧ AtLeast M N r := by
  constructor
  · intro h
    obtain ⟨r,hr,hl⟩ := least_rate (finite_rate ha hv hu
      (fun x y he => by rw [h.identifies hn he]))
    exact ⟨r,hr.1,hr.2,h.atLeast ha hn (fun _ hc he => hl ⟨hc,he⟩)⟩
  rintro ⟨r,hr,h,hs⟩
  exact h.sufficient ha hr hv hu hn hs

end Rati.Learning.SampleConversion

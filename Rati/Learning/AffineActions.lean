/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.EssentialActions

/-! # Pair tests and payoff differences

If two truths with identical features always admit a common
maximizer, so do mixtures of these truths with any fixed background.
The difference of the optimized values varies continuously with
the background but can take only finitely many values. This forces
all essential actions to have the same payoff change.
-/

noncomputable section
namespace Rati.Learning.Experiments
open Channel Filter Set Rati.Math
open scoped Topology

variable {Θ B I : Type*} [Fintype B] [Nonempty B] {u : Θ → B → ℝ}
    {a b : B} {x y : Θ} {f : I → Θ → ℝ}

def PairwiseOptimal (f : I → Θ → ℝ) (u : Θ → B → ℝ) :=
  ∀ x y, (∀ j, f j x = f j y) → ∃ a, stateOptimal u x a ∧ stateOptimal u y a

def IdentifiesGaps (f : I → Θ → ℝ) (u : Θ → B → ℝ) :=
  ∀ a, Essential u a → ∀ b, Essential u b → ∀ x y, (∀ j, f j x = f j y) →
    u x a - u x b = u y a - u y b

theorem pairwise_of_common (h : CommonActionOn f (actionRegret u) univ) :
    PairwiseOptimal f u := by
  intro x y he
  obtain ⟨a, ha⟩ := h x (mem_univ _)
  exact ⟨a, actionRegret_zero.mp (ha x (mem_univ _) fun _ => rfl),
    actionRegret_zero.mp (ha y (mem_univ _) he)⟩

variable [TopologicalSpace Θ] {M : Mixtures Θ}

theorem IdentifiesGaps.common (h : IdentifiesGaps f u)
    (hu : ∀ a, Continuous (fun x => u x a)) (ha : ∀ a, M.Affine (fun x => u x a)) :
    CommonActionOn f (actionRegret u) univ := by
  intro x _
  obtain ⟨a, he, ho⟩ := essential_optimal hu ha x
  refine ⟨a, fun y _ hy => actionRegret_zero.mpr fun c => ?_⟩
  obtain ⟨b, hb, hb'⟩ := essential_optimal hu ha y
  exact (hb' c).trans (sub_nonneg.mp ((h a he b hb x y hy) ▸ sub_nonneg.mpr (ho b)))

/-- Mix each of two truths with the same background, in the same
proportion. For each such comparison some optimizer must work on both. -/
def CompatibleUnderMix (M : Mixtures Θ) (u : Θ → B → ℝ) (x y : Θ) :=
  ∀ z t, t ∈ Icc (0 : ℝ) 1 → ∃ a,
    stateOptimal u (M.mix z x t) a ∧ stateOptimal u (M.mix z y t) a

private def valueChange (M : Mixtures Θ) (u : Θ → B → ℝ) (x y : Θ) (t : ℝ) (z : Θ) :=
  finMax (u (M.mix z x t)) - finMax (u (M.mix z y t))

private theorem change_eq (ha : ∀ a, M.Affine (fun x => u x a)) {z : Θ}
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hx : stateOptimal u (M.mix z x t) a) (hy : stateOptimal u (M.mix z y t) a) :
    valueChange M u x y t z = t * (u x a - u y a) := by
  have eq (w) : u (M.mix z w t) a = (1 - t) * u z a + t * u w a := ha a _ _ _ ht
  rw [valueChange, sub_eq_zero.mp (actionRegret_zero.mpr hx),
    sub_eq_zero.mp (actionRegret_zero.mpr hy), eq x, eq y]
  ring

private theorem change_const (hu : ∀ a, Continuous (fun x => u x a))
    (ha : ∀ a, M.Affine (fun x => u x a))
    (h : CompatibleUnderMix M u x y) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (v w : Θ) : valueChange M u x y t v = valueChange M u x y t w := by
  let F := valueChange M u x y t
  have hc (q) : Continuous (fun z => M.mix z q t) :=
    M.continuous.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const))
  have hv := continuous_action_value hu
  have hF : Continuous F := (hv.comp (hc x)).sub (hv.comp (hc y))
  have hr : (range F).Finite := by
    apply (finite_range (fun a => t * (u x a - u y a))).subset
    rintro _ ⟨z, rfl⟩
    obtain ⟨c, cx, cy⟩ := h z t ht
    exact ⟨c, (change_eq ha ht cx cy).symm⟩
  have hi := (isPreconnected_Icc (a := (0 : ℝ)) (b := 1)).image _
    (hF.comp (M.line v w)).continuousOn
  have hs := hi.isDiscrete_iff_subsingleton.mp (hr.subset
    (show (F ∘ M.mix v w) '' Icc (0 : ℝ) 1 ⊆ range F by
      rintro _ ⟨r, _, rfl⟩
      exact ⟨_, rfl⟩)).isDiscrete
  exact hs (show F v ∈ _ from ⟨0, left_mem_Icc.mpr zero_le_one, by simp [M.left]⟩)
    (show F w ∈ _ from ⟨1, right_mem_Icc.mpr zero_le_one, by simp [M.right]⟩)

private theorem essential_change (hu : ∀ a, Continuous (fun x => u x a))
    (ha : ∀ a, M.Affine (fun x => u x a))
    (h : CompatibleUnderMix M u x y) (ha' : Essential u a) (w : Θ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), valueChange M u x y t w = t * (u x a - u y a) := by
  obtain ⟨z, _, hz⟩ := ha'
  filter_upwards [optimal_eventually hu M z x, Ioc_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)]
    with t hv ht
  have hi : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
  obtain ⟨c, cx, cy⟩ := h z t hi
  rw [change_const hu ha h hi w z, change_eq ha hi cx cy, hz c (hv c cx), hz c (hv c cx)]

omit [Fintype B] in
theorem CompatibleUnderMix.gaps [Finite B] (h : CompatibleUnderMix M u x y)
    (hu : ∀ a, Continuous (fun x => u x a))
    (ha : ∀ a, M.Affine (fun x => u x a)) (ha' : Essential u a) (hb' : Essential u b) :
    u x a - u x b = u y a - u y b := by
  let _ := Fintype.ofFinite B
  obtain ⟨t, ht, h₁, h₂⟩ := ((show ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t from
    self_mem_nhdsWithin).and ((essential_change hu ha h ha' x).and
      (essential_change hu ha h hb' x))).exists
  have hh := mul_left_cancel₀ ht.ne' (h₁.symm.trans h₂)
  linarith only [hh]

omit [Fintype B] in
theorem compatibleUnderMix_iff [Finite B] (hu : ∀ a, Continuous (fun x => u x a))
    (ha : ∀ a, M.Affine (fun x => u x a)) :
    CompatibleUnderMix M u x y ↔ ∀ a, Essential u a → ∀ b, Essential u b →
      u x a - u x b = u y a - u y b := by
  refine ⟨fun h _ h₁ _ h₂ => h.gaps hu ha h₁ h₂, fun h z t ht => ?_⟩
  obtain ⟨a, he, ho⟩ := essential_optimal hu ha (M.mix z x t)
  refine ⟨a, ho, fun c => ?_⟩
  obtain ⟨b, hb, hb'⟩ := essential_optimal hu ha (M.mix z y t)
  have hgap : u (M.mix z y t) a - u (M.mix z y t) b =
      u (M.mix z x t) a - u (M.mix z x t) b := by
    have e (a w) : u (M.mix z w t) a = (1 - t) * u z a + t * u w a := ha a _ _ _ ht
    rw [e, e, e, e]
    linear_combination -t * h a he b hb
  exact (hb' c).trans (sub_nonneg.mp (hgap.symm ▸ sub_nonneg.mpr (ho b)))

omit [Fintype B] in
theorem PairwiseOptimal.gaps [Finite B] (h : PairwiseOptimal f u)
    (hu : ∀ a, Continuous (fun x => u x a))
    (ha : ∀ a, M.Affine (fun x => u x a)) (hf : ∀ j, M.Affine (f j)) :
    IdentifiesGaps f u := by
  intro a ha' b hb' x y he
  apply CompatibleUnderMix.gaps _ hu ha ha' hb'
  intro z t ht
  exact h _ _ fun j => by rw [hf j _ _ _ ht, hf j _ _ _ ht, he]

theorem common_iff_gaps (hu : ∀ a, Continuous (fun x => u x a))
    (ha : ∀ a, M.Affine (fun x => u x a)) (hf : ∀ j, M.Affine (f j)) :
    CommonActionOn f (actionRegret u) univ ↔ IdentifiesGaps f u :=
  ⟨fun h => (pairwise_of_common h).gaps hu ha hf, fun h => h.common hu ha⟩

theorem common_iff_pairs (hu : ∀ a, Continuous (fun x => u x a))
    (ha : ∀ a, M.Affine (fun x => u x a)) (hf : ∀ j, M.Affine (f j)) :
    CommonActionOn f (actionRegret u) univ ↔ PairwiseOptimal f u :=
  ⟨pairwise_of_common, fun h => (h.gaps hu ha hf).common hu ha⟩

end Rati.Learning.Experiments

/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.AffineActions
import Rati.Math.ApproximateRange

/-! # Quantitative stability of essential payoff differences

Every essential action stays optimal in some neighborhood formed
by mixing an anchor with an arbitrary model. Along paths between
these anchors, approximate common optimality forces the difference
of optimal values to stay near a finite list.
-/

noncomputable section
namespace Rati.Learning.Experiments
open Channel Filter Set Rati.Math
open scoped Topology

variable {W B : Type*} [Fintype B] [Nonempty B] {u : W → B → ℝ}
    {a b : B} {x y : W} [TopologicalSpace W] {M : Mixtures W} {t r : ℝ}

def payoffGap (u : W → B → ℝ) (a b : B) (x : W) := u x a - u x b

omit [Fintype B] [Nonempty B] in
theorem payoffGap_continuous (hu : ∀ a, Continuous (fun x => u x a)) (a b : B) :
    Continuous (payoffGap u a b) := (hu a).sub (hu b)

omit [Fintype B] [Nonempty B] in
theorem payoffGap_affine (ha : ∀ a, M.Affine (fun x => u x a)) (a b : B) :
    M.Affine (payoffGap u a b) := by
  intro x y t ht
  have h (c) : u (M.mix x y t) c = _ := ha c x y t ht
  rw [payoffGap, h, h, payoffGap, payoffGap]
  ring

/-- A common positive fraction that preserves each essential
action at a suitable anchor, uniformly over the contaminant. -/
def StableFraction (M : Mixtures W) (u : W → B → ℝ) (t : ℝ) : Prop :=
  t ∈ Ioc (0 : ℝ) 1 ∧ ∀ a, Essential u a → ∃ z, ∀ x, stateOptimal u (M.mix z x t) a

omit [Fintype B] [Nonempty B] in
theorem stableFraction_exists [Finite B] [CompactSpace W]
    (hu : ∀ a, Continuous (fun x => u x a)) (ha : ∀ a, M.Affine (fun x => u x a)) :
    ∃ t, StableFraction M u t := by
  suffices h : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ a, Essential u a →
      ∃ z, ∀ x, stateOptimal u (M.mix z x t) a from
    ((show ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioc 0 1 from Ioc_mem_nhdsGT zero_lt_one).and h).exists
  refine eventually_all.mpr fun a => ?_
  by_cases he : Essential u a
  swap
  · exact .of_forall fun _ ha' => (he ha').elim
  obtain ⟨z, hz, hb⟩ := he
  have h (b) : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x, u (M.mix z x t) b ≤ u (M.mix z x t) a := by
    by_cases ho : stateOptimal u z b
    · exact .of_forall fun _ _ => (hb _ ho _).le
    have hl : u z b < u z a :=
      lt_of_not_ge fun h' => ho fun c => (hz c).trans h'
    let g := payoffGap u a b
    have hc : Continuous g := payoffGap_continuous hu _ _
    obtain ⟨w, _, hw⟩ := isCompact_univ.exists_isMinOn ⟨z, mem_univ _⟩ hc.continuousOn
    have hp : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < g (M.mix z w t) :=
      ((hc.comp (M.line z w)).continuousAt.eventually (lt_mem_nhds
        (show 0 < (g ∘ M.mix z w) 0 by simpa [g, payoffGap, M.left] using hl))).filter_mono
          nhdsWithin_le_nhds
    filter_upwards [hp, Ioc_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with s hs ht x
    have hj (q) : g (M.mix z q s) = (1-s)*g z + s*g q :=
      payoffGap_affine ha a b z q s ⟨ht.1.le, ht.2⟩
    apply sub_nonneg.mp
    change 0 ≤ g (M.mix z x s)
    rw [hj] at hs ⊢
    exact hs.le.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (hw (mem_univ x)) ht.1.le))
  filter_upwards [eventually_all.mpr h] with t ht _ using ⟨z, fun x b => ht b x⟩

def valueShift (M : Mixtures W) (u : W → B → ℝ) (t : ℝ) (x y z : W) :=
  finMax (u (M.mix z x t)) - finMax (u (M.mix z y t))

theorem valueShift_eq (ha : ∀ a, M.Affine (fun x => u x a)) (ht : t ∈ Icc (0 : ℝ) 1)
    (a : B) (x y z : W) :
    valueShift M u t x y z - t * (u x a - u y a) =
      actionRegret u (M.mix z x t) a - actionRegret u (M.mix z y t) a := by
  have h (w) : u (M.mix z w t) a = (1-t) * u z a + t * u w a := ha a z w t ht
  rw [valueShift, actionRegret, actionRegret, h, h]
  ring

theorem StableFraction.realizes (ht : StableFraction M u t)
    (ha : ∀ a, M.Affine (fun x => u x a)) (he : Essential u a) :
    ∃ z, ∀ x y, valueShift M u t x y z = t * (u x a - u y a) := by
  obtain ⟨z, hz⟩ := ht.2 a he
  refine ⟨z, fun x y => sub_eq_zero.mp ?_⟩
  rw [valueShift_eq ha ⟨ht.1.1.le, ht.1.2⟩, actionRegret_zero.mpr (hz x),
    actionRegret_zero.mpr (hz y), sub_self]

/-- Any common near-optimal action may be used at each background.
There need not be a continuous choice of such actions. -/
theorem StableFraction.gap (ht : StableFraction M u t)
    (hu : ∀ a, Continuous (fun x => u x a)) (ha : ∀ a, M.Affine (fun x => u x a))
    (h : ∀ z, ∃ c, actionRegret u (M.mix z x t) c + actionRegret u (M.mix z y t) c ≤ r)
    (ha' : Essential u a) (hb' : Essential u b) :
    t * |payoffGap u a b x - payoffGap u a b y| ≤ 2 * (Fintype.card B : ℝ) * r := by
  obtain ⟨v, hv⟩ := ht.realizes ha ha'
  obtain ⟨w, hw⟩ := ht.realizes ha hb'
  let G := valueShift M u t x y
  let f := G ∘ M.mix w v
  have hc (q) : Continuous (fun z => M.mix z q t) :=
    M.continuous.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const))
  have hf : Continuous f := (((continuous_action_value hu).comp (hc x)).sub
    ((continuous_action_value hu).comp (hc y))).comp (M.line w v)
  have hr : 0 ≤ r := by
    obtain ⟨c, hh⟩ := h w
    exact (add_nonneg (actionRegret_nonneg _ _ _) (actionRegret_nonneg _ _ _)).trans hh
  have he : |f 1 - f 0| ≤ 2 * (Fintype.card B : ℝ) * r := by
    apply approximate_range (v := fun c => t * (u x c - u y c)) hf.continuousOn hr
    intro s _
    obtain ⟨c, hh⟩ := h (M.mix w v s)
    refine ⟨c, ?_⟩
    change |valueShift M u t x y (M.mix w v s) - _| ≤ r
    rw [valueShift_eq ha ⟨ht.1.1.le, ht.1.2⟩]
    exact (abs_sub _ _).trans (by
      rw [abs_of_nonneg (actionRegret_nonneg _ _ _), abs_of_nonneg (actionRegret_nonneg _ _ _)]
      exact hh)
  simp only [f, Function.comp_apply, G, M.right, M.left, hv, hw] at he
  rw [← abs_of_pos ht.1.1, ← abs_mul]
  refine le_trans (le_of_eq (congrArg abs ?_)) he
  unfold payoffGap
  ring

end Rati.Learning.Experiments

/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.ScalarMixture

/-!
# Which differences of mixtures can be ignored?

If changing one component from a to b never matters, the same holds
for any two parameters whose difference is proportional to a minus b.
A finite chain of small replacements proves this cancellation without
assuming any smoothness of the decision.
-/

noncomputable section
namespace Rati.Learning.Experiments.Mixtures
open Filter Set
open scoped Topology

variable {Θ D : Type*} [TopologicalSpace Θ] [MetricSpace D]
    {M : Mixtures Θ} {F : Θ → D} {a b x y : Θ}

/-- All real affine tests, with no continuity requirement. -/
abbrev Test (M : Mixtures Θ) := {u : Θ → ℝ // M.Affine u}

def read (M : Mixtures Θ) (x : Θ) (u : M.Test) := u.val x

theorem read_mix (M : Mixtures Θ) (a b : Θ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    M.read (M.mix a b t) = (1 - t) • M.read a + t • M.read b :=
  funext fun u => u.property _ _ _ ht

/-- The entire family of affine tests determines the decision. -/
def Respects (M : Mixtures Θ) (F : Θ → D) :=
  ∀ x y, M.read x = M.read y → F x = F y

omit [MetricSpace D] in
theorem Same.refl (M : Mixtures Θ) (F : Θ → D) (x : Θ) : M.Same F x x :=
  fun _ _ _ => rfl

omit [MetricSpace D] in
private theorem replace_chain (h : M.Same F a b) (hr : M.Respects F)
    {c : ℝ} (hc : 0 < c) (e : M.read x - M.read y = c • (M.read a - M.read b))
    (n : ℕ) (hn : 0 < n) :
    F (M.mix y b (c / (c + n))) = F (M.mix x b (c / (c + n))) := by
  let r := c / (c + n)
  have ht : r ∈ Icc (0 : ℝ) 1 :=
    ⟨by unfold r; positivity,
      (div_le_one (by positivity)).mpr (le_add_of_nonneg_right (by positivity))⟩
  let z (j : ℕ) := M.mix y x (j / (n : ℝ))
  have hz (j : ℕ) (hj : j ≤ n) (u : M.Test) :
      u.val (z j) = u.val y + j / (n : ℝ) * (u.val x - u.val y) := by
    have hjn : j / (n : ℝ) ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one (by positivity)).mpr (by exact_mod_cast hj)⟩
    unfold z
    rw [u.property _ _ _ hjn]
    ring
  have step (j : ℕ) (hj : j < n) : F (M.mix (z j) b r) = F (M.mix (z (j+1)) b r) := by
    rw [← h _ _ ht]
    apply hr
    funext u
    have hu : u.val x - u.val y = c * (u.val a - u.val b) := congrFun e u
    unfold read
    rw [u.property _ _ _ ht, u.property _ _ _ ht, hz j hj.le, hz (j+1) hj, hu]
    unfold r
    push_cast
    field_simp
    ring
  have chain (j : ℕ) (hj : j ≤ n) : F (M.mix (z 0) b r) = F (M.mix (z j) b r) := by
    induction j with
    | zero => rfl
    | succ j ih => exact (ih (Nat.le_of_lt hj)).trans (step j hj)
  simpa [z, div_self (by positivity : (n : ℝ) ≠ 0), M.left, M.right] using chain n le_rfl

theorem Same.cancel (h : M.Same F a b) (hr : M.Respects F) (hf : Continuous F)
    {c : ℝ} (hc : 0 ≤ c) (e : M.read x - M.read y = c • (M.read a - M.read b)) :
    F x = F y := by
  rcases hc.eq_or_lt with h0 | hp
  · rw [← h0, zero_smul] at e
    exact hr x y (sub_eq_zero.mp e)
  have ht : Tendsto (fun n : ℕ => c / (c + n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono (fun _ => le_add_of_nonneg_left hc)
      tendsto_natCast_atTop_atTop)
  have hl (z) := ((hf.comp (M.line z b)).tendsto 0).comp ht
  have he := tendsto_nhds_unique_of_eventuallyEq (hl y) (hl x)
    ((eventually_gt_atTop 0).mono fun n hn => replace_chain h hr hp e n hn)
  simpa only [Function.comp_apply, M.left] using he.symm

theorem Same.scale (h : M.Same F a b) (hr : M.Respects F) (hf : Continuous F)
    {c : ℝ} (hc : 0 ≤ c) (e : M.read x - M.read y = c • (M.read a - M.read b)) :
    M.Same F x y := by
  intro z t ht
  apply h.cancel hr hf (mul_nonneg ht.1 hc)
  rw [M.read_mix _ _ ht, M.read_mix _ _ ht, add_sub_add_left_eq_sub,
    ← smul_sub, e, mul_smul]

theorem Same.mix (h : M.Same F a b) (e : M.Same F x y) (hr : M.Respects F) (hf : Continuous F)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : M.Same F (M.mix a x u) (M.mix b y u) := by
  have e₁ : M.Same F (M.mix a x u) (M.mix b x u) := by
    apply h.scale hr hf (sub_nonneg.mpr hu.2)
    rw [M.read_mix _ _ hu, M.read_mix _ _ hu, add_sub_add_right_eq_sub, smul_sub]
  have e₂ : M.Same F (M.mix b x u) (M.mix b y u) := by
    apply e.scale hr hf hu.1
    rw [M.read_mix _ _ hu, M.read_mix _ _ hu, add_sub_add_left_eq_sub, smul_sub]
  exact fun z t ht => (e₁ z t ht).trans (e₂ z t ht)

/-- Linear span of the interchangeable differences. In fact each
element is a single scaled difference. -/
def ignored [Nonempty Θ] (hr : M.Respects F) (hf : Continuous F) :
    Submodule ℝ (M.Test → ℝ) where
  carrier := {d | ∃ c : ℝ, 0 ≤ c ∧ ∃ x y, M.Same F x y ∧ d = c • (M.read x - M.read y)}
  zero_mem' := by
    let z := Classical.arbitrary Θ
    exact ⟨0, le_rfl, z, z, Same.refl M F z, (zero_smul _ _).symm⟩
  add_mem' := by
    rintro _ _ ⟨c, hc, a, b, hab, rfl⟩ ⟨d, hd, x, y, hxy, rfl⟩
    rcases (add_nonneg hc hd).eq_or_lt with he | hp
    · have hc' : c = 0 := by linarith
      have hd' : d = 0 := by linarith
      refine ⟨0, le_rfl, a, b, hab, ?_⟩
      simp [hc', hd']
    have ht : d / (c + d) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hd hp.le, (div_le_one hp).mpr (le_add_of_nonneg_left hc)⟩
    refine ⟨c + d, hp.le, _, _, hab.mix hxy hr hf ht, ?_⟩
    rw [M.read_mix _ _ ht, M.read_mix _ _ ht, add_sub_add_comm,
      ← smul_sub, ← smul_sub, smul_add, smul_smul, smul_smul,
      mul_sub, mul_one, mul_div_cancel₀ _ hp.ne', add_sub_cancel_right]
  smul_mem' := by
    rintro r _ ⟨c, hc, x, y, h, rfl⟩
    rw [smul_smul]
    rcases le_total 0 (r * c) with hp | hp
    · exact ⟨_, hp, x, y, h, rfl⟩
    exact ⟨_, neg_nonneg.mpr hp, y, x, h.symm, by rw [neg_smul, ← smul_neg, neg_sub]⟩

/-- Quotient out exactly those differences. Subtracting the value
at a base point leaves only directions relevant to the decision. -/
def value [Nonempty Θ] (hr : M.Respects F) (hf : Continuous F) (x : Θ) :=
  (ignored hr hf).mkQ (M.read x)

theorem same_iff [Nonempty Θ] (hr : M.Respects F) (hf : Continuous F) :
    M.Same F x y ↔ value hr hf x = value hr hf y := by
  rw [value, value, ← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker, Submodule.ker_mkQ]
  refine ⟨fun h => ⟨1, zero_le_one, x, y, h, (one_smul _ _).symm⟩, ?_⟩
  rintro ⟨c, hc, a, b, h, e⟩
  exact h.scale hr hf hc e

end Rati.Learning.Experiments.Mixtures

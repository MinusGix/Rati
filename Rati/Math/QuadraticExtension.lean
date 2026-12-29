/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/

module

public import Mathlib.Analysis.Convex.Cone.Extension
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Extending a weighted quadratic bound from chords of a convex set

View a point as a vector and a real label. If each difference
of labels is controlled by a weighted Euclidean norm of the
difference of vectors, one linear functional achieves all these
differences with the dual quadratic bound. Zero weights are
allowed, with division by zero interpreted as zero.
-/

@[expose] public section
noncomputable section
namespace Rati.Math.QuadraticExtension
open Real Set

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {s : Set E}

def directions (hs : Convex ℝ s) (hn : s.Nonempty) : Submodule ℝ E where
  carrier := {v | ∃ c : ℝ, 0 ≤ c ∧ ∃ x ∈ s, ∃ y ∈ s, v = c • (x-y)}
  zero_mem' := by
    obtain ⟨x,hx⟩ := hn
    exact ⟨0, le_rfl, x, hx, x, hx, (zero_smul _ _).symm⟩
  add_mem' := by
    rintro _ _ ⟨c,hc,x,hx,y,hy,rfl⟩ ⟨d,hd,u,hu,v,hv,rfl⟩
    rcases (add_nonneg hc hd).eq_or_lt with he|hp
    · have h₁ : c = 0 := by linarith
      have h₂ : d = 0 := by linarith
      exact ⟨0, le_rfl, x,hx,y,hy,by simp [h₁,h₂]⟩
    have hh : c / (c+d) + d / (c+d) = 1 := by rw [← add_div, div_self hp.ne']
    have h₁ := div_nonneg hc hp.le
    have h₂ := div_nonneg hd hp.le
    refine ⟨c+d,hp.le,_,hs hx hu h₁ h₂ hh,_,hs hy hv h₁ h₂ hh,?_⟩
    rw [add_sub_add_comm, ← smul_sub, ← smul_sub, smul_add, smul_smul, smul_smul,
      mul_div_cancel₀ _ hp.ne', mul_div_cancel₀ _ hp.ne']
  smul_mem' := by
    rintro r _ ⟨c,hc,x,hx,y,hy,rfl⟩
    rw [smul_smul]
    rcases le_total 0 (r*c) with hp|hp
    · exact ⟨_,hp,x,hx,y,hy,rfl⟩
    exact ⟨_,neg_nonneg.mpr hp,y,hy,x,hx,by rw [neg_smul, ← smul_neg, neg_sub]⟩

/-- When the second coordinate is determined by the first, it
is affine on the first projection of the convex set. -/
theorem factor {F : Type*} [AddCommGroup F] [Module ℝ F] {T : Set (E × F)}
    (ht : Convex ℝ T) (hn : T.Nonempty)
    (hd : ∀ x ∈ T, ∀ y ∈ T, x.1 = y.1 → x.2 = y.2) :
    ∃ g : E →ₗ[ℝ] F, ∀ x ∈ T, ∀ y ∈ T, g (x.1 - y.1) = x.2 - y.2 := by
  let D := directions ht hn
  let L := (LinearMap.fst ℝ E F).comp D.subtype
  have hl : L.ker = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    rintro ⟨v,hv⟩ he
    change v.1 = 0 at he
    apply Subtype.ext
    change v = 0
    obtain ⟨c,_,x,hx,y,hy,rfl⟩ := (show v ∈ directions ht hn from hv)
    rw [Prod.smul_fst, Prod.fst_sub, smul_eq_zero] at he
    rcases he with h|h
    · rw [h, zero_smul]
    have hf := sub_eq_zero.mp h
    rw [Prod.ext hf (hd x hx y hy hf), sub_self, smul_zero]
  obtain ⟨G,hg⟩ := L.exists_leftInverse_of_injective hl
  refine ⟨(LinearMap.snd ℝ E F).comp (D.subtype.comp G),fun x hx y hy => ?_⟩
  let z : D := ⟨x-y,1,zero_le_one,x,hx,y,hy,(one_smul _ _).symm⟩
  have he : G (x.1-y.1) = z := LinearMap.congr_fun hg z
  change (G (x.1-y.1)).val.2 = _
  rw [he]
  rfl

/-- Extend the second coordinate on the subspace of differences.
The controlling function may be asymmetric, as for the sum of
positive parts. -/
theorem dominated {S : Set (E × ℝ)} (ht : Convex ℝ S) (hn : S.Nonempty)
    (B : E → ℝ) (hz₀ : B 0 = 0)
    (hm : ∀ a : ℝ, 0 < a → ∀ x, B (a • x) = a * B x)
    (ha : ∀ x y, B (x+y) ≤ B x + B y)
    (hd : ∀ x ∈ S, ∀ y ∈ S, x.2 - y.2 ≤ B (x.1 - y.1)) :
    ∃ g : E →ₗ[ℝ] ℝ,
      (∀ x ∈ S, ∀ y ∈ S, g (x.1 - y.1) = x.2 - y.2) ∧ ∀ u, g u ≤ B u := by
  let L := (LinearMap.snd ℝ E ℝ).toPMap (directions ht hn)
  have hl : ∀ x : L.domain, L x ≤ B x.val.1 := by
    rintro ⟨v,hv⟩
    change v.2 ≤ B v.1
    obtain ⟨c,hh,x,hx,y,hy,rfl⟩ := (show _ ∈ directions ht hn from hv)
    rcases hh.eq_or_lt with he|hp'
    · rw [← he, zero_smul]
      exact hz₀.symm.le
    rw [Prod.smul_fst, hm c hp', Prod.smul_snd, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hd x hx y hy) hh
  obtain ⟨F,hF,hg⟩ := exists_extension_of_le_sublinear L (fun v => B v.1)
    (fun a h v => hm a h v.1) (fun x y => ha x.1 y.1) hl
  have hz (b : ℝ) : F (0,b) ≤ 0 := (hg (0,b)).trans_eq hz₀
  have hz' (b : ℝ) : F (0,b) = 0 := by
    refine (hz b).antisymm ?_
    have he := hz (-b)
    rw [show ((0,-b) : E × ℝ) = -(0,b) by simp, map_neg] at he
    exact neg_nonpos.mp he
  refine ⟨F.comp (LinearMap.inl ℝ _ _), ?_, ?_⟩
  · intro x hx y hy
    have hxy : x-y ∈ L.domain := ⟨1,zero_le_one,x,hx,y,hy,(one_smul _ _).symm⟩
    have he : F (x-y) = x.2 - y.2 := hF ⟨x-y,hxy⟩
    change F (x.1 - y.1,0) = _
    rw [← he, show x-y = (x.1-y.1,0) + (0,x.2-y.2) by ext <;> simp, map_add, hz', add_zero]
  exact fun u => hg (u,0)

variable {I : Type*} [Fintype I] (p : I → ℝ) {C : ℝ}

theorem coefficients (g : (I → ℝ) →ₗ[ℝ] ℝ) :
    ∃ f : I → ℝ, ∀ u : I → ℝ, g u = ∑ i, u i * f i := by
  classical
  refine ⟨fun i => g (Pi.single i 1), fun u => ?_⟩
  conv => lhs; rw [pi_eq_sum_univ' u]
  simp only [map_sum, map_smul, smul_eq_mul]

def weighted (x : I → ℝ) : EuclideanSpace ℝ I :=
  WithLp.toLp 2 fun i => x i / √(p i)

omit [Fintype I] in
theorem weighted_add (x y : I → ℝ) : weighted p (x+y) = weighted p x + weighted p y := by
  ext i
  exact add_div _ _ _

omit [Fintype I] in
theorem weighted_mul (a : ℝ) (x : I → ℝ) : weighted p (a • x) = a • weighted p x := by
  ext i
  exact mul_div_assoc _ _ _

theorem weighted_eq (hp : ∀ i, 0 ≤ p i) (x : I → ℝ) :
    ‖weighted p x‖ = √(∑ i, x i ^ 2 / p i) := by
  rw [EuclideanSpace.norm_eq]
  simp only [weighted, WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs, div_pow,
    sq_sqrt (hp _)]

def bound (C : ℝ) (x : (I → ℝ) × ℝ) := √C * ‖weighted p x.1‖

theorem bound_add (C : ℝ) (x y : (I → ℝ) × ℝ) :
    bound p C (x+y) ≤ bound p C x + bound p C y := by
  simp only [bound, Prod.fst_add, weighted_add, ← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (sqrt_nonneg _)

theorem bound_mul (C a : ℝ) (ha : 0 < a) (x : (I → ℝ) × ℝ) :
    bound p C (a • x) = a * bound p C x := by
  simp only [bound, Prod.smul_fst, weighted_mul, norm_smul, Real.norm_eq_abs, abs_of_pos ha]
  ring

variable {T : Set ((I → ℝ) × ℝ)}

/-- Extend the linear coordinate on differences. Applying
Hahn–Banach to the graph avoids first choosing a basis of the
observable directions. -/
theorem extend (hp : ∀ i, 0 ≤ p i) (hc : 0 ≤ C)
    (ht : Convex ℝ T) (hn : T.Nonempty)
    (hd : ∀ x ∈ T, ∀ y ∈ T,
      (x.2 - y.2) ^ 2 ≤ C * ∑ i, (x.1 i - y.1 i) ^ 2 / p i) :
    ∃ g : (I → ℝ) →ₗ[ℝ] ℝ,
      (∀ x ∈ T, ∀ y ∈ T, g (x.1 - y.1) = x.2 - y.2) ∧
      ∀ u, g u ≤ √(C * ∑ i, u i ^ 2 / p i) := by
  let B (u : I → ℝ) := √C * ‖weighted p u‖
  have he (u : I → ℝ) : B u = √(C * ∑ i, u i ^ 2 / p i) := by
    rw [sqrt_mul hc, ← weighted_eq p hp]
  simp_rw [← he]
  apply dominated ht hn B (by simp [he])
    (fun a h u => bound_mul p C a h (u,0)) (fun x y => bound_add p C (x,0) (y,0))
  intro x hx y hy
  rw [he]
  exact le_sqrt_of_sq_le (hd x hx y hy)

/-- A weighted Euclidean dual certificate for the entire set. -/
theorem score (hp : ∀ i, 0 ≤ p i) (hc : 0 ≤ C)
    (ht : Convex ℝ T) (hn : T.Nonempty)
    (hd : ∀ x ∈ T, ∀ y ∈ T,
      (x.2 - y.2) ^ 2 ≤ C * ∑ i, (x.1 i - y.1 i) ^ 2 / p i) :
    ∃ f : I → ℝ,
      (∀ x ∈ T, ∀ y ∈ T, ∑ i, (x.1 i - y.1 i) * f i = x.2 - y.2) ∧
      (∑ i, p i * f i ^ 2) ≤ C ∧ ∀ i, p i = 0 → f i = 0 := by
  classical
  obtain ⟨g,he,hg⟩ := extend p hp hc ht hn hd
  obtain ⟨f,hf⟩ := coefficients g
  refine ⟨f, fun x hx y hy => (hf (x.1-y.1)).symm.trans (he x hx y hy), ?_, ?_⟩
  · have hv := hg (fun i => p i * f i)
    rw [hf] at hv
    have h₁ (i : I) : p i * f i * f i = p i * f i ^ 2 := by ring
    have h₂ (i : I) : (p i * f i) ^ 2 / p i = p i * f i ^ 2 := by
      by_cases hz : p i = 0
      · simp [hz]
      field_simp
    simp_rw [h₁, h₂] at hv
    have hu : 0 ≤ ∑ i, p i * f i ^ 2 :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (sq_nonneg _)
    have hh := pow_le_pow_left₀ hu hv 2
    rw [sq_sqrt (mul_nonneg hc hu)] at hh
    rcases hu.eq_or_lt with h|h
    · exact h.symm.le.trans hc
    exact le_of_mul_le_mul_right (by rwa [← sq]) h
  intro i hi
  have hv (c : ℝ) := hg (Pi.single i c)
  have hu (c : ℝ) : g (Pi.single i c) ≤ 0 := by
    have h (j : I) : ((Pi.single i c : I → ℝ) j) ^ 2 / p j = 0 := by
      by_cases hj : j = i <;> simp [hj, hi]
    simpa only [h, Finset.sum_const_zero, mul_zero, sqrt_zero] using hv c
  have hh : g (Pi.single i 1) = 0 := by
    refine (hu 1).antisymm ?_
    have hh := hu (-1)
    rw [Pi.single_neg, map_neg] at hh
    exact neg_nonpos.mp hh
  simpa [hf, Pi.single_apply] using hh

end Rati.Math.QuadraticExtension

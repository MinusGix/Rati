/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Math.FinExtrema
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Finite Probability Distributions, Statistical Channels, and Exact Bayes

`ℝ`-free algebraic foundation for finite distributions (`ProbDist`), Markov channels / Blackwell
experiments (`Channel`), garbling and Blackwell dominance, exact Bayesian posteriors,
multi-environment product channels, and parameter identifiability/marginalization.

All definitions and theorems hold over any linearly ordered field `R`
(`[Field R] [LinearOrder R] [IsStrictOrderedRing R]`, such as `ℚ` or `ℝ`).

## Main definitions & results

* `ProbDist α R`: finite probability distribution on `[Fintype α]` over `R`, with `dirac`,
  `uniform`, `uniformOn`, `ofNonnegWeights`, `expect`, `map`, `bind`, `prod`, and `mix`.
* Expectation algebra: `expect_const`, `expect_add`, `expect_sub`, `expect_const_mul`,
  `expect_mono`, `expect_le_finMax`, `finMin_le_expect`, `abs_expect_sub_le`, `expect_bind`.
* `Channel Θ Y R`: Markov kernel `Θ → ProbDist Y R`, with `ofDet`, `id`, `comp` (garbling),
  `prod` (multi-environment observation), and `BlackwellDominates`.
* Exact Bayes: `Channel.joint`, `Channel.marginal`, `Channel.posterior`, and `Channel.bayes_rule`.
* Parameter extraction & confounding: `Channel.Identifiable`, `Channel.Identifiable.of_dominates`,
  `Channel.slicePsi`, and `Channel.marginalizePsi`.
-/

namespace Rati.Learning

open Rati.Math

section ProbDist

/-- A finite probability distribution over `α` taking values in a linearly ordered field `R`. -/
@[ext]
structure ProbDist (α : Type*) (R : Type*) [Fintype α] [Field R] [LinearOrder R] where
  /-- Probability mass assigned to each element. -/
  prob : α → R
  /-- Every probability mass is nonnegative. -/
  nonneg : ∀ a, 0 ≤ prob a
  /-- Probability masses sum to `1`. -/
  sum_eq_one : ∑ a : α, prob a = 1

instance {α R : Type*} [Fintype α] [Field R] [LinearOrder R] :
    CoeFun (ProbDist α R) (fun _ => α → R) where
  coe := ProbDist.prob

namespace ProbDist

section Basic

variable {α β γ R : Type*} [Fintype α] [Fintype β] [Fintype γ]
variable [Field R] [LinearOrder R]

/-- Expectation `𝔼_{a ∼ p}[f a]`. -/
def expect (p : ProbDist α R) (f : α → R) : R :=
  ∑ a : α, p a * f a

lemma expect_congr (p : ProbDist α R) {f g : α → R} (h : ∀ a, f a = g a) :
    p.expect f = p.expect g :=
  Finset.sum_congr rfl fun a _ => by rw [h a]

@[simp]
lemma expect_const (p : ProbDist α R) (c : R) : p.expect (fun _ => c) = c := by
  simp [expect, ← Finset.sum_mul, p.sum_eq_one]

lemma expect_add (p : ProbDist α R) (f g : α → R) :
    p.expect (fun a => f a + g a) = p.expect f + p.expect g := by
  simp [expect, mul_add, Finset.sum_add_distrib]

lemma expect_sub (p : ProbDist α R) (f g : α → R) :
    p.expect (fun a => f a - g a) = p.expect f - p.expect g := by
  simp [expect, mul_sub, Finset.sum_sub_distrib]

lemma expect_const_mul (p : ProbDist α R) (c : R) (f : α → R) :
    p.expect (fun a => c * f a) = c * p.expect f := by
  simp only [expect, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => by ring

lemma expect_mul_const (p : ProbDist α R) (f : α → R) (c : R) :
    p.expect (fun a => f a * c) = p.expect f * c := by
  simp only [expect, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => by ring

end Basic

section Ordered

variable {α β γ R : Type*} [Fintype α] [Fintype β] [Fintype γ]
variable [Field R] [LinearOrder R] [IsStrictOrderedRing R]

lemma le_one (p : ProbDist α R) (a : α) : p a ≤ 1 := by
  rw [← p.sum_eq_one]
  exact Finset.single_le_sum (fun x _ => p.nonneg x) (Finset.mem_univ a)

/-- Normalize any nonnegative weight vector with strictly positive total mass into a `ProbDist`. -/
def ofNonnegWeights (w : α → R) (hw : ∀ a, 0 ≤ w a) (hpos : 0 < ∑ a : α, w a) :
    ProbDist α R where
  prob a := w a / ∑ x : α, w x
  nonneg a := div_nonneg (hw a) (le_of_lt hpos)
  sum_eq_one := by
    rw [← Finset.sum_div]
    exact div_self (ne_of_gt hpos)

@[simp]
lemma ofNonnegWeights_apply (w : α → R) (hw : ∀ a, 0 ≤ w a) (hpos : 0 < ∑ a : α, w a) (a : α) :
    ofNonnegWeights w hw hpos a = w a / ∑ x : α, w x := rfl

/-- Point-mass (Dirac) distribution at `a`. -/
def dirac [DecidableEq α] (a : α) : ProbDist α R where
  prob x := if x = a then 1 else 0
  nonneg x := by
    split_ifs
    · exact zero_le_one
    · exact le_rfl
  sum_eq_one := by simp

@[simp]
lemma dirac_apply [DecidableEq α] (a x : α) :
    (dirac (R := R) a) x = if x = a then 1 else 0 := rfl

/-- Uniform distribution over a nonempty finset `s`. -/
def uniformOn [DecidableEq α] (s : Finset α) (hs : s.Nonempty) : ProbDist α R where
  prob a := if a ∈ s then (s.card : R)⁻¹ else 0
  nonneg a := by
    split_ifs
    · exact inv_nonneg.mpr (Nat.cast_nonneg _)
    · exact le_rfl
  sum_eq_one := by
    have hcard : (s.card : R) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hs)
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
      mul_inv_cancel₀ hcard]

@[simp]
lemma uniformOn_apply [DecidableEq α] (s : Finset α) (hs : s.Nonempty) (a : α) :
    uniformOn (R := R) s hs a = if a ∈ s then (s.card : R)⁻¹ else 0 := rfl

/-- Uniform distribution over a nonempty finite type `α`. -/
def uniform [Nonempty α] : ProbDist α R where
  prob _ := (Fintype.card α : R)⁻¹
  nonneg _ := inv_nonneg.mpr (Nat.cast_nonneg _)
  sum_eq_one := by
    have hcard : (Fintype.card α : R) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hcard]

@[simp]
lemma uniform_apply [Nonempty α] (a : α) :
    (uniform (α := α) (R := R)) a = (Fintype.card α : R)⁻¹ := rfl

/-- Convex mixture `(1 - t) * p + t * q` for `t ∈ [0, 1]`. -/
def mix (t : R) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (p q : ProbDist α R) : ProbDist α R where
  prob a := (1 - t) * p a + t * q a
  nonneg a :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) (p.nonneg a)) (mul_nonneg ht0 (q.nonneg a))
  sum_eq_one := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, p.sum_eq_one, q.sum_eq_one]
    ring

@[simp]
lemma mix_apply (t : R) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (p q : ProbDist α R) (a : α) :
    mix t ht0 ht1 p q a = (1 - t) * p a + t * q a := rfl

/-- Pushforward (map) of a distribution along `f : α → β`. -/
def map [DecidableEq β] (f : α → β) (p : ProbDist α R) : ProbDist β R where
  prob b := ∑ a : α, if f a = b then p a else 0
  nonneg b := Finset.sum_nonneg fun a _ => by
    split_ifs
    · exact p.nonneg a
    · exact le_rfl
  sum_eq_one := by
    rw [Finset.sum_comm]
    simp [p.sum_eq_one]

/-- Monadic bind (marginalization along a Markov kernel `k : α → ProbDist β R`). -/
def bind (p : ProbDist α R) (k : α → ProbDist β R) : ProbDist β R where
  prob b := ∑ a : α, p a * k a b
  nonneg b := Finset.sum_nonneg fun a _ => mul_nonneg (p.nonneg a) ((k a).nonneg b)
  sum_eq_one := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, (k _).sum_eq_one, mul_one]
    exact p.sum_eq_one

omit [IsStrictOrderedRing R] in
@[simp]
lemma map_apply [DecidableEq β] [IsStrictOrderedRing R]
    (f : α → β) (p : ProbDist α R) (b : β) :
    p.map f b = ∑ a : α, if f a = b then p a else 0 := rfl

omit [IsStrictOrderedRing R] in
@[simp]
lemma bind_apply [IsStrictOrderedRing R]
    (p : ProbDist α R) (k : α → ProbDist β R) (b : β) :
    p.bind k b = ∑ a : α, p a * k a b := rfl

lemma bind_assoc (p : ProbDist α R) (k₁ : α → ProbDist β R) (k₂ : β → ProbDist γ R) :
    (p.bind k₁).bind k₂ = p.bind (fun a => (k₁ a).bind k₂) := by
  ext c
  simp only [bind_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

@[simp]
lemma dirac_bind [DecidableEq α] (a : α) (k : α → ProbDist β R) :
    (dirac a).bind k = k a := by
  ext b
  simp

@[simp]
lemma bind_dirac [DecidableEq α] (p : ProbDist α R) :
    p.bind dirac = p := by
  ext a
  simp

/-- Independent product distribution `p ⊗ q`. -/
def prod (p : ProbDist α R) (q : ProbDist β R) : ProbDist (α × β) R where
  prob x := p x.1 * q x.2
  nonneg x := mul_nonneg (p.nonneg x.1) (q.nonneg x.2)
  sum_eq_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, q.sum_eq_one, mul_one]
    exact p.sum_eq_one

@[simp]
lemma prod_apply (p : ProbDist α R) (q : ProbDist β R) (x : α × β) :
    p.prod q x = p x.1 * q x.2 := rfl

lemma expect_mono (p : ProbDist α R) {f g : α → R} (h : ∀ a, f a ≤ g a) :
    p.expect f ≤ p.expect g :=
  Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a) (p.nonneg a)

lemma expect_le_finMax [Nonempty α] (p : ProbDist α R) (f : α → R) :
    p.expect f ≤ finMax f := by
  calc p.expect f ≤ p.expect (fun _ => finMax f) := p.expect_mono (le_finMax f)
    _ = finMax f := p.expect_const _

lemma finMin_le_expect [Nonempty α] (p : ProbDist α R) (f : α → R) :
    finMin f ≤ p.expect f := by
  calc finMin f = p.expect (fun _ => finMin f) := (p.expect_const _).symm
    _ ≤ p.expect f := p.expect_mono (finMin_le f)

/-- `ℝ`-free 1-Lipschitz bound for expectation in the supremum norm. -/
lemma abs_expect_sub_le [Nonempty α] (p : ProbDist α R) (f g : α → R) :
    |p.expect f - p.expect g| ≤ finMax (fun a => |f a - g a|) := by
  rw [← p.expect_sub]
  calc |∑ a : α, p a * (f a - g a)|
      ≤ ∑ a : α, |p a * (f a - g a)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ a : α, p a * |f a - g a| := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [abs_mul, abs_of_nonneg (p.nonneg a)]
    _ = p.expect (fun a => |f a - g a|) := rfl
    _ ≤ finMax (fun a => |f a - g a|) := p.expect_le_finMax _

@[simp]
lemma expect_dirac [DecidableEq α] (a : α) (f : α → R) :
    (dirac a).expect f = f a := by
  simp [expect]

lemma expect_mix (t : R) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (p q : ProbDist α R) (f : α → R) :
    (mix t ht0 ht1 p q).expect f = (1 - t) * p.expect f + t * q.expect f := by
  simp only [expect, mix_apply, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun a _ => by ring

lemma expect_bind (p : ProbDist α R) (k : α → ProbDist β R) (f : β → R) :
    (p.bind k).expect f = p.expect (fun a => (k a).expect f) := by
  simp only [expect, bind_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

lemma expect_map [DecidableEq β] (f : α → β) (p : ProbDist α R) (g : β → R) :
    (p.map f).expect g = p.expect (fun a => g (f a)) := by
  simp only [expect, map_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp

end Ordered

end ProbDist

end ProbDist

section Channel

/-- A statistical channel (Markov kernel / Blackwell experiment) `Θ → Δ(Y)` over `R`. -/
@[ext]
structure Channel (Θ Y R : Type*) [Fintype Y] [Field R] [LinearOrder R] where
  /-- Conditional observation distribution `K(· | θ)` for each latent parameter `θ`. -/
  kernel : Θ → ProbDist Y R

instance {Θ Y R : Type*} [Fintype Y] [Field R] [LinearOrder R] :
    CoeFun (Channel Θ Y R) (fun _ => Θ → ProbDist Y R) where
  coe := Channel.kernel

namespace Channel

variable {Θ Ψ Y Z W R : Type*} [Fintype Y] [Fintype Z] [Fintype W]
variable [Field R] [LinearOrder R]

/-- A channel is point-identifiable if distinct parameters induce distinct observation laws. -/
def Identifiable (K : Channel Θ Y R) : Prop :=
  Function.Injective K.kernel

/-- Slice a joint `(θ, ψ)` channel at a known nuisance / irrationality parameter `ψ`. -/
def slicePsi (K : Channel (Θ × Ψ) Y R) (ψ : Ψ) : Channel Θ Y R where
  kernel θ := K (θ, ψ)

@[simp]
lemma slicePsi_apply (K : Channel (Θ × Ψ) Y R) (ψ : Ψ) (θ : Θ) (y : Y) :
    K.slicePsi ψ θ y = K (θ, ψ) y := rfl

section Ordered

variable [IsStrictOrderedRing R]

/-- Deterministic channel induced by a function `f : Θ → Y`. -/
def ofDet [DecidableEq Y] (f : Θ → Y) : Channel Θ Y R where
  kernel θ := ProbDist.dirac (f θ)

@[simp]
lemma ofDet_apply [DecidableEq Y] (f : Θ → Y) (θ : Θ) (y : Y) :
    ofDet (R := R) f θ y = if y = f θ then 1 else 0 := rfl

/-- Identity channel on a finite type `Θ`. -/
def id [Fintype Θ] [DecidableEq Θ] : Channel Θ Θ R :=
  ofDet _root_.id

/-- Sequential composition (Blackwell garbling) `G ∘ K`. -/
def comp (G : Channel Y Z R) (K : Channel Θ Y R) : Channel Θ Z R where
  kernel θ := (K θ).bind G.kernel

@[simp]
lemma comp_apply (G : Channel Y Z R) (K : Channel Θ Y R) (θ : Θ) (z : Z) :
    G.comp K θ z = ∑ y : Y, K θ y * G y z := rfl

lemma comp_assoc (H : Channel Z W R) (G : Channel Y Z R) (K : Channel Θ Y R) :
    (H.comp G).comp K = H.comp (G.comp K) := by
  ext θ w
  exact congrArg (fun d => d w) (ProbDist.bind_assoc (K θ) G.kernel H.kernel).symm

@[simp]
lemma id_comp [DecidableEq Y] (K : Channel Θ Y R) :
    (Channel.id (Θ := Y) (R := R)).comp K = K := by
  ext θ y
  exact congrArg (fun d => d y) (ProbDist.bind_dirac (K θ))

@[simp]
lemma comp_id [Fintype Θ] [DecidableEq Θ] (K : Channel Θ Y R) :
    K.comp (Channel.id (Θ := Θ) (R := R)) = K := by
  ext θ y
  exact congrArg (fun d => d y) (ProbDist.dirac_bind θ K.kernel)

/-- Independent product (multi-environment / simultaneous observation) of two channels. -/
def prod (K₁ : Channel Θ Y R) (K₂ : Channel Θ Z R) : Channel Θ (Y × Z) R where
  kernel θ := (K₁ θ).prod (K₂ θ)

@[simp]
lemma prod_apply (K₁ : Channel Θ Y R) (K₂ : Channel Θ Z R) (θ : Θ) (yz : Y × Z) :
    (K₁.prod K₂) θ yz = K₁ θ yz.1 * K₂ θ yz.2 := rfl

/-- Blackwell dominance: `K₁` is at least as informative as `K₂` if `K₂` is a garbling of `K₁`. -/
def BlackwellDominates (K₁ : Channel Θ Y R) (K₂ : Channel Θ Z R) : Prop :=
  ∃ G : Channel Y Z R, G.comp K₁ = K₂

lemma BlackwellDominates.refl (K : Channel Θ Y R) :
    BlackwellDominates K K := by
  classical
  exact ⟨Channel.id, id_comp K⟩

lemma BlackwellDominates.trans {K₁ : Channel Θ Y R} {K₂ : Channel Θ Z R} {K₃ : Channel Θ W R}
    (h₁₂ : BlackwellDominates K₁ K₂) (h₂₃ : BlackwellDominates K₂ K₃) :
    BlackwellDominates K₁ K₃ := by
  rcases h₁₂ with ⟨G₁, rfl⟩
  rcases h₂₃ with ⟨G₂, rfl⟩
  exact ⟨G₂.comp G₁, comp_assoc G₂ G₁ K₁⟩

lemma Identifiable.of_dominates {K₁ : Channel Θ Y R} {K₂ : Channel Θ Z R}
    (hdom : BlackwellDominates K₁ K₂) (hid : Identifiable K₂) : Identifiable K₁ := by
  rcases hdom with ⟨G, rfl⟩
  intro θ₁ θ₂ h
  apply hid
  ext z
  simp [comp_apply, h]

lemma identifiable_ofDet_iff [DecidableEq Y] (f : Θ → Y) :
    Identifiable (ofDet (R := R) f) ↔ Function.Injective f := by
  constructor
  · intro hinj θ₁ θ₂ h
    apply hinj
    ext y
    simp [h]
  · intro hinj θ₁ θ₂ h
    have h1 : ofDet (R := R) f θ₁ (f θ₁) = ofDet (R := R) f θ₂ (f θ₁) :=
      congrArg (fun d => d (f θ₁)) h
    simp only [ofDet_apply, ↓reduceIte] at h1
    by_cases heq : f θ₁ = f θ₂
    · exact hinj heq
    · simp [heq] at h1

/-- Joint distribution `P_K(θ, y) = prior θ * K θ y`. -/
def joint [Fintype Θ] (prior : ProbDist Θ R) (K : Channel Θ Y R) : ProbDist (Θ × Y) R where
  prob x := prior x.1 * K x.1 x.2
  nonneg x := mul_nonneg (prior.nonneg x.1) ((K x.1).nonneg x.2)
  sum_eq_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, (K _).sum_eq_one, mul_one]
    exact prior.sum_eq_one

@[simp]
lemma joint_apply [Fintype Θ] (prior : ProbDist Θ R) (K : Channel Θ Y R) (x : Θ × Y) :
    K.joint prior x = prior x.1 * K x.1 x.2 := rfl

/-- Marginal observation distribution `P_K(y) = ∑ θ, prior θ * K θ y`. -/
def marginal [Fintype Θ] (prior : ProbDist Θ R) (K : Channel Θ Y R) : ProbDist Y R :=
  prior.bind K.kernel

@[simp]
lemma marginal_apply [Fintype Θ] (prior : ProbDist Θ R) (K : Channel Θ Y R) (y : Y) :
    K.marginal prior y = ∑ θ : Θ, prior θ * K θ y := rfl

/-- Exact Bayesian posterior `P_K(θ | y)` at any observation `y` with positive marginal mass. -/
def posterior [Fintype Θ] (prior : ProbDist Θ R) (K : Channel Θ Y R)
    (y : Y) (hy : 0 < K.marginal prior y) : ProbDist Θ R :=
  ProbDist.ofNonnegWeights (fun θ => prior θ * K θ y)
    (fun θ => mul_nonneg (prior.nonneg θ) ((K θ).nonneg y)) hy

@[simp]
lemma posterior_apply [Fintype Θ] (prior : ProbDist Θ R) (K : Channel Θ Y R)
    (y : Y) (hy : 0 < K.marginal prior y) (θ : Θ) :
    K.posterior prior y hy θ = (prior θ * K θ y) / K.marginal prior y := rfl

/-- Exact Bayes' rule identity: `P_K(y) * P_K(θ | y) = prior θ * K(y | θ)`. -/
lemma bayes_rule [Fintype Θ] (prior : ProbDist Θ R) (K : Channel Θ Y R)
    (y : Y) (hy : 0 < K.marginal prior y) (θ : Θ) :
    K.marginal prior y * K.posterior prior y hy θ = prior θ * K θ y := by
  simp only [posterior_apply]
  exact mul_div_cancel₀ _ (ne_of_gt hy)

/-- Marginalize a joint `(θ, ψ)` channel over an unknown nuisance parameter `ψ ∼ ν`. -/
def marginalizePsi [Fintype Ψ] (K : Channel (Θ × Ψ) Y R) (ν : ProbDist Ψ R) : Channel Θ Y R where
  kernel θ := ν.bind (fun ψ => K (θ, ψ))

@[simp]
lemma marginalizePsi_apply [Fintype Ψ] (K : Channel (Θ × Ψ) Y R) (ν : ProbDist Ψ R)
    (θ : Θ) (y : Y) :
    K.marginalizePsi ν θ y = ∑ ψ : Ψ, ν ψ * K (θ, ψ) y := rfl

end Ordered

end Channel

end Channel

end Rati.Learning

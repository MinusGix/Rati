/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
module
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# A polynomial in log time with a power saving

Work in the variable s = log t. An exponentially small error in s
is a power saving in t. Integrating that error contributes a constant
and another exponentially small error. This gives a uniform induction
on pole order, including continuous dependence of all coefficients on
a parameter. Neither the parameter space nor the original functions
need to be bounded.
-/

@[expose] public section

noncomputable section
namespace Rati.SLT.Phase.LogPolynomial

open Filter Topology Real Set

variable {U : Type*} {f g : ℝ → U → ℝ} {m n : ℕ}

/-- A power saving uniform in the last argument. -/
def Decays (f : ℝ → U → ℝ) : Prop :=
  ∃ δ > 0, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s : ℝ in atTop, ∀ x, |f s x| ≤ C * exp (-(δ * s))

namespace Decays

theorem zero : Decays (fun (_ : ℝ) (_ : U) => (0:ℝ)) := by
  exact ⟨1, one_pos, 0, le_rfl, by simp⟩

theorem mono (hf : Decays f) (he : ∀ᶠ s in atTop, ∀ x, |g s x| ≤ |f s x|) : Decays g := by
  obtain ⟨δ, hd, C, hc, h⟩ := hf
  exact ⟨δ, hd, C, hc, (he.and h).mono fun s hs x => (hs.1 x).trans (hs.2 x)⟩

theorem add (hf : Decays f) (hg : Decays g) : Decays (fun s x => f s x + g s x) := by
  obtain ⟨δ, hd, C, hc, h⟩ := hf
  obtain ⟨ε, he, D, hd', h'⟩ := hg
  refine ⟨min δ ε, lt_min hd he, C+D, by positivity, ?_⟩
  filter_upwards [h, h', eventually_ge_atTop 0] with s hs hs' h0 x
  rw [add_mul]
  refine (abs_add_le _ _).trans (add_le_add ((hs x).trans ?_) ((hs' x).trans ?_))
  · gcongr
    exact min_le_left _ _
  · gcongr
    exact min_le_right _ _

theorem const_mul (hf : Decays f) (a : ℝ) : Decays (fun s x => a * f s x) := by
  obtain ⟨δ, hd, C, hc, h⟩ := hf
  refine ⟨δ, hd, |a| * C, by positivity, ?_⟩
  filter_upwards [h] with s hs x
  rw [abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hs x) (abs_nonneg _)

theorem eval (hf : Decays f) (x : ℝ → U) :
    Tendsto (fun s => f s (x s)) atTop (𝓝 0) := by
  obtain ⟨δ, hd, C, hc, h⟩ := hf
  have ht := (tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_id.const_mul_atTop hd)).const_mul C
  rw [mul_zero] at ht
  exact squeeze_zero_norm' (by simpa only [Real.norm_eq_abs] using! h.mono fun s hs => hs (x s)) ht

private theorem oscillation {δ C T : ℝ} (hd : 0 < δ) (hc : 0 ≤ C)
    {F G : ℝ → ℝ} (h : ∀ s, T ≤ s → |G s| ≤ C * exp (-(δ * s)))
    (hdiff : ∀ s, HasDerivAt F (G s) s) {u v : ℝ} (hu : T ≤ u) (hv : u ≤ v) :
    |F v - F u| ≤ C/δ * exp (-(δ*u)) := by
  rcases hv.eq_or_lt with rfl|hv
  · rw [sub_self, abs_zero]
    positivity
  let E s := exp (-(δ * s))
  have he (s) : HasDerivAt E (-(δ*E s)) s := by
    simpa only [E, mul_one, mul_neg, neg_mul, Pi.neg_apply, mul_comm] using!
      (((hasDerivAt_id' s).const_mul δ).neg.exp)
  obtain ⟨s, hs, hs'⟩ := exists_ratio_hasDerivAt_eq_ratio_slope F G hv
    (fun s _ => (hdiff s).continuousAt.continuousWithinAt) (fun s _ => hdiff s)
    E (fun s => -(δ*E s)) (fun s _ => (he s).continuousAt.continuousWithinAt) (fun s _ => he s)
  have hp (s) : 0 < E s := exp_pos _
  have hle : E v ≤ E u := exp_le_exp.mpr (neg_le_neg (by gcongr))
  apply le_of_mul_le_mul_right _ (mul_pos hd (hp s))
  calc
    _ = |(E v - E u) * G s| := by
      rw [hs', abs_mul, abs_neg, abs_of_pos (mul_pos hd (hp s))]
    _ ≤ E u * (C * E s) := by
      rw [abs_mul, abs_of_nonpos (sub_nonpos.mpr hle)]
      exact mul_le_mul (by linarith [hp v]) (h s (hu.trans hs.1.le)) (abs_nonneg _) (hp u).le
    _ = _ := by
      change _ = C/δ * E u * _
      field_simp

/-- A uniformly small derivative has a limiting integration constant.
The same exponent works for the primitive after subtracting the limit. -/
theorem primitive [TopologicalSpace U] (hg : Decays g)
    (hdiff : ∀ s x, HasDerivAt (fun r => f r x) (g s x) s)
    (hf : ∀ s, Continuous (f s)) :
    ∃ c : U → ℝ, Continuous c ∧ Decays (fun s x => f s x - c x) := by
  obtain ⟨δ, hd, C, hc, h⟩ := hg
  obtain ⟨T, ht⟩ := eventually_atTop.mp h
  let B s := C/δ * exp (-(δ * s))
  have hB : Tendsto B atTop (𝓝 0) := by
    simpa only [mul_zero] using! (tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop hd)).const_mul (C/δ)
  have hu (x : U) {u v} (h₁ : T ≤ u) (h₂ : u ≤ v) : |f v x - f u x| ≤ B u :=
    oscillation hd hc (fun s hs => ht s hs x) (fun s => hdiff s x) h₁ h₂
  have hcauchy (x : U) : Cauchy (map (fun s => f s x) atTop) := by
    refine Metric.cauchy_iff.mpr ⟨inferInstance, fun ε he => ?_⟩
    obtain ⟨R, hr⟩ := eventually_atTop.mp (hB.eventually_lt_const he)
    refine ⟨(fun s => f s x) '' Ici (max T R), image_mem_map (Ici_mem_atTop _), ?_⟩
    rintro _ ⟨u, huh, rfl⟩ _ ⟨v, hvh, rfl⟩
    obtain ⟨hut, hur⟩ := max_le_iff.mp (mem_Ici.mp huh)
    obtain ⟨hvt, hvr⟩ := max_le_iff.mp (mem_Ici.mp hvh)
    rw [Real.dist_eq]
    rcases le_total u v with h|h
    · rw [abs_sub_comm]
      exact (hu x hut h).trans_lt (hr _ hur)
    exact (hu x hvt h).trans_lt (hr _ hvr)
  choose c hl using fun x => CompleteSpace.complete (hcauchy x)
  have hb : ∀ᶠ u in atTop, ∀ x, |f u x - c x| ≤ B u := by
    filter_upwards [eventually_ge_atTop T] with u htu x
    rw [abs_sub_comm]
    have hlim : Tendsto (fun s => f s x) atTop (𝓝 (c x)) := hl x
    exact le_of_tendsto (hlim.sub_const (f u x) |>.abs)
      ((eventually_ge_atTop u).mono fun v hv => hu x htu hv)
  have htend : TendstoUniformly f c atTop := by
    refine Metric.tendstoUniformly_iff.mpr fun ε he => ?_
    filter_upwards [hb, hB.eventually_lt_const he] with u hu hu' x
    rw [dist_comm, Real.dist_eq]
    exact (hu x).trans_lt hu'
  exact ⟨c, htend.continuous (Eventually.of_forall hf).frequently, δ, hd, C/δ, by positivity, hb⟩

end Decays

/-- Coefficients are in ascending order. A pole of order m
corresponds to indices strictly below m. -/
def poly (m : ℕ) (p : ℕ → U → ℝ) (s : ℝ) (x : U) :=
  ∑ j ∈ Finset.range m, p j x * s^j

variable [TopologicalSpace U]

/-- An expansion with a power saving, jointly uniform in the parameter. -/
def Expansion (m : ℕ) (f : ℝ → U → ℝ) : Prop :=
  ∃ p : ℕ → U → ℝ, (∀ j, Continuous (p j)) ∧
    Decays (fun s x => f s x - poly m p s x)

namespace Expansion

theorem of_decay (hf : Decays f) : Expansion m f :=
  ⟨fun _ _ => 0, fun _ => continuous_const, by simpa [poly]⟩

theorem congr (hf : Expansion m f) (he : ∀ s x, f s x = g s x) : Expansion m g :=
  (funext fun s => funext (he s) : f = g) ▸ hf

theorem add (hf : Expansion m f) (hg : Expansion m g) :
    Expansion m (fun s x => f s x + g s x) := by
  obtain ⟨p, hp, h⟩ := hf
  obtain ⟨q, hq, h'⟩ := hg
  refine ⟨fun j x => p j x + q j x, fun j => (hp j).add (hq j), (h.add h').mono ?_⟩
  filter_upwards with s x
  simp only [poly, add_mul, Finset.sum_add_distrib, add_sub_add_comm, le_refl]

theorem const_mul (hf : Expansion m f) (c : ℝ) :
    Expansion m (fun s x => c * f s x) := by
  obtain ⟨p, hp, h⟩ := hf
  refine ⟨fun j x => c*p j x, fun j => continuous_const.mul (hp j), (h.const_mul c).mono ?_⟩
  filter_upwards with s x
  simp only [poly, mul_sub, Finset.mul_sum, mul_assoc, le_refl]

theorem sub (hf : Expansion m f) (hg : Expansion m g) :
    Expansion m (fun s x => f s x - g s x) :=
  (hf.add (hg.const_mul (-1))).congr fun _ _ => by ring

theorem sum {I : Type*} {F : I → ℝ → U → ℝ} (S : Finset I)
    (h : ∀ i ∈ S, Expansion m (F i)) :
    Expansion m (fun s x => ∑ i ∈ S, F i s x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (of_decay (m := m) (U := U) Decays.zero)
  | @insert i S hi ih =>
    simp only [Finset.forall_mem_insert] at h
    exact (h.1.add (ih h.2)).congr fun _ _ => by rw [Finset.sum_insert hi]

theorem mono (hf : Expansion m f) (hl : m ≤ n) : Expansion n f := by
  obtain ⟨p, hp, h⟩ := hf
  refine ⟨fun j => if j < m then p j else 0, fun j => ?_, h.mono ?_⟩
  · dsimp only
    split
    · exact hp _
    exact continuous_const
  filter_upwards with s x
  have he : poly n (fun j => if j < m then p j else 0) s x = poly m p s x := by
    unfold poly
    rw [← Finset.sum_subset (Finset.range_mono hl) (fun j _ hj => by
      simp only [Finset.mem_range] at hj; simp [hj])]
    exact Finset.sum_congr rfl fun j hj => by simp [(Finset.mem_range.mp hj)]
  rw [he]

private def primitive (p : ℕ → U → ℝ) (c : U → ℝ) : ℕ → U → ℝ
  | 0 => c
  | j+1 => fun x => p j x / ((j:ℝ)+1)

omit [TopologicalSpace U] in
private theorem primitive_eq (p : ℕ → U → ℝ) (c : U → ℝ) (s : ℝ) (x : U) :
    poly (m + 1) (primitive p c) s x =
      (∑ j ∈ Finset.range m, p j x / ((j:ℝ)+1) * s^(j+1)) + c x := by
  simp only [poly, Finset.sum_range_succ', primitive, pow_zero, mul_one]

omit [TopologicalSpace U] in
private theorem primitive_deriv (p : ℕ → U → ℝ) (c : U → ℝ) (s : ℝ) (x : U) :
    HasDerivAt (fun t => poly (m + 1) (primitive p c) t x) (poly m p s x) s := by
  simp only [primitive_eq]
  apply HasDerivAt.add_const
  apply HasDerivAt.fun_sum
  intro j _
  convert (hasDerivAt_pow (j+1) s).const_mul (p j x/((j:ℝ)+1)) using 1
  simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
  field_simp

/-- The induction step. Integrating a polynomial remainder raises the
allowed pole order by one. The integration constant depends continuously
on the same parameter, with no bound on the size of its domain. -/
theorem integrate (hg : Expansion m g)
    (hd : ∀ s x, HasDerivAt (fun r => f r x) (g s x) s)
    (hf : ∀ s, Continuous (f s)) : Expansion (m + 1) f := by
  obtain ⟨p, hp, h⟩ := hg
  obtain ⟨c, hc, hc'⟩ := h.primitive (f := fun s x => f s x - poly (m + 1) (primitive p 0) s x)
    (fun s x => (hd s x).sub (primitive_deriv p 0 s x)) (by
      intro s
      simp only [primitive_eq, Pi.zero_apply, add_zero]
      exact (hf s).sub (continuous_finsetSum _ fun j _ =>
        ((hp j).div_const _).mul continuous_const))
  refine ⟨primitive p c, ?_, hc'.mono ?_⟩
  · rintro (_|j)
    · exact hc
    exact (hp j).div_const _
  filter_upwards with s x
  simp only [primitive_eq, Pi.zero_apply, add_zero, sub_add_eq_sub_sub, le_refl]

end Expansion

section Uniqueness

/-- Scalar approximation in log time. The error need only vanish
for the coefficients to be determined uniquely. -/
def Fits (m : ℕ) (F : ℝ → ℝ) (p : ℕ → ℝ) :=
  Tendsto (fun s => F s - ∑ j ∈ Finset.range m, p j * s^j) atTop (𝓝 0)

variable {F : ℝ → ℝ} {p q : ℕ → ℝ}

theorem Fits.leading (h : Fits (m + 1) F p) :
    Tendsto (fun s => F s / s^m) atTop (𝓝 (p m)) := by
  have hl : Tendsto (fun s : ℝ => (∑ j ∈ Finset.range m, p j * s^j) / s^m)
      atTop (𝓝 0) := by
    simp only [Finset.sum_div]
    rw [show (0:ℝ) = ∑ _ ∈ Finset.range m, (0:ℝ) by simp]
    apply tendsto_finsetSum
    intro j hj
    have hj' := Finset.mem_range.mp hj
    refine (tendsto_const_nhds (x := p j) |>.div_atTop
      (tendsto_pow_atTop (n := m-j) (by omega))).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with s hs
    rw [div_eq_div_iff (by positivity) (by positivity), mul_assoc, ← pow_add,
      Nat.add_sub_of_le hj'.le]
  have he : Tendsto (fun s => (F s - ∑ j ∈ Finset.range (m + 1), p j * s^j) / s^m)
      atTop (𝓝 0) := by
    by_cases hm : m = 0
    · simpa only [hm, pow_zero, div_one] using! h
    exact h.div_atTop (tendsto_pow_atTop hm)
  have ht := (he.add hl).add_const (p m)
  rw [add_zero, zero_add] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with s hs
  rw [Finset.sum_range_succ]
  field_simp
  ring

theorem Fits.unique (hp : Fits m F p) (hq : Fits m F q) : ∀ j < m, p j = q j := by
  induction m generalizing F with
  | zero => simp
  | succ m ih =>
    have hm := tendsto_nhds_unique hp.leading hq.leading
    intro j hj
    rcases (Nat.lt_succ_iff.mp hj).eq_or_lt with rfl|h
    · exact hm
    apply ih (F := fun s => F s - p m * s^m) _ _ _ h
    · simpa only [Fits, Finset.sum_range_succ, add_comm _ (p m * _), sub_add_eq_sub_sub] using hp
    · rw [hm]
      simpa only [Fits, Finset.sum_range_succ, add_comm _ (q m * _), sub_add_eq_sub_sub] using hq

/-- Canonical coefficients. Extracting them from each scalar curve
makes the result independent of the parameterization and bounds used
to prove the expansion. Only indices below m are used. -/
def coeff (m : ℕ) (F : ℝ → ℝ) : ℕ → ℝ := Classical.epsilon (Fits m F)

theorem Fits.coeff_eq (hp : Fits m F p) : ∀ j < m, coeff m F j = p j :=
  Fits.unique (Classical.epsilon_spec (show ∃ q, Fits m F q from ⟨p, hp⟩)) hp

end Uniqueness

theorem Expansion.canonical (h : Expansion m f) :
    let p j x := coeff m (fun s => f s x) j
    (∀ j < m, Continuous (p j)) ∧ Decays (fun s x => f s x - poly m p s x) := by
  intro p
  obtain ⟨q, hq, h⟩ := h
  have he (j) (hj : j < m) : p j = q j := by
    funext x
    have ht : Fits m (fun s => f s x) (fun k => q k x) := h.eval (fun _ => x)
    exact ht.coeff_eq _ hj
  refine ⟨fun j hj => (he j hj).symm ▸ hq j, h.mono ?_⟩
  filter_upwards with s x
  have hq' : poly m p s x = poly m q s x :=
    Finset.sum_congr rfl fun j hj => by rw [he j (Finset.mem_range.mp hj)]
  rw [hq']

end Rati.SLT.Phase.LogPolynomial

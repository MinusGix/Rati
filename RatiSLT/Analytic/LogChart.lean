/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.RadialSlice
import RatiSLT.Phase.LogPolynomial

/-!
# Uniform log polynomials on a resolution chart

The multiplicity counts the coordinates that can still contribute a
power of log time. Once an insertion vanishes on every primary face,
a threshold on the smallest primary coordinate gives a power saving.
Otherwise, taking a log derivative removes a primary coordinate. This
proves the expansion by induction, uniformly for bounded families of
insertions with linear variation toward each primary face. No mixed
derivative hypotheses are needed.
-/

noncomputable section
namespace Rati.SLT.Phase.Radial.Cube

open Filter Topology MeasureTheory Real Set SingularLearningTheory Function LogPolynomial

variable {d : ℕ} {k h : Fin d → ℕ} {b p lam M : ℝ}

/-- Increase the weight on every primary coordinate at once. -/
def boost (h : Fin d → ℕ) (S : Finset (Fin d)) (i : Fin d) :=
  h i + if i ∈ S then 1 else 0

theorem boost_weight (h : Fin d → ℕ) (S : Finset (Fin d)) (u : Fin d → ℝ) :
    monomialWeight (boost h S) u = monomialWeight h u * ∏ i ∈ S, u i := by
  have hj (i : Fin d) : u i ^ (if i ∈ S then 1 else (0:ℕ)) = if i ∈ S then u i else 1 := by
    split <;> simp
  simp only [monomialWeight, boost, rpow_natCast, pow_add, Finset.prod_mul_distrib, hj,
    ← Finset.prod_filter]
  simp

variable (k h) (hk : ∃ i, 0 < k i)

theorem boost_strict : monomialRlct k h hk <
    monomialRlct k (boost h (criticalCoords k h hk)) hk := by
  apply (Finset.lt_inf'_iff _).mpr
  intro j hj
  have hkj := (Finset.mem_filter.mp hj).2
  have hle : monomialRlct k h hk ≤ ((h j:ℝ)+1)/(2*k j) :=
    Finset.inf'_le (fun i => ((h i:ℝ)+1)/(2*k i)) hj
  by_cases he : ((h j:ℝ)+1)/(2*k j) = monomialRlct k h hk
  · have hm : j ∈ criticalCoords k h hk := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkj, he⟩
    refine hle.trans_lt (div_lt_div_of_pos_right ?_ (by positivity))
    simp [boost, hm]
  have hm : j ∉ criticalCoords k h hk := fun h' => he (Finset.mem_filter.mp h').2.2
  simpa [boost, hm] using hle.lt_of_ne (Ne.symm he)

variable {U : Type*}

/-- Below its own threshold the whole chart is exponentially small
in log time, for arbitrary nonnegative insertion powers. -/
theorem below (hb : 0 < b) (hp : 0 ≤ p) (hl : lam < monomialRlct k h hk) :
    Decays (fun s (_ : U) => curve k h b lam p 1 s) := by
  let L := monomialRlct k h hk
  let r := monomialMultiplicity k h hk - 1
  let δ := (L-lam)/2
  have hd : 0 < δ := half_pos (sub_pos.mpr hl)
  obtain ⟨c, hc⟩ := convergence k h hk hb (a := 1) continuousOn_const hp
  have ht := (hc.comp tendsto_exp_atTop).mul
    (isLittleO_pow_exp_pos_mul_atTop r hd).tendsto_div_nhds_zero
  rw [mul_zero] at ht
  have he : Tendsto (fun s => curve k h b lam p 1 s * exp (δ*s)) atTop (𝓝 0) := by
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with s hs
    simp only [comp_apply, log_exp, ← exp_mul, curve]
    change exp (s*(L+p)) / s^r * _ * (s^r / exp (δ*s)) = _
    have h : exp (s*(L+p)) = exp ((lam+p)*s) * exp (δ*s) * exp (δ*s) := by
      rw [← exp_add, ← exp_add]
      congr 1
      unfold δ
      ring
    rw [h]
    field_simp
  refine ⟨δ, hd, 1, zero_le_one, ?_⟩
  filter_upwards [he.abs.eventually_le_const (by norm_num : |(0:ℝ)| < 1)] with s hs x
  rw [abs_mul, abs_of_pos (exp_pos _)] at hs
  rw [exp_neg, ← div_eq_mul_inv]
  exact (le_div_iff₀ (exp_pos _)).mpr hs

/-- Bound the mark by a uniform constant times either an exponentially
small number or the product of the primary coordinates. -/
private theorem split {S : Finset (Fin d)} {u : Fin d → ℝ} (hu : u ∈ cube d b)
    {y : ℝ} (hm : 0 ≤ M) (hy : |y| ≤ M) (ha : ∀ i ∈ S, |y| ≤ M * u i) (r : ℝ) :
    |y| ≤ M * (exp (-r) + exp (S.card*r) * ∏ i ∈ S, u i) := by
  have hn (i) : 0 ≤ u i := hu.1 i
  by_cases h : ∃ i ∈ S, u i ≤ exp (-r)
  · obtain ⟨i, hi, h'⟩ := h
    apply (ha i hi).trans
    exact mul_le_mul_of_nonneg_left (h'.trans (le_add_of_nonneg_right
      (mul_nonneg (exp_pos _).le (Finset.prod_nonneg fun i _ => hn i)))) hm
  push Not at h
  refine hy.trans (le_mul_of_one_le_right hm ?_)
  apply le_add_of_nonneg_of_le (exp_pos _).le
  have he := Finset.prod_le_prod₀ (s := S) (fun _ _ => (exp_pos (-r)).le)
    (fun i hi => (h i hi).le)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (exp_pos _).le)
  rw [Finset.prod_const, ← exp_nat_mul, ← exp_add, mul_neg, add_neg_cancel, exp_zero]

/-- The parameter may range over an arbitrary first-countable space.
Variation is needed only in the direction of a single face at a time. -/
structure Family [TopologicalSpace U] (b M : ℝ) (S : Finset (Fin d))
    (a : U → (Fin d → ℝ) → ℝ) : Prop where
  nonneg : 0 ≤ M
  mark : ∀ x, ContinuousOn (a x) (cube d b)
  parameter : ∀ u ∈ cube d b, Continuous (fun x => a x u)
  norm : ∀ x, ∀ u ∈ cube d b, |a x u| ≤ M
  variation : ∀ x, ∀ u ∈ cube d b, ∀ i ∈ S, |a x u - a x (update u i 0)| ≤ M * u i

variable [TopologicalSpace U] {k h hk}
  {a : U → (Fin d → ℝ) → ℝ} {S : Finset (Fin d)}

/-- A face already removed from the induction. -/
def Vanishes (b : ℝ) (a : U → (Fin d → ℝ) → ℝ) (i : Fin d) :=
  ∀ x, ∀ u ∈ cube d b, u i = 0 → a x u = 0

private theorem by_constant (k h : Fin d → ℕ) (hp : 0 ≤ p)
    (ha : Family b M S a) (lam s : ℝ) (x : U) :
    |curve k h b lam p (a x) s| ≤ |M * curve k h b lam p 1 s| := by
  unfold curve kernel
  rw [abs_mul, abs_of_pos (exp_pos _)]
  apply le_trans _ (le_abs_self _)
  rw [mul_left_comm M]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  rw [← integral_const_mul]
  refine (abs_integral_le_integral_abs ..).trans ?_
  have hd := (density_continuous k h hp (exp s)).continuousOn (s := cube d b)
  refine integral_mono_ae ((hd.mul (ha.mark x)).integrableOn_compact isCompact_Icc).abs
    ((hd.mul (continuousOn_const (c := (1:ℝ)))).integrableOn_compact
      isCompact_Icc |>.const_mul M) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
  change |density k h p (exp s) u * a x u| ≤ M * (density k h p (exp s) u * 1)
  have hn := density_nonneg k h hu p (exp s)
  rw [abs_mul, abs_of_nonneg hn, mul_one, mul_comm M]
  exact mul_le_mul_of_nonneg_left (ha.norm x u hu) hn

private theorem by_product (k h : Fin d → ℕ) (hb : 0 < b) (hp : 0 ≤ p)
    (ha : Family b M S a) (hv : ∀ i ∈ S, Vanishes b a i)
    (lam s δ : ℝ) (x : U) :
    |curve k h b lam p (a x) s| ≤ |M * (curve k h b (lam-δ) p 1 s +
      curve k (boost h S) b (lam + S.card*δ) p 1 s)| := by
  let D h := density k h p (exp s)
  let E (r : ℝ) := exp ((r+p)*s)
  have hh (l) : IntegrableOn (D l) (cube d b) :=
    (density_continuous k l hp (exp s)).continuousOn.integrableOn_compact isCompact_Icc
  have hf : IntegrableOn (fun u => D h u * a x u) (cube d b) :=
    ((density_continuous k h hp (exp s)).continuousOn.mul (ha.mark x)).integrableOn_compact
      isCompact_Icc
  have hi := ((hh h).const_mul (E (lam-δ))).fun_add
    ((hh (boost h S)).const_mul (E (lam+S.card*δ)))
  have he : ∀ l r, curve k l b r p 1 s = ∫ u in cube d b, E r * D l u := by
    intro l r
    simp only [curve, kernel, Pi.one_apply, mul_one, integral_const_mul, D, E, density]
  rw [he, he, ← integral_add ((hh h).const_mul (E (lam-δ)))
    ((hh (boost h S)).const_mul (E (lam+S.card*δ))), ← integral_const_mul]
  apply le_trans _ (le_abs_self _)
  change |E lam * ∫ u in cube d b, D h u * a x u| ≤ _
  rw [← integral_const_mul]
  refine (abs_integral_le_integral_abs ..).trans
    (integral_mono_ae (hf.const_mul (E lam)).abs (hi.const_mul M) ?_)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
  have hm (i) (h : i ∈ S) : |a x u| ≤ M * u i := by
    have hh := ha.variation x u hu i h
    rw [hv i h x _ (freeze_mem hb i hu) (by simp), sub_zero] at hh
    exact hh
  have hd : 0 ≤ D h u := density_nonneg k h hu p _
  have he' : 0 ≤ E lam := (exp_pos _).le
  rw [abs_mul, abs_mul, abs_of_nonneg he', abs_of_nonneg hd]
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (split hu ha.nonneg (ha.norm x u hu) hm (δ*s)) hd) he') ?_
  have he₁ : E (lam-δ) = E lam * exp (-(δ*s)) := by
    unfold E
    rw [← exp_add]
    congr 1
    ring
  have he₂ : E (lam+S.card*δ) = E lam * exp (S.card*(δ*s)) := by
    unfold E
    rw [← exp_add]
    congr 1
    ring
  have hD : D (boost h S) u = D h u * ∏ i ∈ S, u i := by
    unfold D density
    rw [boost_weight, ← mul_assoc _ (monomialWeight h u)]
  rw [he₁, he₂, hD]
  exact le_of_eq (by ring)

variable (k h hk)

/-- Vanishing on every primary face removes the entire pole,
uniformly, including all the lower powers of log time. -/
theorem decay (hb : 0 < b) (hp : 0 ≤ p)
    (ha : Family b M (criticalCoords k h hk) a)
    (hv : ∀ i ∈ criticalCoords k h hk, Vanishes b a i) :
    Decays (fun s x => curve k h b (monomialRlct k h hk) p (a x) s) := by
  let S := criticalCoords k h hk
  let L := monomialRlct k h hk
  let H := monomialRlct k (boost h S) hk
  have hh : L < H := boost_strict k h hk
  let δ := (H-L)/(S.card+1:ℝ)
  have hd : 0 < δ := div_pos (sub_pos.mpr hh) (by positivity)
  have he : L + S.card * δ < H := by
    have h : δ * (S.card+1:ℝ) = H-L := div_mul_cancel₀ _ (by positivity)
    linarith
  have h₁ := below (U := U) k h hk hb hp (show L-δ < L from sub_lt_self _ hd)
  have h₂ := below (U := U) k (boost h S) hk hb hp he
  exact ((h₁.add h₂).const_mul M).mono (Eventually.of_forall fun s x =>
    by_product k h hb hp ha hv L s δ x)

namespace Family

theorem difference {N : ℝ} {c : U → (Fin d → ℝ) → ℝ}
    (ha : Family b M S a) (hc : Family b N S c) :
    Family b (M+N) S (fun x u => a x u - c x u) where
  nonneg := add_nonneg ha.nonneg hc.nonneg
  mark x := (ha.mark x).sub (hc.mark x)
  parameter u hu := (ha.parameter u hu).sub (hc.parameter u hu)
  norm x u hu := (abs_sub _ _).trans (add_le_add (ha.norm x u hu) (hc.norm x u hu))
  variation x u hu i hi := by
    rw [sub_sub_sub_comm, add_mul]
    exact (abs_sub _ _).trans (add_le_add (ha.variation x u hu i hi) (hc.variation x u hu i hi))

theorem freeze (ha : Family b M S a) (hb : 0 < b) (i : Fin d) :
    Family b M S (fun x u => a x (update u i 0)) where
  nonneg := ha.nonneg
  mark x := (ha.mark x).comp (f := fun u => update u i 0) (by fun_prop)
    fun _ hu => freeze_mem hb i hu
  parameter _ hu := ha.parameter _ (freeze_mem hb i hu)
  norm x _ hu := ha.norm x _ (freeze_mem hb i hu)
  variation x u hu j hj := by
    by_cases he : j = i
    · subst j
      rw [update_idem, sub_self, abs_zero]
      exact mul_nonneg ha.nonneg (hu.1 i)
    rw [update_comm he]
    simpa only [update_of_ne he] using ha.variation x _ (freeze_mem hb i hu) j hj

theorem cutoff (ha : Family b M S a) (hb : 0 < b) (i : Fin d) :
    Family b (M+M/b) S (fun x => edge b i (a x)) where
  nonneg := add_nonneg ha.nonneg (div_nonneg ha.nonneg hb.le)
  mark x := by
    have h : Continuous fun u : Fin d → ℝ => u i/b := by fun_prop
    exact h.continuousOn.mul ((ha.freeze hb i).mark x)
  parameter _ hu := continuous_const.mul ((ha.freeze hb i).parameter _ hu)
  norm x u hu := by
    rw [edge, abs_mul, abs_of_nonneg (div_nonneg (hu.1 i) hb.le)]
    exact (mul_le_of_le_one_left (abs_nonneg _) ((div_le_one hb).mpr (hu.2 i))).trans
      ((ha.norm x _ (freeze_mem hb i hu)).trans (le_add_of_nonneg_right
        (div_nonneg ha.nonneg hb.le)))
  variation x u hu j hj := by
    have hi : 0 ≤ u i/b := div_nonneg (hu.1 i) hb.le
    rw [edge, edge, add_mul]
    by_cases he : j = i
    · subst j
      rw [update_self, zero_div, zero_mul, sub_zero, abs_mul, abs_of_nonneg hi]
      refine le_add_of_nonneg_of_le (mul_nonneg ha.nonneg (hu.1 i))
        ((mul_le_mul_of_nonneg_left (ha.norm x _ (freeze_mem hb i hu)) hi).trans_eq ?_)
      ring
    rw [update_of_ne (Ne.symm he), ← mul_sub, abs_mul, abs_of_nonneg hi]
    exact le_add_of_le_of_nonneg ((mul_le_of_le_one_left (abs_nonneg _)
      ((div_le_one hb).mpr (hu.2 i))).trans ((ha.freeze hb i).variation x u hu j hj))
        (mul_nonneg (div_nonneg ha.nonneg hb.le) (hu.1 j))

theorem drop (ha : Family b M S a) (hb : 0 < b) (i : Fin d) :
    Family b (M+(M+(M+M/b))) S (fun x => remainder b i (a x)) := by
  convert ha.difference ((ha.freeze hb i).difference (ha.cutoff hb i)) using 1
  funext x u
  simp only [remainder]
  ring

end Family

omit [TopologicalSpace U] in
theorem preserve (hb : 0 < b) {i j : Fin d} (hv : j = i ∨ Vanishes b a j) :
    Vanishes b (fun x => edge b i (a x)) j ∧ Vanishes b (fun x => remainder b i (a x)) j := by
  rcases hv with rfl|h
  · constructor <;> intro x u hu hz <;>
      have he : update u j 0 = u := by rw [← hz, update_eq_self]
    all_goals simp [remainder, edge, he, hz]
  have he (x) (u) (hu : u ∈ cube d b) (hz : u j = 0) :
      a x (update u i 0) = 0 := by
    apply h _ _ (freeze_mem hb i hu)
    by_cases hh : j = i
    · simp [hh]
    simpa [hh] using hz
  constructor <;> intro x u hu hz <;>
    simp [remainder, edge, h x u hu hz, he x u hu hz]

variable [FirstCountableTopology U]

/-- An insertion vanishing on any subset of the primary faces
admits a polynomial of degree strictly below the number of remaining
faces. The empty case gives a power saving. -/
theorem partial_expansion (hb : 0 < b) (hp : 0 ≤ p)
    (ha : Family b M (criticalCoords k h hk) a)
    (T : Finset (Fin d)) (ht : T ⊆ criticalCoords k h hk)
    (hv : ∀ i ∈ criticalCoords k h hk, i ∉ T → Vanishes b a i) :
    Expansion T.card (fun s x => curve k h b (monomialRlct k h hk) p (a x) s) := by
  induction T using Finset.induction_on generalizing M p a with
  | empty =>
    exact Expansion.of_decay (decay k h hk hb hp ha (fun i hi => hv i hi (Finset.notMem_empty _)))
  | @insert i T hi ih =>
    have hu : T ⊆ criticalCoords k h hk := (Finset.subset_insert _ _).trans ht
    have hm := (Finset.mem_filter.mp (ht (Finset.mem_insert_self i T))).2
    have hv' (j) (hj : j ∈ criticalCoords k h hk) (hne : j ∉ T) :=
      preserve (a := a) (i := i) (j := j) hb (or_iff_not_imp_left.mpr fun h =>
        hv j hj (by simp [h, hne]))
    have h₁ := ih hp (ha.drop hb i) hu (fun j hj hn => (hv' j hj hn).2)
    have h₂ := ih (show 0 ≤ p+1 by positivity) (ha.drop hb i) hu
      (fun j hj hn => (hv' j hj hn).2)
    have h₃ := ih hp (ha.cutoff hb i) hu (fun j hj hn => (hv' j hj hn).1)
    rw [Finset.card_insert_of_notMem hi]
    exact (((h₁.const_mul (monomialRlct k h hk+p)).sub h₂).add
        (h₃.const_mul (1/(2*k i)))).integrate
      (fun s x => curve_deriv k h hb hp (ha.mark x) hm.1 hm.2 s)
      (curve_continuous k h ha.mark ha.parameter ha.norm hp _)

/-- A complete signed expansion, expressed at the common scale of
any dominating pair of global invariants. Strictly subleading RLCTs
contribute zero to every coefficient. -/
theorem expansion (hb : 0 < b) (hp : 0 ≤ p)
    (ha : Family b M (criticalCoords k h hk) a) {m : ℕ}
    (hl : lam ≤ monomialRlct k h hk)
    (hm : monomialRlct k h hk = lam → monomialMultiplicity k h hk ≤ m) :
    Expansion m (fun s x => curve k h b lam p (a x) s) := by
  rcases hl.eq_or_lt with rfl|hl
  · exact (partial_expansion k h hk hb hp ha _ (Finset.Subset.refl _)
      (fun _ hi hn => (hn hi).elim)).mono (hm rfl)
  exact Expansion.of_decay (((below (U := U) k h hk hb hp hl).const_mul M).mono
    (Eventually.of_forall fun s x => by_constant k h hp ha _ s x))

end Rati.SLT.Phase.Radial.Cube

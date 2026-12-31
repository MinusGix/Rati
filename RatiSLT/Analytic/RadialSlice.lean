/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.Multiplicity

/-!
# Removing a primary coordinate from the log derivative

A signed insertion on a monomial chart need only be continuous here.
Freeze the insertion at uᵢ = 0, multiply it by 1 - uᵢ/b and integrate
by parts in that coordinate alone. The differentiated integral then
uses insertions vanishing on uᵢ = 0. Vanishing on other faces is
preserved. This permits iteration even when no mixed derivative of the
insertion is available.
-/

noncomputable section
namespace Rati.SLT.Phase.Radial.Cube

open Filter Topology MeasureTheory Real Set SingularLearningTheory Function

variable {d : ℕ} {b p M : ℝ}

private theorem slice (b : ℝ) (i : Fin (d + 1))
    {f : (Fin (d + 1) → ℝ) → ℝ} (hf : IntegrableOn f (cube (d + 1) b)) :
    ∫ u in cube (d + 1) b, f u =
      ∫ y in cube d b, ∫ x in Icc (0:ℝ) b, f (i.insertNth x y) := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) i).symm
  have hm : MeasurePreserving e :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) i).symm _
  have hbox : e ⁻¹' cube (d + 1) b = Icc 0 b ×ˢ cube d b :=
    ((Fin.insertNthOrderIso (fun _ => ℝ) i).preimage_Icc _ _).trans (Icc_prod_eq _ _)
  have hi : Integrable (f ∘ e) (((volume : Measure ℝ).restrict (Icc 0 b)).prod
      ((volume : Measure (Fin d → ℝ)).restrict (cube d b))) := by
    rw [Measure.prod_restrict, ← hbox]
    exact (hm.integrableOn_comp_preimage e.measurableEmbedding).2 hf
  rw [← hm.map_eq, setIntegral_map_equiv, hbox, Measure.volume_eq_prod, ← Measure.prod_restrict]
  exact integral_prod_symm (fun z => f (e z)) hi

/-- Integrate the derivative of
x^(a+1) (1-x/b) exp(-t x^e) / e. The extra cutoff removes
the outer boundary without differentiating the amplitude. -/
private theorem radial_ibp (hb : 0 < b) {a e : ℝ} (ha : 0 ≤ a) (he : 0 < e) (t : ℝ) :
    ∫ x in Icc (0:ℝ) b, x^a * exp (-(t * x^e)) *
      ((1-x/b)*((a+1)/e - t*x^e) - x/b/e) = 0 := by
  let F x := x^(a+1) * (1-x/b) * exp (-(t * x^e)) / e
  let G x := x^a * exp (-(t * x^e)) * ((1-x/b)*((a+1)/e - t*x^e) - x/b/e)
  have h₁ := continuous_rpow_const (by positivity : 0 ≤ a+1)
  have h₂ := continuous_rpow_const he.le
  have h₃ := continuous_rpow_const ha
  have hf : Continuous F := by unfold F; fun_prop
  have hg : Continuous G := by unfold G; fun_prop
  have hd (x) (hx : x ∈ Ioo (0:ℝ) b) : HasDerivAt F (G x) x := by
    have hx' := hx.1.ne'
    have hd₁ := hasDerivAt_rpow_const (p := a+1) (Or.inl hx')
    have hd₂ := (((hasDerivAt_rpow_const (p := e) (Or.inl hx')).const_mul t).neg.exp)
    convert ((hd₁.fun_mul (((hasDerivAt_id' x).div_const b).const_sub 1)).fun_mul hd₂).div_const e
      using 1
    simp only [G, Pi.neg_apply, rpow_add_one hx', add_sub_cancel_right, rpow_sub_one hx']
    field_simp
    ring
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hb.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb.le hf.continuousOn hd
      (hg.intervalIntegrable _ _)]
  simp [F, hb.ne', zero_rpow (by positivity : a+1 ≠ 0)]

variable (k h : Fin d → ℕ)

/-- The density in the unnormalized insertion, excluding its mark. -/
def density (p t : ℝ) (u : Fin d → ℝ) :=
  normalCrossing k u ^ p * exp (-(t * normalCrossing k u)) * monomialWeight h u

theorem potential_continuous : Continuous (normalCrossing k) := by
  unfold normalCrossing
  fun_prop

theorem density_continuous (hp : 0 ≤ p) (t : ℝ) : Continuous (density k h p t) := by
  have hc : Continuous (monomialWeight h) := by
    unfold monomialWeight
    simp only [rpow_natCast]
    fun_prop
  have hK := potential_continuous k
  exact (((continuous_rpow_const hp).comp hK).mul
    (continuous_exp.comp (continuous_const.mul hK).neg)).mul hc

theorem potential_nonneg (u : Fin d → ℝ) : 0 ≤ normalCrossing k u :=
  Finset.prod_nonneg fun j _ => by rw [pow_mul]; positivity

theorem density_nonneg {u : Fin d → ℝ} (hu : u ∈ cube d b) (p t : ℝ) :
    0 ≤ density k h p t u :=
  mul_nonneg (mul_nonneg (rpow_nonneg (potential_nonneg k _) _) (exp_pos _).le)
    (Finset.prod_nonneg fun j _ => rpow_nonneg (hu.1 j) _)

theorem density_succ (hp : 0 ≤ p) (t : ℝ) (u : Fin d → ℝ) :
    density k h (p+1) t u = normalCrossing k u * density k h p t u := by
  rw [density, rpow_add_of_nonneg (potential_nonneg k u) hp zero_le_one, rpow_one, density]
  ring

/-- Freezing at a face does not move a point outside its chart. -/
theorem freeze_mem (hb : 0 < b) (i : Fin d) {u} (hu : u ∈ cube d b) :
    update u i 0 ∈ cube d b := by
  constructor <;> intro j <;> by_cases he : j = i
  · subst j; simp
  · simpa [he] using hu.1 j
  · subst j; simpa using hb.le
  · simpa [he] using hu.2 j

private theorem flux (hb : 0 < b) (hp : 0 ≤ p) (t : ℝ)
    (i : Fin d) (hi : 0 < k i) {a : (Fin d → ℝ) → ℝ} (ha : ContinuousOn a (cube d b)) :
    ∫ u in cube d b, density k h p t u * a (update u i 0) *
      ((1-u i/b)*(((h i : ℝ) + 1) / (2 * k i)+p - t*normalCrossing k u) -
        u i/b/(2*k i)) = 0 := by
  have h₀ : ContinuousOn (fun u => a (update u i 0)) (cube d b) := by
    exact ha.comp (f := fun u => update u i 0) (by fun_prop) fun _ hu => freeze_mem hb i hu
  cases d with
  | zero => exact Fin.elim0 i
  | succ n =>
  have hi' : (0:ℝ) < 2*k i := by positivity
  have hk := potential_continuous k
  rw [slice b i (by
    apply ContinuousOn.integrableOn_compact isCompact_Icc
    apply ((density_continuous k h hp t).continuousOn.mul h₀).mul
    fun_prop)]
  refine setIntegral_eq_zero_of_forall_eq_zero fun y _ => ?_
  let K := normalCrossing (k ∘ i.succAbove) y
  let H := monomialWeight (h ∘ i.succAbove) y
  let A := ((h i:ℝ) + (2*k i)*p)
  have hA : 0 ≤ A := by unfold A; positivity
  have hK : 0 ≤ K := potential_nonneg _ _
  have hr (x : ℝ) : normalCrossing k (i.insertNth x y) = x^(2*(k i:ℝ)) * K := by
    unfold normalCrossing K
    rw [Fin.prod_univ_succAbove _ i, show (2:ℝ)*k i = ↑(2*k i:ℕ) by simp, rpow_natCast]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, comp_apply, normalCrossing]
  have hv (x : ℝ) : monomialWeight h (i.insertNth x y) = x^(h i : ℝ) * H := by
    unfold monomialWeight H
    rw [Fin.prod_univ_succAbove _ i]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, comp_apply, monomialWeight]
  have hc : (A+1)/(2*k i) = ((h i : ℝ) + 1) / (2 * k i) + p := by
    unfold A
    field_simp
    ring
  have he := congrArg (fun r => r * (K^p * H * a (i.insertNth 0 y))) (radial_ibp hb hA hi' (t*K))
  rw [zero_mul, ← integral_mul_const] at he
  refine Eq.trans ?_ he
  apply setIntegral_congr_fun measurableSet_Icc
  intro x hx
  have he' : x^A = x^(h i:ℝ) * (x^(2*(k i:ℝ)))^p := by
    rw [← rpow_mul hx.1, ← rpow_add_of_nonneg hx.1 (Nat.cast_nonneg _) (by positivity)]
  dsimp only
  rw [density, hr, hv, Fin.update_insertNth, Fin.insertNth_apply_same,
    mul_rpow (rpow_nonneg hx.1 _) hK, he', hc,
    show t*K*x^(2*(k i:ℝ)) = t * (x^(2*(k i:ℝ)) * K) by ring]
  ring

/-- The part from differentiating the cutoff. -/
def edge (b : ℝ) (i : Fin d) (a : (Fin d → ℝ) → ℝ) (u : Fin d → ℝ) :=
  u i / b * a (update u i 0)

/-- The original insertion with its truncated face value removed. -/
def remainder (b : ℝ) (i : Fin d) (a : (Fin d → ℝ) → ℝ) (u : Fin d → ℝ) :=
  a u - a (update u i 0) + edge b i a u

/-- Log-time radial integral with only its exponential decay removed. -/
def curve (b lam p : ℝ) (a : (Fin d → ℝ) → ℝ) (s : ℝ) :=
  exp ((lam+p)*s) * kernel k h b p (exp s) a

private def current (lam p : ℝ) (a : (Fin d → ℝ) → ℝ) (s : ℝ) (u : Fin d → ℝ) :=
  exp ((lam+p)*s) * density k h p (exp s) u * a u

private theorem current_integrable {a : (Fin d → ℝ) → ℝ} (ha : ContinuousOn a (cube d b))
    (hp : 0 ≤ p) (lam s : ℝ) : IntegrableOn (current k h lam p a s) (cube d b) :=
  ((continuousOn_const.mul (density_continuous k h hp (exp s)).continuousOn).mul
    ha).integrableOn_compact isCompact_Icc

private theorem curve_eq (b lam p : ℝ) (a : (Fin d → ℝ) → ℝ) (s : ℝ) :
    curve k h b lam p a s = ∫ u in cube d b, current k h lam p a s u := by
  simp only [curve, kernel, current, mul_assoc, integral_const_mul, density]

private theorem deriv {a : (Fin d → ℝ) → ℝ} (ha : ContinuousOn a (cube d b))
    (hp : 0 ≤ p) (lam s : ℝ) : HasDerivAt (curve k h b lam p a)
      (∫ u in cube d b, current k h lam p a s u *
        (lam + p - exp s * normalCrossing k u)) s := by
  let G (s : ℝ) u := current k h lam p a s u * (lam + p - exp s * normalCrossing k u)
  let S := Icc (s-1) (s+1)
  have hs : S ∈ 𝓝 s := Icc_mem_nhds (by linarith) (by linarith)
  have hc : ContinuousOn (fun z : ℝ × (Fin d → ℝ) => G z.1 z.2) (S ×ˢ cube d b) := by
    have ha' := ha.comp (continuous_snd.continuousOn (s := S ×ˢ cube d b))
      mapsTo_snd_prod
    have hk := potential_continuous k
    have hh : Continuous (monomialWeight h) := by
      unfold monomialWeight
      simp only [rpow_natCast]
      fun_prop
    have hk' := (continuous_rpow_const hp).comp hk
    have hL : Continuous fun z : ℝ × (Fin d → ℝ) =>
        exp ((lam+p)*z.1) * density k h p (exp z.1) z.2 := by
      unfold density
      exact (continuous_exp.comp (continuous_const.mul continuous_fst)).mul
        (((hk'.comp continuous_snd).mul (continuous_exp.comp
          ((continuous_exp.comp continuous_fst).mul (hk.comp continuous_snd)).neg)).mul
            (hh.comp continuous_snd))
    exact (hL.continuousOn.mul ha').mul
      (continuous_const.sub ((continuous_exp.comp continuous_fst).mul
        (hk.comp continuous_snd))).continuousOn
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hc
  have hg : ContinuousOn (G s) (cube d b) := by
    exact hc.comp (f := fun u => (s, u)) (by fun_prop)
      fun _ hu => ⟨mem_of_mem_nhds hs, hu⟩
  rw [show curve k h b lam p a = _ from funext (curve_eq k h b lam p a)]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := current k h lam p a) (F' := G) (bound := fun _ => C) hs
    (Eventually.of_forall fun r => (current_integrable k h ha hp lam r).aestronglyMeasurable)
    (current_integrable k h ha hp lam s) (hg.aestronglyMeasurable measurableSet_Icc)
    ?_ (integrableOn_const isCompact_Icc.measure_lt_top.ne) ?_).2
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu r hr
    exact hC (r, u) ⟨hr, hu⟩
  refine Eventually.of_forall fun u r _ => ?_
  have h₁ := ((hasDerivAt_id' r).const_mul (lam+p)).exp
  have h₂ := (((hasDerivAt_exp r).mul_const (normalCrossing k u)).neg.exp)
  convert (h₁.fun_mul ((h₂.const_mul (normalCrossing k u ^ p)).mul_const
    (monomialWeight h u))).mul_const (a u) using 1
  · simp only [current, density, Pi.neg_apply]
  simp only [G, current, density, Pi.neg_apply]
  ring

/-- The log derivative at a primary coordinate is a linear combination
of radial integrals with one more vanishing face. The mark itself
is never differentiated. -/
theorem curve_deriv (hb : 0 < b) (hp : 0 ≤ p)
    {a : (Fin d → ℝ) → ℝ} (ha : ContinuousOn a (cube d b))
    {i : Fin d} (hi : 0 < k i) {lam : ℝ} (hl : ((h i : ℝ) + 1) / (2 * k i) = lam) (s : ℝ) :
    HasDerivAt (curve k h b lam p a)
      ((lam+p) * curve k h b lam p (remainder b i a) s -
        curve k h b lam (p+1) (remainder b i a) s +
        (1/(2*k i)) * curve k h b lam p (edge b i a) s) s := by
  have h₀ : ContinuousOn (fun u => a (update u i 0)) (cube d b) :=
    ha.comp (f := fun u => update u i 0) (by fun_prop) fun _ hu => freeze_mem hb i hu
  have hdiv : Continuous fun u : Fin d → ℝ => u i / b := by fun_prop
  have he : ContinuousOn (edge b i a) (cube d b) := hdiv.continuousOn.mul h₀
  have hr : ContinuousOn (remainder b i a) (cube d b) := (ha.sub h₀).add he
  have h₁ := (current_integrable k h hr hp lam s).const_mul (lam+p)
  have h₂ := current_integrable k h hr (show 0 ≤ p+1 by positivity) lam s
  have h₃ := (current_integrable k h he hp lam s).const_mul (1/(2*k i))
  have hf := flux k h hb hp (exp s) i hi ha
  rw [hl] at hf
  have hK := potential_continuous k
  refine (deriv k h ha hp lam s).congr_deriv ?_
  symm
  rw [curve_eq, curve_eq, curve_eq, ← integral_const_mul, ← integral_const_mul,
    ← integral_sub h₁ h₂, ← integral_add (h₁.sub' h₂) h₃]
  refine Eq.trans (add_zero _).symm ?_
  conv_lhs =>
    rhs
    rw [← mul_zero (exp ((lam+p)*s)), ← hf, ← integral_const_mul]
  refine Eq.trans (integral_add ((h₁.sub' h₂).fun_add h₃) ?_).symm ?_
  · have hw : Continuous fun u : Fin d → ℝ =>
        (1-u i/b)*(lam+p - exp s*normalCrossing k u) - u i/b/(2*k i) := by fun_prop
    have hd := density_continuous k h hp (exp s)
    exact (continuousOn_const.mul ((hd.continuousOn.mul h₀).mul
      hw.continuousOn)).integrableOn_compact isCompact_Icc
  apply setIntegral_congr_fun measurableSet_Icc
  intro u _
  simp only [current, remainder, edge, density_succ k h hp,
    show (lam+(p+1))*s = (lam+p)*s + s by ring, exp_add]
  ring

/-- Continuity in a parameter from a uniform bound on the mark,
independent of any quantitative variation estimate. -/
theorem curve_continuous {U : Type*} [TopologicalSpace U] [FirstCountableTopology U]
    {a : U → (Fin d → ℝ) → ℝ} (ha : ∀ x, ContinuousOn (a x) (cube d b))
    (hc : ∀ u ∈ cube d b, Continuous (fun x => a x u))
    (hm : ∀ x, ∀ u ∈ cube d b, |a x u| ≤ M)
    (hp : 0 ≤ p) (lam s : ℝ) : Continuous fun x => curve k h b lam p (a x) s := by
  simp only [curve_eq]
  have hint := current_integrable k h (b := b) (a := fun _ => M) continuousOn_const hp lam s
  refine continuous_of_dominated (μ := volume.restrict (cube d b))
    (F := fun x => current k h lam p (a x) s)
    (fun x => (current_integrable k h (ha x) hp lam s).aestronglyMeasurable) ?_ hint ?_
  · intro x
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    have hn := mul_nonneg (exp_pos ((lam+p)*s)).le (density_nonneg k h hu p (exp s))
    simp only [current, norm_eq_abs, abs_mul, abs_of_nonneg (exp_pos _).le,
      abs_of_nonneg (density_nonneg k h hu p (exp s))]
    exact mul_le_mul_of_nonneg_left (hm x u hu) hn
  filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
  exact continuous_const.mul (hc u hu)

end Rati.SLT.Phase.Radial.Cube

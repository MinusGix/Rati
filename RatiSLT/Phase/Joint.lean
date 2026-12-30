/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Phase.Fluctuations
import SLT.EmpiricalProcess.Defs

/-!
# Joint fluctuations of competing basins

A Gaussian limit for one likelihood ratio does not determine a multiple
comparison. Embed the finite family of reference contrasts in one linear
analytic family and evaluate Watanabe's empirical process at the coordinate
vectors. All correlations are then fixed by the common data law.

The reference index is a centering convention. Only the contrasts with
that index need second moments. On the square-root scale the global
free energy relative to an optimal basin sees a maximum of correlated
Gaussian coordinates. Group log odds converge on that scale to a
difference of maxima, even for overlapping groups. Logarithmic
singularity penalties have smaller order.
-/

noncomputable section

namespace Rati.SLT.Phase

open Filter MeasureTheory ProbabilityTheory Topology Set Real SingularLearningTheory
open scoped ProbabilityTheory

variable {X Ω Ω' I : Type*} [MeasurableSpace X] [MeasurableSpace Ω] [MeasurableSpace Ω']
  [Fintype I] {q : Measure X} {P : Measure Ω} [IsProbabilityMeasure P]
  {Q : Measure Ω'} [IsProbabilityMeasure Q] {Xs : ℕ → Ω → X} {β : ℝ}

/-! ## Linear interpolation of finitely many square-integrable contrasts -/

namespace Coordinates

abbrev Space (I : Type*) [Fintype I] := Fin (Fintype.card I) → ℝ

def point (i : I) : Space I := Pi.single (Fintype.equivFin I i) 1

def atIndex (i : I) : range (point (I := I)) := ⟨point i, mem_range_self _⟩

def linear (f : I → X → ℝ) (x : X) (w : Space I) : ℝ :=
  ∑ i, w (Fintype.equivFin I i) * f i x

omit [MeasurableSpace X] in
theorem atIndex_apply (f : I → X → ℝ) (x : X) (i : I) :
    linear f x (atIndex i).val = f i x := by
  classical
  simp [atIndex, linear, point, Pi.single_apply]

theorem analytic {f : I → X → ℝ} (h : ∀ i, MemLp (f i) 2 q) :
    LsValuedAnalytic 2 q (linear f) (range point) := by
  let g (i : I) := (h i).toLp (f i)
  refine ⟨univ, isOpen_univ, subset_univ _, fun w => ∑ i, w (Fintype.equivFin I i) • g i,
    ?_, fun w _ => ?_⟩
  · refine Finset.analyticOnNhd_fun_sum _ fun i _ => ?_
    exact (ContinuousLinearMap.analyticOnNhd
      (ContinuousLinearMap.proj (Fintype.equivFin I i) : Space I →L[ℝ] ℝ) _).smul
        analyticOnNhd_const
  · refine (Lp.coeFn_finsetSum _ _).trans ?_
    have he (i : I) : (w (Fintype.equivFin I i) • g i : Lp ℝ 2 q) =ᵐ[q]
        w (Fintype.equivFin I i) • f i :=
      (Lp.coeFn_smul _ _).trans ((h i).coeFn_toLp.mono fun x hx =>
        congrArg (fun z : ℝ => w (Fintype.equivFin I i) • z) hx)
    filter_upwards [ae_all_iff.mpr he] with x hx
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => hx i

theorem measurable {f : I → X → ℝ} (h : ∀ i, Measurable (f i)) (w : Space I) :
    Measurable fun x => linear f x w :=
  Finset.measurable_fun_sum _ fun i _ => measurable_const.mul (h i)

omit [MeasurableSpace X] in
theorem continuous (f : I → X → ℝ) (x : X) : Continuous (linear f x) := by
  unfold linear
  fun_prop

end Coordinates

/-- Free energy of a group of basins, including their model weights. -/
def groupEnergy (E : I → ℝ) (S : Finset I) := -log (∑ i ∈ S, exp (-E i))

/-- Free energy of the combined evidence. -/
def totalEnergy (E : I → ℝ) := groupEnergy E Finset.univ

omit [Fintype I] in
theorem group_pos (E : I → ℝ) {S : Finset I} (hs : S.Nonempty) :
    0 < ∑ i ∈ S, exp (-E i) :=
  Finset.sum_pos (fun _ _ => exp_pos _) hs

omit [Fintype I] in
/-- Replacing a finite log-sum-exp by its maximum costs at most
`log |S|`. The maximum may be computed over a smaller set `T`
whenever no excluded basin beats its best member. The comparison
anchor `a` may even lie outside the group. -/
theorem groupEnergy_bounds (E : I → ℝ) (a : I) {S T : Finset I}
    (ht : T.Nonempty) (hs : T ⊆ S)
    (he : ∀ j ∈ S, j ∉ T → ∃ i ∈ T, E i ≤ E j) {u : ℝ} (hu : 0 < u) :
    let M := T.sup' ht (fun i => (E a - E i) / u)
    0 ≤ (E a - groupEnergy E S) / u - M ∧
      (E a - groupEnergy E S) / u - M ≤ log S.card / u := by
  intro M
  obtain ⟨i, hiT, hi⟩ := T.exists_mem_eq_sup' ht (fun i => (E a - E i) / u)
  have hmin (j) (hj : j ∈ T) : E i ≤ E j := by
    have h := Finset.le_sup' (s := T) (fun k => (E a - E k) / u) hj
    rw [hi, div_le_div_iff_of_pos_right hu] at h
    linarith
  have hp := group_pos E (ht.mono hs)
  have hl : -E i ≤ log (∑ j ∈ S, exp (-E j)) :=
    (le_log_iff_exp_le hp).mpr (Finset.single_le_sum
      (f := fun j => exp (-E j)) (fun _ _ => (exp_pos _).le) (hs hiT))
  have hr : log (∑ j ∈ S, exp (-E j)) ≤ log S.card - E i := by
    rw [log_le_iff_le_exp hp, sub_eq_add_neg, exp_add,
      exp_log (by exact_mod_cast Finset.card_pos.mpr (ht.mono hs))]
    refine (Finset.sum_le_sum (g := fun _ => exp (-E i)) fun j hj => exp_le_exp.mpr
      (neg_le_neg ?_)).trans_eq (by simp)
    by_cases hjT : j ∈ T
    · exact hmin j hjT
    obtain ⟨k, hk, he'⟩ := he j hj hjT
    exact (hmin k hk).trans he'
  change M = _ at hi
  rw [hi, ← sub_div, div_le_div_iff_of_pos_right hu, le_div_iff₀ hu, groupEnergy]
  constructor <;> linarith

/-- Posterior mass of a group. -/
def mass [Nonempty I] (E : I → ℝ) (S : Finset I) := ∑ i ∈ S, posterior E i

theorem mass_pos [Nonempty I] (E : I → ℝ) {S : Finset I} (hs : S.Nonempty) :
    0 < mass E S := Finset.sum_pos (fun _ _ => posterior_pos _ _) hs

theorem group_log_odds [Nonempty I] (E : I → ℝ) {S T : Finset I}
    (hs : S.Nonempty) (ht : T.Nonempty) :
    log (mass E S / mass E T) = groupEnergy E T - groupEnergy E S := by
  simp only [mass, posterior_apply, ← Finset.sum_div, groupEnergy]
  rw [div_div_div_cancel_right₀ (partition_pos E).ne',
    log_div (group_pos E hs).ne' (group_pos E ht).ne']
  ring

namespace Basin

variable (D : I → Basin q) (a : I)

/-- Each coordinate is a centered posterior log odds against the
anchor, divided by `β √n`. -/
def field (β : ℝ) (Xs : ℕ → Ω → X) (n : ℕ) (ω : Ω) (i : I) :=
  (D i).deviation (D a) β Xs 0 n ω

/-- The complete joint law. Repeated coordinates and singular
covariance matrices are allowed. -/
structure Joint (β : ℝ) (Xs : ℕ → Ω → X) (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Ω' → I → ℝ) (Q : Measure Ω') [IsProbabilityMeasure Q] : Prop where
  limit : TendstoInDistribution (field D a β Xs) atTop Z (fun _ => P) Q
  gaussian : ∀ m : ℕ, ∀ v : Fin m → I, IsGaussian (Q.map fun ω j => Z ω (v j))
  centered : ∀ i, ∫ ω, Z ω i ∂Q = 0
  covariance : ∀ i j, cov[fun ω => Z ω i, fun ω => Z ω j; Q] =
    cov[(D i).contrast (D a), (D j).contrast (D a); q]
  no_ties : ∀ i j, (D i).loss = (D j).loss → ¬ (D i).reference =ᵐ[q] (D j).reference →
    Q {ω | Z ω i = Z ω j} = 0

omit [Fintype I] in
theorem contrast_memLp (i j : I) (h₂ : ∀ k, MemLp ((D k).contrast (D a)) 2 q) :
    MemLp ((D i).contrast (D j)) 2 q := by
  simpa only [contrast, sub_sub_sub_cancel_right] using (h₂ i).sub (h₂ j)

omit [Fintype I] in
private theorem tie_null_of_field [Finite I] [IsProbabilityMeasure q]
    (hiid : IsIIDSample q Xs P) (hβ : 0 < β)
    (hint : ∀ i, Integrable (D i).reference q) (hr : ∀ i, Tight P ((D i).residual β Xs))
    (h₂ : ∀ i, MemLp ((D i).contrast (D a)) 2 q)
    {Z : Ω' → I → ℝ} (h : TendstoInDistribution (field D a β Xs) atTop Z (fun _ => P) Q)
    (i j : I) (he : (D i).loss = (D j).loss)
    (hne : ¬ (D i).reference =ᵐ[q] (D j).reference) :
    Q {ω | Z ω i = Z ω j} = 0 := by
  have h₂' := contrast_memLp D a i j h₂
  have hv := (toNNReal_pos.mpr ((D i).contrast_variance (D j)
    (hint i) (hint j) h₂' he hne)).ne'
  have hl := (D i).gap_clt_of_tight (D j) (hint i) (hint j) h₂' hβ hiid (hr i) (hr j)
    (r := 0) (by simp)
  have hd := h.continuous_comp ((continuous_apply i).sub (continuous_apply j))
  have he' : TendstoInDistribution ((D i).deviation (D j) β Xs 0) atTop
      (fun ω => Z ω i - Z ω j) (fun _ => P) Q := by
    refine hd.congr (fun n => ae_of_all _ fun ω => ?_) EventuallyEq.rfl
    simp only [Function.comp_apply, Pi.sub_apply, field, deviation, Pi.zero_apply]
    ring
  have hh := tendstoInDistribution_unique _ he' hl
  rw [Measure.map_id] at hh
  have hz := gaussianReal_absolutelyContinuous 0 hv (measure_singleton (0 : ℝ))
  rw [← hh, Measure.map_apply_of_aemeasurable he'.aemeasurable_limit
    (measurableSet_singleton _)] at hz
  simpa only [preimage, mem_singleton_iff, sub_eq_zero] using hz

open Coordinates in
/-- Evaluate the *same* empirical process at every coordinate. The
error in each coordinate vanishes in probability and the index is finite. -/
theorem joint_of_process [IsProbabilityMeasure q] (hiid : IsIIDSample q Xs P) (hβ : 0 < β)
    (hint : ∀ i, Integrable (D i).reference q) (hr : ∀ i, Tight P ((D i).residual β Xs))
    (h₂ : ∀ i, MemLp ((D i).contrast (D a)) 2 q)
    (E : EmpiricalProcessLimit q (fun x (w : range (point (I := I))) =>
      linear (fun i => (D i).contrast (D a)) x w) Xs P Q) :
    Joint D a β Xs P (fun ω i => E.Ψlim ω (atIndex i)) Q := by
  suffices ht : TendstoInDistribution (field D a β Xs) atTop
      (fun ω i => E.Ψlim ω (atIndex i)) (fun _ => P) Q by
    refine ⟨ht, fun m v => E.gaussian m (atIndex ∘ v), fun i => E.mean_zero _, fun i j => ?_,
      tie_null_of_field D a hiid hβ hint hr h₂ ht⟩
    simpa only [atIndex_apply] using E.cov (atIndex i) (atIndex j)
  · let ev (u : C(range (point (I := I)), ℝ)) (i : I) := u (atIndex i)
    have hm : Continuous ev := continuous_pi fun i => continuous_eval_const _
    refine tendstoInDistribution_of_tendstoInMeasure_sub _ _
      (E.tendsto.continuous_comp hm) ?_
      (fun n => AEMeasurable.of_eval fun i => (D i).measurable_deviation (D a) hiid β 0 n)
    let Y (x : ℕ × Ω) := field D a β Xs x.1 x.2 - ev (E.Ψ x.1 x.2)
    refine (tendsto_inProbability_iff (f := Y) (a := 0)).mp (tendsto_pi_nhds.mpr fun i => ?_)
    have ht := (D i).deviation_error (D a) hβ (hr i) (hr a)
      (r := 0) (by simp)
    refine ht.congr' (eventually_of_ae (Eventually.of_forall fun n => ?_))
    filter_upwards [E.Ψ_ae_eq n] with ω hω
    simp only [Y, Pi.sub_apply, field, ev, hω, empiricalProcess, atIndex_apply,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      contrast_mean _ _ (hint i) (hint a), mul_sub]

open scoped Classical in
/-- All basins tying the anchor in expected loss, regardless of their
local reference log likelihoods. -/
def tied : Finset I := Finset.univ.filter fun i => (D i).loss = (D a).loss

theorem mem_tied (i : I) : i ∈ tied D a ↔ (D i).loss = (D a).loss := by simp [tied]

theorem tied_self : a ∈ tied D a := (mem_tied D a a).mpr rfl

/-- The improvement in free energy over fitting the reference model
at the anchor, in units of `β √n`. -/
def improvement (β : ℝ) (Xs : ℕ → Ω → X) (n : ℕ) (ω : Ω) :=
  (β * (n * (D a).fit Xs (n, ω)) - totalEnergy (energies D β Xs (n, ω))) / (β * √n)

variable {D a} {Z : Ω' → I → ℝ}

open scoped Classical in
/-- Members of `S` tying the anchor in population loss. -/
def onLevel (D : I → Basin q) (a : I) (S : Finset I) :=
  S.filter fun i => (D i).loss = (D a).loss

omit [Fintype I] in
theorem mem_onLevel {i : I} {S : Finset I} :
    i ∈ onLevel D a S ↔ i ∈ S ∧ (D i).loss = (D a).loss := Finset.mem_filter

omit [Fintype I] in
theorem onLevel_subset {S : Finset I} : onLevel D a S ⊆ S :=
  fun _ h => (mem_onLevel.mp h).1

omit [Fintype I] in
/-- A common approximation for all groups attaining the anchor loss.
Each error vanishes on the same sample space, so finite differences
preserve the joint Gaussian correlations. -/
private theorem group_error [Finite I] (hβ : 0 < β)
    (hiid : IsIIDSample q Xs P) (hint : ∀ i, Integrable (D i).reference q)
    (hr : ∀ i, Tight P ((D i).residual β Xs)) (ha : ∀ i, (D a).loss ≤ (D i).loss)
    {S : Finset I} (hs : (onLevel D a S).Nonempty) :
    Tendsto (fun x : ℕ × Ω =>
      ((D a).energy β Xs x - groupEnergy (energies D β Xs x) S) / (β * √x.1) -
      (onLevel D a S).sup' hs (field D a β Xs x.1 x.2)) (inProbability P) (𝓝 0) := by
  let E := energies D β Xs
  obtain ⟨i, hi⟩ := id hs
  have he : ∀ᶠ x in inProbability P, ∀ j ∈ S, j ∉ onLevel D a S →
      ∃ k ∈ onLevel D a S, E x k ≤ E x j := by
    refine eventually_all.mpr fun j => ?_
    by_cases hj : j ∈ S ∧ j ∉ onLevel D a S
    · have hl : (D i).loss < (D j).loss := by
        rw [(mem_onLevel.mp hi).2]
        exact (ha j).lt_of_ne fun h => hj.2 (mem_onLevel.mpr ⟨hj.1, h.symm⟩)
      exact (((D i).gap_of_loss (D j) (hint i) (hint j) hβ hiid (hr i) (hr j)
        hl).eventually_ge_atTop 0).mono fun _ hx _ _ => ⟨i, hi, sub_nonneg.mp hx⟩
    · exact Eventually.of_forall fun _ h₁ h₂ => (hj ⟨h₁, h₂⟩).elim
  have ht := tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hu := ((ht.const_mul_atTop hβ).const_div_atTop (log S.card)).comp (horizon (P := P))
  have hbound := he.and ((horizon (P := P)).eventually_gt_atTop 0)
  have hboth := hbound.mono (fun x hx => groupEnergy_bounds (E x) a hs onLevel_subset hx.1
    (u := β * √(x.1 : ℝ)) (by have := hx.2; positivity))
  refine (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (hboth.mono fun _ h => h.1) (hboth.mono fun _ h => h.2)).congr ?_
  intro x
  congr 1
  apply Finset.sup'_congr _ rfl
  intro j hj
  simp only [field, deviation, E, energies, (mem_onLevel.mp hj).2,
    sub_self, mul_zero, Pi.zero_apply, sub_zero]

omit [Fintype I] [IsProbabilityMeasure P] in
private theorem measurable_group (D : I → Basin q) (hiid : IsIIDSample q Xs P)
    (β : ℝ) (S : Finset I) (n : ℕ) :
    AEMeasurable (fun ω => groupEnergy (energies D β Xs (n, ω)) S) P :=
  (Finset.aemeasurable_fun_sum _ (fun i _ =>
    ((D i).measurable_energy hiid β n).neg.exp)).log.neg

/-- **Global free energy at a possibly nonunique optimum.**
The normalized gain over the empirical optimal reference converges
in law to the maximum of the joint Gaussian on the expected-loss ties.
Basins with higher expected loss need not have compatible references. -/
theorem Joint.total_limit (h : Joint D a β Xs P Z Q) (hβ : 0 < β)
    (hiid : IsIIDSample q Xs P) (hint : ∀ i, Integrable (D i).reference q)
    (hr : ∀ i, Tight P ((D i).residual β Xs)) (ha : ∀ i, (D a).loss ≤ (D i).loss) :
    TendstoInDistribution (improvement D a β Xs) atTop
      (fun ω => (tied D a).sup' ⟨a, tied_self D a⟩ (Z ω)) (fun _ => P) Q := by
  let S := tied D a
  have hs : a ∈ S := tied_self _ _
  let M (y : I → ℝ) := S.sup' ⟨a, hs⟩ y
  have hm : Continuous M := Continuous.finset_sup'_apply _ fun i _ => continuous_apply i
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _
    (h.limit.continuous_comp hm) ?_ ?_
  · have ht := tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    have hc := ((D a).penalty_div_sqrt.comp (horizon (P := P))).add
      ((hr a).div_tendsto_zero ht)
    have hd := (hc.div_const β).neg
    simp only [zero_add, zero_div, neg_zero] at hd
    let diff (x : ℕ × Ω) := improvement D a β Xs x.1 x.2 - M (field D a β Xs x.1 x.2)
    refine (tendsto_inProbability_iff (f := diff) (a := 0)).mp ?_
    have hg := group_error hβ hiid hint hr ha (S := Finset.univ) ⟨a, hs⟩
    have hsum := hg.add hd
    rw [zero_add] at hsum
    refine hsum.congr fun x => ?_
    change (_ - M (field D a β Xs x.1 x.2)) +
        -(((D a).penalty x.1 / √x.1 + (D a).residual β Xs x / √x.1) / β) =
      (_ - M (field D a β Xs x.1 x.2))
    simp only [improvement, totalEnergy, energy_eq]
    ring
  · intro n
    exact ((aemeasurable_const.mul (aemeasurable_const.mul
      ((D a).measurable_fit hiid n).aemeasurable)).sub
        (measurable_group D hiid β Finset.univ n)).div_const _

/-! ## Coarse questions about the posterior -/

/-- The normalized log odds of two groups, allowing a (possibly
data-dependent) log threshold. Without a correction use `r = 0`. -/
def groupOdds [Nonempty I] (D : I → Basin q) (S T : Finset I)
    (β : ℝ) (Xs : ℕ → Ω → X) (r : ℕ × Ω → ℝ) (n : ℕ) (ω : Ω) :=
  let E := energies D β Xs (n, ω)
  (log (mass E S / mass E T) - r (n, ω)) / (β * √n)

/-- **Joint comparison of composite hypotheses.** Two groups each
attaining the minimal loss have a difference-of-maxima law. The
groups may overlap, and an arbitrary random shift of order `oₚ(√n)`
is allowed. Nothing here assumes independent local fluctuations. -/
theorem Joint.group_limit [Nonempty I] (h : Joint D a β Xs P Z Q) (hβ : 0 < β)
    (hiid : IsIIDSample q Xs P) (hint : ∀ i, Integrable (D i).reference q)
    (hr : ∀ i, Tight P ((D i).residual β Xs)) (ha : ∀ i, (D a).loss ≤ (D i).loss)
    {S T : Finset I} (hs : (onLevel D a S).Nonempty) (ht : (onLevel D a T).Nonempty)
    {r : ℕ × Ω → ℝ} (hm : ∀ n, AEMeasurable (fun ω => r (n, ω)) P)
    (he : Tendsto (fun x => r x / √x.1) (inProbability P) (𝓝 0)) :
    TendstoInDistribution (groupOdds D S T β Xs r) atTop
      (fun ω => (onLevel D a S).sup' hs (Z ω) - (onLevel D a T).sup' ht (Z ω))
      (fun _ => P) Q := by
  let M (y : I → ℝ) := (onLevel D a S).sup' hs y - (onLevel D a T).sup' ht y
  have hc : Continuous M := Continuous.sub
    (Continuous.finset_sup'_apply hs fun i _ => continuous_apply i)
    (Continuous.finset_sup'_apply ht fun i _ => continuous_apply i)
  have hlog (E) := group_log_odds E (hs.mono onLevel_subset) (ht.mono onLevel_subset)
  have hlim := h.limit.continuous_comp hc
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ hlim ?_ ?_
  · have hu := ((group_error hβ hiid hint hr ha hs).sub
      (group_error hβ hiid hint hr ha ht)).sub (he.div_const β)
    simp only [zero_div, sub_zero] at hu
    refine (tendsto_inProbability_iff (f := fun x : ℕ × Ω =>
      groupOdds D S T β Xs r x.1 x.2 - M (field D a β Xs x.1 x.2))).mp (hu.congr ?_)
    intro x
    simp only [groupOdds, hlog, M]
    ring
  · intro n
    unfold groupOdds
    simp only [hlog]
    exact (((measurable_group D hiid β T n).sub
      (measurable_group D hiid β S n)).sub (hm n)).div_const _

/-- A split that never cuts through a tied reference class has a
sharp limiting exceedance probability. This remains true for any
`oₚ(√n)` log-odds threshold, including polynomial odds margins. -/
theorem Joint.group_win_limit [Nonempty I] (h : Joint D a β Xs P Z Q) (hβ : 0 < β)
    (hiid : IsIIDSample q Xs P) (hint : ∀ i, Integrable (D i).reference q)
    (hr : ∀ i, Tight P ((D i).residual β Xs)) (ha : ∀ i, (D a).loss ≤ (D i).loss)
    {S T : Finset I} (hs : (onLevel D a S).Nonempty) (ht : (onLevel D a T).Nonempty)
    (hsep : ∀ i ∈ onLevel D a S, ∀ j ∈ onLevel D a T, ¬ (D i).reference =ᵐ[q] (D j).reference)
    {r : ℕ × Ω → ℝ} (hm : ∀ n, AEMeasurable (fun ω => r (n, ω)) P)
    (he : Tendsto (fun x => r x / √x.1) (inProbability P) (𝓝 0)) :
    Tendsto (fun n => P.real {ω | exp (r (n, ω)) <
        mass (energies D β Xs (n, ω)) S / mass (energies D β Xs (n, ω)) T})
      atTop (𝓝 (Q.real {ω | (onLevel D a T).sup' ht (Z ω) < (onLevel D a S).sup' hs (Z ω)})) := by
  let W (ω : Ω') := (onLevel D a S).sup' hs (Z ω) - (onLevel D a T).sup' ht (Z ω)
  have hl := h.group_limit hβ hiid hint hr ha hs ht hm he
  have hz : (Q.map W) (frontier (Ioi 0)) = 0 := by
    rw [frontier_Ioi, Measure.map_apply_of_aemeasurable hl.aemeasurable_limit
      (measurableSet_singleton _)]
    apply measure_mono_null (t := ⋃ i : ↥(onLevel D a S), ⋃ j : ↥(onLevel D a T),
      {ω | Z ω i = Z ω j})
    · intro ω hω
      obtain ⟨i, hi, ei⟩ := (onLevel D a S).exists_mem_eq_sup' hs (Z ω)
      obtain ⟨j, hj, ej⟩ := (onLevel D a T).exists_mem_eq_sup' ht (Z ω)
      refine mem_iUnion.mpr ⟨⟨i, hi⟩, mem_iUnion.mpr ⟨⟨j, hj⟩, ?_⟩⟩
      change W ω = 0 at hω
      exact ei.symm.trans ((sub_eq_zero.mp hω).trans ej)
    · refine measure_iUnion_null fun i => measure_iUnion_null fun j => ?_
      exact h.no_ties _ _ ((mem_onLevel.mp i.property).2.trans
        (mem_onLevel.mp j.property).2.symm) (hsep _ i.property _ j.property)
  have hu := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hl.tendsto
    (E := Ioi 0) hz
  change Tendsto (fun n => (P.map (groupOdds D S T β Xs r n)) (Ioi 0))
    atTop (𝓝 ((Q.map W) (Ioi 0))) at hu
  rw [Measure.map_apply_of_aemeasurable hl.aemeasurable_limit measurableSet_Ioi] at hu
  have hw : W ⁻¹' Ioi 0 =
      {ω | (onLevel D a T).sup' ht (Z ω) < (onLevel D a S).sup' hs (Z ω)} := by
    ext
    simp [W]
  rw [hw] at hu
  refine ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hu).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [Function.comp_apply, Measure.map_apply_of_aemeasurable (hl.forall_aemeasurable n)
    measurableSet_Ioi, measureReal_def]
  congr 2
  ext ω
  have hp : 0 < β * √(n : ℝ) := by positivity
  have hm' := div_pos (mass_pos (energies D β Xs (n, ω)) (hs.mono onLevel_subset))
    (mass_pos (energies D β Xs (n, ω)) (ht.mono onLevel_subset))
  simp only [mem_preimage, mem_Ioi, groupOdds, div_pos_iff_of_pos_right hp, sub_pos,
    lt_log_iff_exp_lt hm', mem_ofPred_eq]

/-- Posterior mass of a group approaches a binary decision when
the group and its complement both contain minimal-loss models and
their optimal references are distinct across the split. Every fixed
confidence level strictly between zero and one has the same limit. -/
theorem Joint.confidence_limit [Nonempty I] [DecidableEq I] (h : Joint D a β Xs P Z Q)
    (hβ : 0 < β) (hiid : IsIIDSample q Xs P) (hint : ∀ i, Integrable (D i).reference q)
    (hr : ∀ i, Tight P ((D i).residual β Xs)) (ha : ∀ i, (D a).loss ≤ (D i).loss)
    {S : Finset I} (hs : (onLevel D a S).Nonempty) (ht : (onLevel D a Sᶜ).Nonempty)
    (hsep : ∀ i ∈ onLevel D a S, ∀ j ∈ onLevel D a Sᶜ, ¬ (D i).reference =ᵐ[q] (D j).reference)
    {t : ℝ} (ht₀ : 0 < t) (ht₁ : t < 1) :
    Tendsto (fun n => P.real {ω | t < mass (energies D β Xs (n, ω)) S})
      atTop (𝓝 (Q.real {ω | (onLevel D a Sᶜ).sup' ht (Z ω) < (onLevel D a S).sup' hs (Z ω)})) := by
  have hu := h.group_win_limit hβ hiid hint hr ha hs ht hsep (r := fun _ => log (t / (1 - t)))
    (fun _ => aemeasurable_const) (tendsto_const_nhds.div_atTop
      (tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp horizon)))
  refine hu.congr fun n => ?_
  congr 1
  ext ω
  let E := energies D β Xs (n, ω)
  have hadd : mass E S + mass E Sᶜ = 1 :=
    (Finset.sum_add_sum_compl S (posterior E).prob).trans (posterior E).sum_eq_one
  change exp (log (t / (1 - t))) < mass E S / mass E Sᶜ ↔ t < mass E S
  rw [exp_log (div_pos ht₀ (sub_pos.mpr ht₁)), div_lt_div_iff₀ (sub_pos.mpr ht₁)
    (mass_pos E (ht.mono onLevel_subset)), (eq_sub_of_add_eq' hadd)]
  constructor <;> intro hlt <;> linarith

/-! ## Simultaneous odds comparisons in a misspecified family -/

open scoped Classical in
/-- At a given loss, only distinct references compete on the Gaussian scale. -/
def rivals (D : I → Basin q) (i : I) : Finset I :=
  (tied D i).filter fun j => ¬ (D i).reference =ᵐ[q] (D j).reference

theorem mem_rivals (i j : I) : j ∈ rivals D i ↔
    (D j).loss = (D i).loss ∧ ¬ (D i).reference =ᵐ[q] (D j).reference := by
  simp only [rivals, Finset.mem_filter, mem_tied]

/-- The open cone where this reference beats all distinct tied rivals. -/
def region (D : I → Basin q) (i : I) : Set (I → ℝ) :=
  {z | ∀ j ∈ rivals D i, z j < z i}

theorem region_open (D : I → Basin q) (i : I) : IsOpen (region D i) := by
  have he : region D i = ⋂ j ∈ rivals D i, {z : I → ℝ | z j < z i} := by
    ext
    simp only [region, mem_ofPred_eq, mem_iInter]
  rw [he]
  exact isOpen_biInter_finset fun j _ => isOpen_lt (continuous_apply _) (continuous_apply _)

/-- Gaussian probability of strictly dominating the other references.
An empty list of rivals gives probability one. -/
def chance (D : I → Basin q) (Z : Ω' → I → ℝ) (Q : Measure Ω') (i : I) :=
  Q.real (Z ⁻¹' region D i)

theorem Joint.frontier_null (h : Joint D a β Xs P Z Q) (i : I) :
    Q.map Z (frontier (region D i)) = 0 := by
  rw [Measure.map_apply_of_aemeasurable h.limit.aemeasurable_limit
    isClosed_frontier.measurableSet]
  refine measure_mono_null (t := ⋃ j : ↥(rivals D i), {ω | Z ω i = Z ω j}) ?_
    (measure_iUnion_null fun j => ?_)
  · intro ω hω
    change Z ω ∈ closure (region D i) ∧ Z ω ∉ interior (region D i) at hω
    by_contra hbad
    apply hω.2
    rw [(region_open D i).interior_eq]
    intro j hj
    have hle : Z ω j ≤ Z ω i := closure_minimal
      (s := region D i) (t := {z | z j ≤ z i}) (fun _ hz => (hz j hj).le)
      (isClosed_le (continuous_apply j) (continuous_apply i)) hω.1
    exact hle.lt_of_ne fun e => hbad (mem_iUnion.mpr ⟨⟨j, hj⟩, e.symm⟩)
  · obtain ⟨he, hn⟩ := (mem_rivals i j.val).mp j.property
    exact h.no_ties i _ he.symm hn

/-- Even the joint chance of beating *all* distinct references by an
`o(√n)` log margin is determined by one Gaussian cone. Correlations
matter. Multiplying the pairwise half probabilities would be invalid. -/
theorem Joint.win_limit (h : Joint D a β Xs P Z Q) (hβ : 0 < β) (i : I)
    {r : ℕ → ℝ} (hr : Tendsto (fun n => r n / √n) atTop (𝓝 0)) :
    Tendsto (fun n => P.real {ω | ∀ j ∈ rivals D i, r n <
        (D j).energy β Xs (n, ω) - (D i).energy β Xs (n, ω)})
      atTop (𝓝 (chance D Z Q i)) := by
  classical
  let c (n : ℕ) (j : I) := if j = i then -(r n / √n / β) else 0
  have hc : Tendsto c atTop (𝓝 0) := by
    refine tendsto_pi_nhds.mpr fun j => ?_
    by_cases he : j = i
    · simpa only [c, he, ite_true, Pi.zero_apply, zero_div, neg_zero] using (hr.div_const β).neg
    · simp [c, he]
  have hc' : TendstoInMeasure P (fun n _ => c n) atTop (fun _ => 0) :=
    (tendsto_inProbability_iff (f := c ∘ Prod.fst)).mp (hc.comp horizon)
  let Y (n : ℕ) (ω : Ω) := field D a β Xs n ω + c n
  have hl : TendstoInDistribution Y atTop Z (fun _ => P) Q := by
    have ht := h.limit.add_of_tendstoInMeasure_const hc' (fun _ => aemeasurable_const)
    simp only [add_zero] at ht
    exact ht
  have ht := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    hl.tendsto (E := region D i) (h.frontier_null i)
  change Tendsto (fun n => (P.map (Y n)) (region D i)) atTop
    (𝓝 ((Q.map Z) (region D i))) at ht
  rw [Measure.map_apply_of_aemeasurable hl.aemeasurable_limit
    (region_open D i).measurableSet] at ht
  refine ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp ht).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [Function.comp_apply, Measure.map_apply_of_aemeasurable (hl.forall_aemeasurable n)
    (region_open D i).measurableSet, measureReal_def]
  congr 2
  ext ω
  simp only [mem_preimage, region, mem_ofPred_eq]
  refine forall_congr' fun j => forall_congr' fun hj => ?_
  obtain ⟨he, hx⟩ := (mem_rivals i j).mp hj
  have hj' : j ≠ i := by rintro rfl; exact hx EventuallyEq.rfl
  have hpos : 0 < β * √(n : ℝ) := by positivity
  simp only [Y, field, deviation, c, Pi.add_apply, ite_eq_right hj', ite_true, Pi.zero_apply,
    he, add_zero, sub_zero]
  rw [← div_mul_eq_div_div, mul_comm (√(n : ℝ)), ← sub_eq_add_neg,
    ← sub_div, div_lt_div_iff_of_pos_right hpos]
  constructor <;> intro hlt <;> linarith

/-- An index survives precisely when no other basin has a strictly
better loss or a strictly better singularity with the same reference,
and its Gaussian region has positive probability. -/
def Active (D : I → Basin q) (Z : Ω' → I → ℝ) (Q : Measure Ω') (i : I) : Prop :=
  (∀ j, ¬ (D j).Wins (D i)) ∧ 0 < chance D Z Q i

private theorem Joint.win_constant (h : Joint D a β Xs P Z Q) (hβ : 0 < β) (i : I)
    (t : ℝ) :
    Tendsto (fun n => P.real {ω | ∀ j ∈ rivals D i, t <
        (D j).energy β Xs (n, ω) - (D i).energy β Xs (n, ω)})
      atTop (𝓝 (chance D Z Q i)) :=
  h.win_limit hβ i (r := fun _ => t)
    (tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))

/-- A full support criterion for posterior sampling with no coherence
condition. Within a winning reference class only its best singularity
types retain mass. The class itself can be selected at random. -/
theorem Joint.supportLaw [Nonempty I] (h : Joint D a β Xs P Z Q) (hβ : 0 < β)
    (hiid : IsIIDSample q Xs P) (hint : ∀ i, Integrable (D i).reference q)
    (hr : ∀ i, Tight P ((D i).residual β Xs)) :
    SupportLaw P (energies D β Xs) (Active D Z Q) where
  vanishes := by
    intro i hi
    by_cases hw : ∀ j, ¬ (D j).Wins (D i)
    · have hz : chance D Z Q i = 0 := le_antisymm (le_of_not_gt
        fun hp => hi ⟨hw, hp⟩) measureReal_nonneg
      refine tendsto_order.mpr ⟨fun _ ht => Eventually.of_forall fun _ =>
        ht.trans (posterior_pos _ _), fun t ht => eventually_inProbability.mpr fun ε hε => ?_⟩
      have hl := h.win_constant hβ i (log (t / 2))
      rw [hz] at hl
      filter_upwards [hl.eventually (gt_mem_nhds hε)] with n hn
      refine (measureReal_mono ?_).trans hn.le
      intro ω hω j _
      exact (log_lt_iff_lt_exp (half_pos ht)).mpr
        (((half_lt_self ht).trans_le (le_of_not_gt hω)).trans_le
          (posterior_le_odds (energies D β Xs (n, ω)) i j))
    · obtain ⟨j, hj⟩ := not_forall.mp hw
      exact posterior_tendsto_zero ((D j).gap_of_wins (D i) (hint j) (hint i) hβ hiid
        (hr j) (hr i) (not_not.mp hj))
  persists := by
    rintro i ⟨hw, hp⟩
    let F := energies D β Xs
    let G (x : ℕ × Ω) := ∀ j ∈ rivals D i, 0 < F x j - F x i
    have hall (j : I) : Tight P (fun x => F x i - F x j) ∨
        ∀ᶠ x in inProbability P, G x → F x i ≤ F x j := by
      have hwin (hs : (D i).Wins (D j)) :
          ∀ᶠ x in inProbability P, G x → F x i ≤ F x j :=
        (((D i).gap_of_wins (D j) (hint i) (hint j) hβ hiid (hr i) (hr j)
          hs).eventually_ge_atTop 0).mono fun _ hx _ => sub_nonneg.mp hx
      rcases lt_trichotomy (D i).loss (D j).loss with hl | hl | hl
      · exact .inr (hwin (.inl hl))
      · by_cases he : (D i).reference =ᵐ[q] (D j).reference
        · rcases Profile.trichotomy ((D i).profile β) ((D j).profile β) with hu | hu | hu
          · have hv := (Profile.basin_ahead_iff hβ).mp hu
            exact .inr (hwin (.inr ⟨hl, he, (hv.resolve_left hl.not_lt).2⟩))
          · have ht := (D i).gap_tight (D j) (hr i) (hr j)
              ((D i).noise_sub_tight (D j) hiid he β)
            exact .inl (by simpa only [F, energies, hu, sub_self, sub_zero] using ht)
          · have hv := (Profile.basin_ahead_iff hβ).mp hu
            exact (hw j (.inr ⟨hl.symm, he.symm, (hv.resolve_left hl.symm.not_lt).2⟩)).elim
        · exact .inr (Eventually.of_forall fun _ hg =>
            (sub_pos.mp (hg j ((mem_rivals i j).mpr ⟨hl.symm, he⟩))).le)
      · exact (hw j (.inl hl)).elim
    obtain ⟨c, hc, ht⟩ := survives_on i G hall (show 0 < chance D Z Q i / 4 by positivity)
    refine ⟨c, hc, 1 - chance D Z Q i / 4, sub_lt_self _ (by positivity), ?_⟩
    filter_upwards [ht, (h.win_constant hβ i 0).eventually_const_lt (half_lt_self hp)]
      with n hn hn'
    let A := {ω | G (n, ω)}
    have hm : NullMeasurableSet A P := by
      have he : A = ⋂ j ∈ rivals D i, {ω | 0 < F (n, ω) j - F (n, ω) i} := by
        ext
        simp only [A, G, mem_ofPred_eq, mem_iInter]
      rw [he]
      exact NullMeasurableSet.biInter (to_countable _) fun j _ =>
        nullMeasurableSet_lt aemeasurable_const (((D j).measurable_energy hiid β n).sub
          ((D i).measurable_energy hiid β n))
    have hu : P.real Aᶜ = 1 - P.real A := by rw [measureReal_compl₀ hm, probReal_univ]
    change chance D Z Q i / 2 < P.real A at hn'
    refine (measureReal_mono ?_).trans ((measureReal_union_le Aᶜ _).trans
      ((add_le_add hu.le hn).trans (by linarith)))
    intro ω hω
    by_cases he : G (n, ω)
    · exact .inr ⟨he, hω⟩
    · exact .inl he

end Basin

end Rati.SLT.Phase

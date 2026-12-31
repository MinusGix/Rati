/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Phase.Margins
import RatiSLT.Phase.Risk

/-!
# Competing pools and moving Gaussian inequalities

To beat a rival, at least one component of a pool must overcome it.
The identity of the component can depend on the observation. The
right test is therefore on the support of the *joint* limiting noise.
No nonsingularity or independence of its coordinates is needed.

Normalize each moving inequality to have intercept in [-1,1] and
slope one minus the absolute intercept. This compact parameterization
allows arbitrary deterministic budgets and noise scales. The boundary
ties in any subsequential limit are null whenever the corresponding
coordinate ever carries noise.
-/

noncomputable section
namespace Rati.SLT.Phase.Pool

open Filter MeasureTheory ProbabilityTheory Topology Set Real SingularLearningTheory

variable {I J Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} [IsProbabilityMeasure Q]
  {Y : ℕ → Ω → J → ℝ} {Z : Ω' → J → ℝ}
  {a s : ℕ → J → ℝ}

/-- Some component clears each fixed margin with probability tending
to one. The component can depend on both the date and the sample. -/
def Wins (P : Measure Ω) [IsProbabilityMeasure P] (U : ℕ × Ω → J → ℝ) : Prop :=
  ∀ M : ℝ, ∀ᶠ x in inProbability P, ∃ j, M ≤ U x j

/-- A deterministic test on joint directions. Every open lower
orthant meeting the support must eventually admit a winning component
at its upper corner. The positive slack is essential for singular laws. -/
def Covers (S : Set (J → ℝ)) (a s : ℕ → J → ℝ) : Prop :=
  ∀ z ∈ S, ∀ δ : ℝ, 0 < δ → ∀ M : ℝ, ∀ᶠ n in atTop,
    ∃ j, M ≤ a n j + s n j * (z j + δ)

theorem Wins.covers [Finite J]
    (h : Wins P (fun x j => a x.1 j + s x.1 j * Y x.1 x.2 j))
    (ht : TendstoInDistribution Y atTop Z (fun _ => P) Q)
    (hs : ∀ᶠ n in atTop, ∀ j, 0 ≤ s n j) :
    Covers (Q.map Z).support a s := by
  intro z hz δ hδ M
  let U := {y : J → ℝ | ∀ j, y j < z j + δ}
  have ho : IsOpen U := by
    rw [show U = ⋂ j, {y : J → ℝ | y j < z j + δ} by ext; simp [U]]
    exact isOpen_iInter_of_finite fun j => isOpen_lt (continuous_apply _) continuous_const
  have hu : 0 < Q.map Z U := (Measure.mem_support_iff_forall _).mp hz U
    (ho.mem_nhds (show z ∈ U from fun _ => lt_add_of_pos_right _ hδ))
  have hl := ProbabilityMeasure.le_liminf_measure_open_of_tendsto ht.tendsto ho
  change Q.map Z U ≤ liminf (fun n => P.map (Y n) U) atTop at hl
  obtain ⟨r,hr,hr'⟩ := exists_between hu
  have hp := ENNReal.toReal_pos hr.ne' (hr'.trans_le le_top).ne
  filter_upwards [hs,eventually_lt_of_lt_liminf (u := fun n => P.map (Y n) U)
    (hr'.trans_le hl),eventually_inProbability.mp (h M) _ (half_pos hp)] with n hn hy hm
  rw [Measure.map_apply_of_aemeasurable (ht.forall_aemeasurable n) ho.measurableSet] at hy
  by_contra hh
  refine (half_lt_self hp).not_ge (((ENNReal.toReal_mono (measure_ne_top _ _) hy.le).trans
    (measureReal_mono ?_)).trans hm)
  rintro ω hw ⟨j,hj⟩
  exact hh ⟨j,hj.trans (add_le_add_right (mul_le_mul_of_nonneg_left
    ((show Y n ω ∈ U from hw) j).le (hn j)) _)⟩

/-- Include the zero-slope case, even the identically zero expression,
using the strict inequality convention. -/
private theorem normalize (b r : ℝ) (hr : 0 ≤ r) :
    ∃ u : ℝ, |u| ≤ 1 ∧ (r = 0 → |u| = 1) ∧
      ∀ y : ℝ, u + (1 - |u|) * y < 0 ↔ b + r * y < 0 := by
  rcases hr.eq_or_lt with he|hp
  · subst r
    by_cases hb : b < 0
    · exact ⟨-1,by norm_num,by norm_num,fun y => by simp [hb]⟩
    exact ⟨1,by norm_num,by norm_num,fun y => by simp [hb]⟩
  have hd : 0 < |b| + r := by positivity
  refine ⟨b / (|b| + r),?_,fun he => (hp.ne' he).elim,fun y => ?_⟩
  · rw [abs_div,abs_of_pos hd,div_le_iff₀ hd]
    linarith
  rw [abs_div,abs_of_pos hd,show 1 - |b| / (|b| + r) = r / (|b| + r) by field_simp; ring,
    div_mul_eq_mul_div,← add_div,div_lt_iff₀ hd,zero_mul]

private def closedBox (J : Type*) : Set ((J → ℝ) × (J → ℝ)) :=
  {x | ∀ j, x.2 j + (1 - |x.2 j|) * x.1 j ≤ 0}

private theorem closed_box : IsClosed (closedBox J) := by
  simp only [closedBox,ofPred_forall]
  apply isClosed_iInter
  intro j
  exact isClosed_le (by fun_prop) continuous_const

/-- Joint convergence with deterministic moving boundaries. -/
private theorem closed_null [Finite J]
    (ht : TendstoInDistribution Y atTop Z (fun _ => P) Q)
    {u : ℕ → J → ℝ} {v : J → ℝ} (hu : Tendsto u atTop (𝓝 v))
    (hz : ∀ᵐ ω ∂Q, (Z ω, v) ∉ closedBox J) :
    Tendsto (fun n => P.real {ω | (Y n ω,u n) ∈ closedBox J}) atTop (𝓝 0) := by
  let := Fintype.ofFinite J
  have hm : TendstoInMeasure P (fun n _ => u n) atTop (fun _ => v) :=
    (tendsto_inProbability_iff (f := fun x => u x.1)).mp (hu.comp horizon)
  have hh := ht.prodMk_of_tendstoInMeasure_const _ _ _ hm (fun _ => aemeasurable_const)
  have he : Q.map (fun ω => (Z ω, v)) (closedBox J) = 0 := by
    rw [Measure.map_apply_of_aemeasurable hh.aemeasurable_limit closed_box.measurableSet]
    simpa only [not_not,preimage] using ae_iff.mp hz
  have hl := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hh.tendsto
    (E := closedBox J) (measure_mono_null closed_box.frontier_subset he)
  change Tendsto (fun n => P.map (fun ω => (Y n ω,u n)) (closedBox J)) atTop
    (𝓝 (Q.map (fun ω => (Z ω, v)) (closedBox J))) at hl
  rw [he] at hl
  have hr := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hl
  rw [ENNReal.toReal_zero] at hr
  refine hr.congr fun n => ?_
  rw [Function.comp_apply,Measure.map_apply_of_aemeasurable (hh.forall_aemeasurable n)
    closed_box.measurableSet]
  rfl

omit [IsProbabilityMeasure Q] in
private theorem boundary_null [Finite J] {v : J → ℝ}
    (h : ∀ j, |v j| = 1 ∨ ∀ t : ℝ, Q {ω | Z ω j = t} = 0) :
    ∀ᵐ ω ∂Q, ∀ j, v j + (1 - |v j|) * Z ω j ≠ 0 := by
  refine ae_all_iff.mpr fun j => ?_
  by_cases he : |v j| = 1
  · refine ae_of_all _ fun ω => ?_
    rw [he,sub_self,zero_mul,add_zero]
    exact fun h => by simp [h] at he
  have hp : 1 - |v j| ≠ 0 := sub_ne_zero.mpr (Ne.symm he)
  have ha : ∀ᵐ ω ∂Q, Z ω j ≠ -v j / (1 - |v j|) := by
    simpa only [ae_iff,ne_eq,not_not] using (h j).resolve_left he _
  filter_upwards [ha] with ω hω hz
  exact hω ((eq_div_iff hp).mpr (by linarith))

omit [IsProbabilityMeasure Q] in
private theorem Covers.limit [Finite J] {u : ℕ → J → ℝ} {v : J → ℝ}
    (hc : Covers (Q.map Z).support a s)
    (hm : AEMeasurable Z Q)
    (hn : ∀ j, (∀ n, s n j = 0) ∨ ∀ t : ℝ, Q {ω | Z ω j = t} = 0)
    (M : ℝ) (hu : ∀ n j, |u n j| ≤ 1 ∧ (s n j = 0 → |u n j| = 1) ∧
      ∀ y : ℝ, u n j + (1 - |u n j|) * y < 0 ↔ a n j - M + s n j * y < 0)
    {r : ℕ → ℕ} (hr : Tendsto r atTop atTop) (hv : Tendsto (u ∘ r) atTop (𝓝 v)) :
    ∀ᵐ ω ∂Q, (Z ω, v) ∉ closedBox J := by
  have hb : ∀ j, |v j| = 1 ∨ ∀ t : ℝ, Q {ω | Z ω j = t} = 0 := by
    intro j
    rcases hn j with h|h
    · left
      have hl := ((tendsto_pi_nhds.mp hv) j).abs
      exact tendsto_nhds_unique hl (tendsto_const_nhds.congr fun n =>
        ((hu (r n) j).2.1 (h _)).symm)
    exact .inr h
  have hs : ∀ᵐ ω ∂Q, Z ω ∈ (Q.map Z).support :=
    ae_of_ae_map hm Measure.support_mem_ae
  filter_upwards [hs,boundary_null hb] with ω hz hw hbad
  have hlt (j) : v j + (1 - |v j|) * Z ω j < 0 := lt_of_le_of_ne (hbad j) (hw j)
  have hh : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ j, v j + (1 - |v j|) * (Z ω j + δ) < 0 := by
    refine eventually_all.mpr fun j => ?_
    have hl : Continuous (fun δ : ℝ => v j + (1 - |v j|) * (Z ω j + δ)) := by fun_prop
    exact (hl.continuousWithinAt (x := 0) (s := Ioi 0)).eventually_lt_const
      (by simpa using hlt j)
  obtain ⟨δ,huδ,hδ⟩ := (hh.and self_mem_nhdsWithin).exists
  have he : ∀ᶠ n in atTop, ∀ j, u (r n) j + (1 - |u (r n) j|) * (Z ω j + δ) < 0 := by
    refine eventually_all.mpr fun j => ?_
    have ht := tendsto_pi_nhds.mp hv j
    exact (ht.add ((tendsto_const_nhds.sub ht.abs).mul_const _)).eventually_lt_const (huδ j)
  obtain ⟨n,hh',j,hj⟩ := (he.and (hr.eventually (hc _ hz δ hδ M))).exists
  have hf := (hu (r n) j).2.2 _ |>.mp (hh' j)
  linarith

/-- This direction requires no independence, Gaussianity, or density
on the whole vector. Atomless marginals where the noise is active
suffice, even for perfectly opposite fluctuations. -/
theorem Covers.wins [Finite J] (hc : Covers (Q.map Z).support a s)
    (ht : TendstoInDistribution Y atTop Z (fun _ => P) Q)
    (hs : ∀ n j, 0 ≤ s n j)
    (hn : ∀ j, (∀ n, s n j = 0) ∨ ∀ t : ℝ, Q {ω | Z ω j = t} = 0) :
    Wins P (fun x j => a x.1 j + s x.1 j * Y x.1 x.2 j) := by
  intro M
  choose u hu using fun n j => normalize (a n j - M) (s n j) (hs n j)
  suffices he : Tendsto (fun n => P.real {ω | (Y n ω,u n) ∈ closedBox J}) atTop (𝓝 0) by
    refine eventually_inProbability.mpr fun ε hε => ?_
    filter_upwards [he.eventually_le_const hε] with n hn'
    refine (measureReal_mono ?_).trans hn'
    intro ω hw j
    refine ((hu n j).2.2 _ |>.mpr ?_).le
    have hh : a n j + s n j * Y n ω j < M := lt_of_not_ge fun h => hw ⟨j,h⟩
    linarith
  refine Filter.tendsto_of_subseq_tendsto fun ns hns => ?_
  have hk : ∀ n, (u ∘ ns) n ∈ Icc (-1 : J → ℝ) 1 := by
    intro n
    exact ⟨fun j => (abs_le.mp (hu (ns n) j).1).1,fun j => (abs_le.mp (hu (ns n) j).1).2⟩
  obtain ⟨v,_,ms,hms,hv⟩ := isCompact_Icc.tendsto_subseq hk
  let r := ns ∘ ms
  have hr : Tendsto r atTop atTop := hns.comp hms.tendsto_atTop
  have htr : TendstoInDistribution (Y ∘ r) atTop Z (fun _ => P) Q :=
    ⟨fun n => ht.forall_aemeasurable (r n),ht.aemeasurable_limit,ht.tendsto.comp hr⟩
  exact ⟨ms,closed_null htr (u := u ∘ r) hv
    (hc.limit ht.aemeasurable_limit hn M hu hr hv)⟩

theorem wins_iff [Finite J]
    (ht : TendstoInDistribution Y atTop Z (fun _ => P) Q)
    (hs : ∀ n j, 0 ≤ s n j)
    (hn : ∀ j, (∀ n, s n j = 0) ∨ ∀ t : ℝ, Q {ω | Z ω j = t} = 0) :
    Wins P (fun x j => a x.1 j + s x.1 j * Y x.1 x.2 j) ↔
      Covers (Q.map Z).support a s :=
  ⟨fun h => h.covers ht (Eventually.of_forall hs),fun h => h.wins ht hs hn⟩

section Remainders

variable [Finite J] [Nonempty J] {U V : ℕ × Ω → J → ℝ}

theorem Wins.transfer (h : Wins P U) (ht : ∀ j, Tight P (fun x => U x j - V x j)) :
    Wins P V := by
  intro M
  refine eventually_inProbability.mpr fun ε hε => ?_
  obtain ⟨K,hK⟩ := Tight.uniform ht (half_pos hε)
  filter_upwards [eventually_inProbability.mp (h (M + K)) _ (half_pos hε),hK] with n hn hb
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add hn hb).trans_eq (add_halves ε)))
  intro ω hω
  by_contra he
  simp only [mem_union,mem_ofPred_eq,not_or,not_not] at he
  obtain ⟨⟨j,hj⟩,he⟩ := he
  exact hω ⟨j,by linarith [(abs_le.mp (he j)).2]⟩

theorem wins_congr (ht : ∀ j, Tight P (fun x => U x j - V x j)) :
    Wins P U ↔ Wins P V :=
  ⟨fun h => h.transfer ht,fun h => h.transfer fun j => by
    simpa only [neg_sub] using (ht j).neg⟩

end Remainders

section Energy

variable [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
  (F : ℕ × Ω → I → ℝ) (G : ℕ × Ω → J → ℝ) (d : ℕ → ℝ)

/-- An arbitrary deterministic log budget for the second family.
The quantifier order matters. Every denominator component must be
beaten, but a single leading numerator component need not exist. -/
theorem total_iff :
    Tendsto (fun x => d x.1 + totalEnergy (F x) - totalEnergy (G x))
      (inProbability P) atTop ↔
    ∀ i, Wins P (fun x j => d x.1 + F x i - G x j) := by
  constructor
  · intro ht i M
    filter_upwards [ht.eventually_ge_atTop (M + log (Fintype.card J))] with x hx
    obtain ⟨j,hj⟩ := exists_leader (G x)
    exact ⟨j,by linarith [hj.bound,totalEnergy_le (F x) i]⟩
  intro h
  refine tendsto_atTop.mpr fun M => ?_
  filter_upwards [eventually_all.mpr fun i => h i (M + log (Fintype.card I))] with x hx
  obtain ⟨i,hi⟩ := exists_leader (F x)
  obtain ⟨j,hj⟩ := hx i
  linarith [hi.bound,totalEnergy_le (G x) j]

/-- Exponential amplification includes the unamplified comparison
when d is identically zero. -/
theorem ratio_iff :
    Tendsto (fun x => exp (d x.1) * evidenceRatio (F x) (G x)) (inProbability P) atTop ↔
    ∀ i, Wins P (fun x j => d x.1 + F x i - G x j) := by
  rw [← total_iff]
  simp only [evidenceRatio,← exp_add,← add_sub_assoc]
  exact ⟨fun h => by simpa only [Function.comp_def,log_exp] using tendsto_log_atTop.comp h,
    fun h => tendsto_exp_atTop.comp h⟩

end Energy

variable {X : Type*} [MeasurableSpace X] {q : Measure X}
  {Xs : ℕ → Ω → X} {f : J → X → ℝ}

/-- All linear relations holding almost surely for a single centered
observation, imposed on vectors in the finite comparison space. -/
def directions [Fintype J] (q : Measure X) (f : J → X → ℝ) : Set (J → ℝ) :=
  {z | ∀ w : J → ℝ, (∀ᵐ x ∂q, ∑ j, w j * f j x = 0) → ∑ j, w j * z j = 0}

theorem zero_mem [Fintype J] : 0 ∈ directions q f := fun _ _ => by simp

theorem directions_smul [Fintype J] {z : J → ℝ} (hz : z ∈ directions q f) (c : ℝ) :
    c • z ∈ directions q f := by
  intro w hw
  simp only [Pi.smul_apply,smul_eq_mul,mul_left_comm _ c,← Finset.mul_sum,hz w hw,mul_zero]

/-- The iid fluctuation for a family of centered statistics. -/
def fluctuation (f : J → X → ℝ) (Xs : ℕ → Ω → X) (n : ℕ) (ω : Ω) (j : J) :=
  (√n)⁻¹ * ∑ i ∈ Finset.range n, f j (Xs i ω)

open scoped Classical in
/-- A deterministic coordinate has no slack. In particular, lack of
stochastic noise does not change the test for a tie in log penalties. -/
def loading (q : Measure X) (f : J → X → ℝ) (b : ℕ → ℝ) (n : ℕ) (j : J) : ℝ :=
  if f j =ᵐ[q] 0 then 0 else |b n| * √n

omit [IsProbabilityMeasure P] in
theorem loading_ae (hiid : IsIIDSample q Xs P) (b : ℕ → ℝ) (j : J) :
    ∀ᵐ ω ∂P, ∀ n, loading q f b n j * fluctuation f Xs n ω j =
      |b n| * √n * fluctuation f Xs n ω j := by
  by_cases hz : f j =ᵐ[q] 0
  · have he : ∀ᵐ ω ∂P, ∀ i, f j (Xs i ω) = 0 := ae_all_iff.mpr fun i =>
      (hiid.measurePreserving i).quasiMeasurePreserving.ae hz
    filter_upwards [he] with ω hw n
    simp [fluctuation,hw]
  simp [loading,hz]

theorem loading_nonneg (b : ℕ → ℝ) (n : ℕ) (j : J) : 0 ≤ loading q f b n j := by
  unfold loading
  split <;> positivity

open Coordinates in
/-- Evaluate the vendored empirical process at all coordinate vectors
of a centered finite family. -/
theorem fluctuation_limit [Fintype J] (hc : ∀ j, ∫ x, f j x ∂q = 0)
    (E : EmpiricalProcessLimit q (fun x (w : range (point (I := J))) => linear f x w)
      Xs P Q) :
    TendstoInDistribution (fluctuation f Xs) atTop
      (fun ω j => E.Ψlim ω (atIndex j)) (fun _ => P) Q := by
  let ev (u : C(range (point (I := J)), ℝ)) (j : J) := u (atIndex j)
  have hm : Continuous ev := continuous_pi fun i => continuous_eval_const _
  refine (E.tendsto.continuous_comp hm).congr (fun n => ?_) EventuallyEq.rfl
  filter_upwards [E.Ψ_ae_eq n] with ω hw
  ext j
  simp only [Function.comp_apply,ev,hw,empiricalProcess,atIndex_apply,hc,sub_zero,fluctuation]

section Cancellation

open Rati.Learning
variable [Fintype J]

/-- Almost surely, a single observation satisfies *all* its linear
relations at once, including uncountably many of them. -/
theorem ae_directions : ∀ᵐ x ∂q, (fun j => f j x) ∈ directions q f := by
  let K := {w : J → ℝ | ∀ᵐ x ∂q, ∑ j, w j * f j x = 0}
  obtain ⟨s,hs,hc,hd⟩ := (TopologicalSpace.IsSeparable.of_separableSpace K)
    |>.exists_countable_dense_subset
  have : Countable s := hc
  have ha (w : s) : ∀ᵐ x ∂q, ∑ j, w.val j * f j x = 0 := hs w.property
  filter_upwards [ae_all_iff.mpr ha] with x hx w hw
  have h : IsClosed {v : J → ℝ | ∑ j, v j * f j x = 0} :=
    isClosed_eq (by fun_prop) continuous_const
  exact (h.closure_subset_iff.mpr (fun v hv => hx ⟨v,hv⟩)) (hd hw)

theorem directions_convex : Convex ℝ (directions q f) := by
  intro z hz y hy a b _ _ _ w hw
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,mul_left_comm _ a,
    mul_left_comm _ b,Finset.sum_add_distrib,← Finset.mul_sum,hz w hw,hy w hw,mul_zero,add_zero]

/-- A convex combination of *nonconstant* centered contrasts
vanishes. A duplicate reference alone cannot witness cancellation. -/
def Cancels (q : Measure X) (f : J → X → ℝ) : Prop :=
  ∃ w : ProbDist J ℝ, (∀ j, f j =ᵐ[q] 0 → w j = 0) ∧
    ∀ᵐ x ∂q, ∑ j, w j * f j x = 0

/-- Cancellation is the only way to exclude a direction strictly
adverse to every noisy coordinate. The support is allowed to be
a proper linear subspace of any dimension. -/
theorem cancels_iff :
    Cancels q f ↔ ∀ z ∈ directions q f, ∃ j, ¬ f j =ᵐ[q] 0 ∧ 0 ≤ z j := by
  classical
  constructor
  · rintro ⟨w,hw,he⟩ z hz
    by_contra! h
    have hh (j) (hj : 0 < w j) : w j * z j < 0 :=
      mul_neg_of_pos_of_neg hj (h j fun hj' => hj.ne' (hw j hj'))
    obtain ⟨j,hj⟩ : ∃ j, 0 < w j := by
      by_contra! hn
      have hl := Finset.sum_nonpos (s := Finset.univ) fun i _ => hn i
      rw [w.sum_eq_one] at hl
      exact one_pos.not_ge hl
    refine (hz w he).not_lt (Finset.sum_neg' (fun i _ => ?_) ⟨j,Finset.mem_univ _,hh j hj⟩)
    rcases (w.nonneg i).eq_or_lt with hi|hi
    · simp [← hi]
    exact (hh i hi).le
  intro hc
  let U := {z : J → ℝ | ∀ j, ¬ f j =ᵐ[q] 0 → z j < 0}
  have ho : IsOpen U := by
    simp only [U,ofPred_forall]
    exact isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun _ =>
      isOpen_lt (continuous_apply j) continuous_const
  have hv : Convex ℝ U := by
    intro z hz y hy a b ha hb hab j hj
    change a * z j + b * y j < 0
    rcases ha.eq_or_lt with h|h
    · subst a
      simp only [zero_add] at hab
      simpa [hab] using hy j hj
    exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg h (hz j hj))
      (mul_nonpos_of_nonneg_of_nonpos hb (hy j hj).le)
  have hd : Disjoint U (directions q f) := disjoint_left.mpr fun z hu hz => by
    obtain ⟨j,hj,hj'⟩ := hc z hz
    exact hj'.not_gt (hu j hj)
  obtain ⟨L,r,hL,hr⟩ := geometric_hahn_banach_open hv ho directions_convex hd
  have hr' : r ≤ 0 := by simpa using hr _ zero_mem
  have hle (z : J → ℝ) (hz : ∀ j, ¬ f j =ᵐ[q] 0 → z j ≤ 0) : L z ≤ r := by
    let g (t : ℝ) := z - t • (1 : J → ℝ)
    have ht : Tendsto (L ∘ g) (𝓝[>] 0) (𝓝 (L z)) := by
      have hg : Continuous g := by unfold g; fun_prop
      simpa [g] using (L.continuous.comp hg).continuousWithinAt
        (s := Ioi (0 : ℝ)) (x := 0) |>.tendsto
    refine le_of_tendsto ht ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    refine (hL (g t) ?_).le
    intro j hj
    simpa [g] using sub_neg.mpr ((hz j hj).trans_lt ht)
  have hr₀ : 0 ≤ r := by simpa using hle 0 fun _ _ => le_rfl
  have hh (z : J → ℝ) (hz : z ∈ directions q f) : L z = 0 := by
    have hl := hr _ (directions_smul hz (-1))
    simp only [neg_one_smul,map_neg] at hl
    exact le_antisymm (by linarith) (hr₀.trans (hr z hz))
  let a (j : J) := L (Pi.single j 1)
  have hp (j) : 0 ≤ a j := by
    have h := (hle (-Pi.single j 1) (by
      intro i _
      simp only [Pi.neg_apply,Pi.single_apply]
      split <;> norm_num)).trans hr'
    simpa [a] using h
  have hz (j) (hj : f j =ᵐ[q] 0) : a j = 0 := by
    apply le_antisymm _ (hp _)
    refine (hle _ ?_).trans hr'
    intro i hi
    simp [show i ≠ j from fun he => hi (he.symm ▸ hj)]
  have hs : 0 < ∑ j, a j := by
    have h := (hL (-1) (fun _ _ => neg_one_lt_zero)).trans_le hr'
    rw [map_neg,Gaussian.dual_sum] at h
    simpa [a] using h
  refine ⟨⟨fun j => a j / ∑ i, a i,fun j => div_nonneg (hp j) hs.le,?_⟩,?_,?_⟩
  · rw [← Finset.sum_div,div_self hs.ne']
  · intro j hj
    simp [hz j hj]
  filter_upwards [ae_directions (f := f) (q := q)] with x hx
  have h := hh _ hx
  rw [Gaussian.dual_sum] at h
  change ∑ j, a j / (∑ i, a i) * f j x = 0
  simp only [div_mul_eq_mul_div,← Finset.sum_div,mul_comm (a _) (f _ x)]
  exact div_eq_zero_iff.mpr (.inl h)

/-- At every late date some single component has a large margin
in units of its own noise. Its identity may vary with the date. -/
def Clears (a s : ℕ → J → ℝ) : Prop :=
  ∀ M : ℝ, ∀ᶠ n in atTop, ∃ j, M * (1 + s n j) ≤ a n j

omit [Fintype J] in
theorem Clears.covers [Finite J] {S : Set (J → ℝ)} (h : Clears a s)
    (hs : ∀ n j, 0 ≤ s n j) : Covers S a s := by
  intro z _ δ _ M
  obtain ⟨R,hR,hr⟩ : ∃ R : ℝ, M ≤ R ∧ ∀ j, -(z j + δ) ≤ R :=
    ((eventually_ge_atTop M).and
      (eventually_all.mpr fun j => eventually_ge_atTop (-(z j + δ)))).exists
  filter_upwards [h R] with n hn
  obtain ⟨j,hj⟩ := hn
  exact ⟨j,by linarith [mul_le_mul_of_nonneg_left (hr j) (hs n j)]⟩

variable {b : ℕ → ℝ}

/-- Without cancellation, there is no third mechanism for success.
A rescaled adverse tilt simultaneously challenges all noisy models. -/
theorem Covers.cancel_or_clear (h : Covers (directions q f) a (loading q f b)) :
    Cancels q f ∨ Clears a (loading q f b) := by
  apply or_iff_not_imp_left.mpr
  rw [cancels_iff]
  intro hn
  push Not at hn
  obtain ⟨z,hz,hz'⟩ := hn
  intro M
  obtain ⟨t,ht⟩ : ∃ t : ℝ, ∀ j, ¬ f j =ᵐ[q] 0 → t * z j ≤ -M - 1 := by
    apply Eventually.exists (f := atTop)
    refine eventually_all.mpr fun j => ?_
    by_cases he : f j =ᵐ[q] 0
    · exact Eventually.of_forall fun _ h => (h he).elim
    have hu := tendsto_id.atTop_mul_const_of_neg (hz' j he)
    exact (hu.eventually_le_atBot _).mono fun _ h _ => h
  filter_upwards [h _ (directions_smul hz t) 1 one_pos M] with n hn
  obtain ⟨j,hj⟩ := hn
  refine ⟨j,?_⟩
  by_cases he : f j =ᵐ[q] 0
  · simpa [loading,he] using hj
  simp only [Pi.smul_apply,smul_eq_mul] at hj
  linarith [mul_le_mul_of_nonneg_left (ht j he) (loading_nonneg (q := q) (f := f) b n j)]

/-- Exact alternative when an arbitrarily small favorable tilt is
enough for each noisy component. This holds above the logarithmic
crossover at tied losses with any nonnegative budget. -/
theorem covers_iff_cancel_or_clear
    (ht : ∀ j, ¬ f j =ᵐ[q] 0 → ∀ δ : ℝ, 0 < δ →
      Tendsto (fun n => a n j + loading q f b n j * δ) atTop atTop) :
    Covers (directions q f) a (loading q f b) ↔
      Cancels q f ∨ Clears a (loading q f b) := by
  refine ⟨Covers.cancel_or_clear,?_⟩
  rintro (h|h)
  · intro z hz δ hδ M
    obtain ⟨j,hj,hz'⟩ := cancels_iff.mp h z hz
    filter_upwards [(ht j hj (z j + δ) (add_pos_of_nonneg_of_pos hz' hδ)).eventually_ge_atTop M]
      with n hn
    exact ⟨j,hn⟩
  exact h.covers (loading_nonneg b)

end Cancellation
end Rati.SLT.Phase.Pool

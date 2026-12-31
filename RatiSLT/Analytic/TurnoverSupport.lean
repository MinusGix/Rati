/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.LeaderSupport
import RatiSLT.Analytic.DilationLaw
import RatiSLT.Analytic.BudgetPassage

/-!
# Which revision costs occur?

An early and a short late block can have the same clear empirical
leader. If the late block has bounded internal excursions, that leader
is never displaced. Its normalized margin actually increases at the
terminal date. This transports the accumulated shortfall to a smaller
copy inside the same region. The contracting maps generate the entire
positive half-line from the large-shortfall theorem.

Together with absolute continuity this identifies the measure class
of the KL limit for an arbitrary finite ensemble with distinct optimal
references. Singular covariance, duplicate models, unrestricted
numbers of leaders and the absence of higher moments are all allowed.
-/

noncomputable section
namespace Rati.SLT.Phase.Basin.Ensemble

open MeasureTheory ProbabilityTheory Filter Topology Real Set SingularLearningTheory Function

open Learning Sequential Grid Sequential.Tail

variable {I X Ω : Type*} [Fintype I] [Nonempty I]
  [mx : MeasurableSpace X] [m : MeasurableSpace Ω]
  {q : Measure X} [IsProbabilityMeasure q] {P : Measure Ω} [IsProbabilityMeasure P]
  {Xs : ℕ → Ω → X} {hiid : IsIIDSample q Xs P}
  {G : X → I → ℝ} {b : ℕ → Ω → ProbDist I ℝ}
  {ν : ProbabilityMeasure (State I)}

namespace Grid

open Stream.LIL

section
omit [Nonempty I] [Fintype I]

/-- A common bound on within-block excursions at every sufficiently
late date. Only the ordinary second moment is needed. -/
theorem excursion {f : X → ℝ} (hf : Score q f) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 0 < n →
      (Stream.law q).real {z | ¬ ∀ l ≤ n, |total f l z| ≤ K * √n} ≤ ε := by
  have ht : Tendsto (fun x : ℝ => cross q f f / x^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide : 2 ≠ 0))
  obtain ⟨x,hx,h₁,h₂⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((ht.eventually_le_const (by norm_num : (0:ℝ) < 1/2)).and
      (ht.eventually_le_const (half_pos hε)))).exists
  refine ⟨2*x,by positivity,fun n hn => ?_⟩
  have he : n * cross q f f / (x * √n)^2 = cross q f f / x^2 := by
    rw [mul_pow,sq_sqrt (Nat.cast_nonneg _)]
    field_simp
  rw [mul_assoc]
  exact (hf.maximal (by positivity : 0 < x * √n) (he.trans_le h₁)).trans (by linarith)

omit [IsProbabilityMeasure q] [IsProbabilityMeasure P] in
theorem independent_data {E : Type*} [MeasurableSpace E] {n : ℕ} {Y : Ω → E}
    (hm : Measurable[past hiid n] Y) : IndepFun Y (Blocks.data Xs n) P := by
  let u (n : ℕ) : MeasurableSpace Ω := ⨆ j ∈ {j | n ≤ j}, MeasurableSpace.comap (Xs j) mx
  have hh : Indep (past hiid n) (u n) P :=
    indep_iSup_of_disjoint (fun j => (hiid.measurePreserving j).measurable.comap_le)
      hiid.indep (disjoint_left.mpr fun j hj hk => (show j < n from hj).not_ge hk)
  have he : Measurable[u n] (Blocks.data Xs n) := by
    let : MeasurableSpace Ω := u n
    exact Measurable.of_eval fun j =>
      measurable_iff_comap_le.mpr (le_iSup₂_of_le (n+j) (Nat.le_add_right n j) le_rfl)
  exact indep_of_indep_of_le hh hm.comap_le he.comap_le

end

variable {i : I} {h K : ℝ}

def calm (G : X → I → ℝ) (K : ℝ) (n : ℕ) :=
  {z | ∀ i, ∀ l ≤ n, |scores G Stream.obs l z i| ≤ K * √n}

omit [Nonempty I] [Fintype I] [IsProbabilityMeasure q] in
theorem FairScores.calm_measurable [Countable I] (hf : FairScores q G) (K n) :
    MeasurableSet (calm G K n) := by
  simp only [calm,Set.ofPred_forall]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun l =>
    MeasurableSet.iInter fun _ => measurableSet_le ?_ measurable_const
  simpa only [scores,Finset.sum_apply,total,Stream.obs] using
    (measurable_total (hf.coord i) l).abs

omit [Fintype I] in
theorem FairScores.calm [Finite I] (hf : FairScores q G) {ε : ℝ} (hε : 0 < ε) :
    ∃ K, ∀ n : ℕ, 0 < n → (Stream.law q).real (Grid.calm G K n)ᶜ ≤ ε := by
  let := Fintype.ofFinite I
  let r := ε / Fintype.card I
  have hr : 0 < r := by unfold r; positivity
  have hg (i : I) : Score q (fun x => G x i) := ⟨hf.coord i,hf.two i,hf.mean i⟩
  choose K _ hK using fun i => excursion (hg i) hr
  let L := Finset.univ.sup' Finset.univ_nonempty K
  refine ⟨L,fun n hn => ?_⟩
  let A i := {z | ¬ ∀ l ≤ n, |total (fun x => G x i) l z| ≤ K i * √n}
  have hs : (Grid.calm G L n)ᶜ ⊆ ⋃ i, A i := by
    intro z hz
    by_contra h
    apply hz
    intro i l hl
    have hi := not_not.mp (mt (fun hi : z ∈ A i => mem_iUnion.mpr ⟨i,hi⟩) h)
    have he := (hi l hl).trans
      (mul_le_mul_of_nonneg_right (Finset.le_sup' K (Finset.mem_univ _)) (sqrt_nonneg _))
    simpa only [Grid.scores,Finset.sum_apply,total,Stream.obs] using he
  refine (measureReal_mono hs).trans ((measureReal_iUnion_fintype_le A).trans ?_)
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hK i n hn)).trans ?_
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,r]
  apply le_of_eq
  field_simp

variable {b' : ℕ → (ℕ → X) → ProbDist I ℝ}

def favorable (q : Measure X) (G : X → I → ℝ) (i : I) (h K : ℝ)
    (b' : ℕ → (ℕ → X) → ProbDist I ℝ) (n : ℕ) :=
  state G Stream.obs b' n ⁻¹' ahead q G i h ∩ calm G K n

/-- When a clear lead is possible it can occur at the end of a
fresh block with bounded excursions throughout. -/
theorem Limit.favorable (hν : Limit q G ν) (hf : FairScores q G)
    (hb : Leader (Stream.iid q) G b')
    (hp : 0 < (ν : Measure (State I)) (ahead q G i h)) :
    ∃ (K c : ℝ), 0 < c ∧ ∀ᶠ n in atTop,
      c ≤ (Stream.law q).real (Grid.favorable q G i h K b' n) := by
  let A := ahead q G i h
  let p := (ν : Measure (State I)).real A
  have hh : 0 < p := ENNReal.toReal_pos hp.ne' (measure_ne_top _ _)
  have hx := Dilation.open_lower (hb.of_limit hf hν) (open_ahead ..)
    (half_pos hh).le (half_lt_self hh)
  obtain ⟨K,hK⟩ := hf.calm (half_pos (half_pos hh))
  refine ⟨K,p/2/2,half_pos (half_pos hh),?_⟩
  filter_upwards [hx,eventually_gt_atTop 0] with n hn hn'
  let F := Grid.favorable q G i h K b' n
  have hs : state G Stream.obs b' n ⁻¹' A ⊆ F ∪ (calm G K n)ᶜ := by
    intro z hz
    by_cases h : z ∈ calm G K n
    · exact .inl ⟨hz,h⟩
    exact .inr h
  have hl := hn.trans_le ((measureReal_mono hs).trans (measureReal_union_le _ _))
  linarith only [hl,hK n hn']

section Paths
omit [IsProbabilityMeasure q] [Nonempty I] mx m [Fintype I] [IsProbabilityMeasure P]

theorem split_scores (G : X → I → ℝ) (Xs : ℕ → Ω → X) (r n : ℕ) (ω : Ω) (i : I) :
    scores G Xs (r+n) ω i = scores G Xs r ω i +
      scores G Stream.obs n (Blocks.data Xs r ω) i := by
  simp only [scores,Finset.sum_apply,Finset.sum_range_add,Stream.obs,Blocks.data]

end Paths

section Dates
omit [IsProbabilityMeasure P] [IsProbabilityMeasure q] [Nonempty I] m

theorem gap {i j : I} {n : ℕ} {ω : Ω}
    (hn : 0 < n) (ha : state G Xs b n ω ∈ ahead q G i h)
    (hne : ¬ (fun x => G x i) =ᵐ[q] fun x => G x j) :
    h * √n < scores G Xs n ω i - scores G Xs n ω j := by
  have hx := ha j hne
  simp only [state,Prod.smul_fst,Pi.smul_apply,smul_eq_mul,← div_eq_inv_mul,← sub_div] at hx
  exact (lt_div_iff₀ (by positivity)).mp hx

theorem keep_lead {r t : ℕ} {ω : Ω} (hr : 0 < r) (hk : 2 * K * √t < h * √r)
    (ha : state G Xs b r ω ∈ ahead q G i h) (hz : Blocks.data Xs r ω ∈ calm G K t) :
    ∀ l ≤ t, ∀ j, ¬ (fun x => G x i) =ᵐ[q] (fun x => G x j) →
      scores G Xs (r+l) ω j < scores G Xs (r+l) ω i := by
  intro l hl j hj
  rw [split_scores,split_scores G Xs r l ω i]
  linarith only [gap hr ha hj,hk,(abs_le.mp (hz i l hl)).1,(abs_le.mp (hz j l hl)).2]

theorem widen {r t : ℕ} {ω : Ω} {e : ℝ} (hr : 0 < r) (ht : 0 < t)
    (he : e * √(↑(r + t) : ℝ) < h * (√r + √t))
    (ha : state G Xs b r ω ∈ ahead q G i h)
    (hz : state G Stream.obs b' t (Blocks.data Xs r ω) ∈ ahead q G i h) :
    state G Xs b (r+t) ω ∈ aheadClosed q G i e := by
  intro j hj
  simp only [state,Prod.smul_fst,Pi.smul_apply,smul_eq_mul,← div_eq_inv_mul,← sub_div]
  rw [le_div_iff₀ (by positivity),split_scores,split_scores G Xs r t ω j]
  linarith only [gap hr ha hj,gap ht hz hj,he]

end Dates

/-- The block estimate transfers null events for the limiting law
within each region of strict leadership. -/
theorem Limit.transfer (hν : Limit q G ν) (hf : FairScores q G)
    (hb : Leader (Stream.iid q) G b')
    (hm : ∀ n, Measurable[past (Stream.iid q) n] (state G Stream.obs b' n))
    (hh : 0 < h) (hp : 0 < (ν : Measure (State I)) (ahead q G i h)) :
    ∀ᶠ d in 𝓝[<] (1:ℝ), Dilation.Transfer (Stream.law q)
      (state G Stream.obs b') shortfall (ahead q G i h) d := by
  obtain ⟨K,c,hc,hw⟩ := hν.favorable hf hb hp
  filter_upwards [Dilation.dates hh (2*K)] with d hd
  obtain ⟨r,t,e,hr,ht,he,hs,hl⟩ := hd
  refine Dilation.Transfer.independent (t := id)
    (Z := fun n => Blocks.data Stream.obs (r n))
    (W := fun n => Grid.favorable q G i h K b' (t n)) hr tendsto_id hs hc
    (closed_ahead q G i e) (fun z hz j hj => he.trans_le (hz j hj))
    (fun n => Blocks.preserves (Stream.iid q) (r n)) (fun n => independent_data (hm (r n)))
    (fun n => ?_) (ht.eventually hw) ?_
  · have hm' := (hm (t n)).mono ((past (Stream.iid q)).le _) le_rfl
    exact (hm' (open_ahead ..).measurableSet).inter (hf.calm_measurable _ _)
  filter_upwards [hl,hr.eventually_gt_atTop 0,ht.eventually_gt_atTop 0] with n hn hr' ht'
  obtain ⟨heq,hk,he'⟩ := hn
  filter_upwards [hb.still] with ω hω ha hz
  have h₁ := hω i (r n) (t n) hr' (keep_lead hr' hk ha hz.2)
  have h₂ := widen (e := e) hr' ht' (by rw [heq]; exact he') ha hz.1
  rw [heq] at h₁ h₂
  exact ⟨h₂,h₁⟩

/-- Any genuine conflict gives a limiting shortfall law charging
every measurable subset of the positive half-line of positive
Lebesgue measure. -/
theorem Limit.positive (hν : Limit q G ν) (hf : FairScores q G)
    {i j : I} (hne : ¬ (fun x => G x i) =ᵐ[q] fun x => G x j) :
    volume.restrict (Ioi (0:ℝ)) ≪ (ν : Measure (State I)).map shortfall := by
  classical
  obtain ⟨u,hu,hb⟩ := pure_leader (Stream.iid q) hf.meas
  refine Dilation.positive (V := fun p : I × ℕ => ahead q G p.1 (1/(p.2+1)))
    (hb.of_limit hf hν) continuous_shortfall (hν.unbounded hf (Stream.iid q) hne)
    (fun p => open_ahead ..) ?_ ?_
  · filter_upwards [hν.cover hf (Stream.iid q)] with z hz
    obtain ⟨l,n,hn⟩ := hz
    exact ⟨(l,n),hn⟩
  · intro p hp
    exact hν.transfer hf hb (pure_state_past hu hf.meas) (by positivity) hp

end Grid

/-- Same null sets as Lebesgue measure restricted to the positive
axis. No smoothness or pointwise claims about a version of the
density are needed. -/
structure PositiveDensity (μ : Measure ℝ) : Prop where
  upper : μ ≪ volume.restrict (Ioi 0)
  lower : volume.restrict (Ioi 0) ≪ μ

namespace PositiveDensity

variable {μ : Measure ℝ} {d : ℝ} {x y : ℝ}

theorem pos (h : PositiveDensity μ) (hx : 0 ≤ x) (hy : x < y) :
    0 < μ (Ioo x y) := by
  by_contra! hn
  have he := h.lower (nonpos_iff_eq_zero.mp hn)
  rw [Measure.restrict_eq_self _ (s := Ioo x y) (t := Ioi 0) (fun _ hz => hx.trans_lt hz.1),
    Real.volume_Ioo] at he
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hy)).ne' he

theorem no_atoms (h : PositiveDensity μ) :
    μ ≪ volume := h.upper.trans Measure.absolutelyContinuous_restrict

/-- Positive coordinates related by a differentiable bijection
with differentiable inverse have the same measure class. -/
theorem transform (h : PositiveDensity μ) {f g : ℝ → ℝ} (hm : Measurable f)
    (hf : DifferentiableOn ℝ f (Ioi 0)) (hg : DifferentiableOn ℝ g (Ioi 0))
    (hp : MapsTo f (Ioi 0) (Ioi 0)) (hq : MapsTo g (Ioi 0) (Ioi 0))
    (hu : LeftInvOn g f (Ioi 0)) (hv : LeftInvOn f g (Ioi 0)) :
    PositiveDensity (μ.map f) := by
  refine ⟨?_,?_⟩
  · refine (h.upper.map hm).trans (Measure.AbsolutelyContinuous.mk fun A ha hz => ?_)
    rw [Measure.restrict_apply ha] at hz
    rw [Measure.map_apply hm ha,Measure.restrict_apply (hm ha)]
    refine measure_mono_null ?_ (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
      volume (hg.mono inter_subset_right) hz)
    exact fun x hx => ⟨f x,⟨hx.1,hp hx.2⟩,hu hx.2⟩
  · refine Measure.AbsolutelyContinuous.mk fun A ha hz => ?_
    rw [Measure.map_apply hm ha] at hz
    have hy := h.lower hz
    rw [Measure.restrict_apply (hm ha)] at hy
    rw [Measure.restrict_apply ha]
    refine measure_mono_null ?_ (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
      volume (hf.mono inter_subset_right) hy)
    exact fun y hy => ⟨g y,⟨by rw [mem_preimage,hv hy.2]; exact hy.1,hq hy.2⟩,hv hy.2⟩

theorem inverse_square (h : PositiveDensity μ) (hd : 0 < d) :
    PositiveDensity (μ.map (fun x => (d / x)^2)) := by
  have hh : ∀ x ∈ Ioi (0:ℝ), (id x : ℝ) ≠ 0 := fun _ hx => ne_of_gt hx
  refine h.transform (g := fun x => d / √x) (by fun_prop)
    ((differentiableOn_const d).div differentiableOn_id hh |>.pow 2)
    ((differentiableOn_const d).div (differentiableOn_id.sqrt hh)
      (fun x hx => (sqrt_pos_of_pos hx).ne'))
    (fun x hx => sq_pos_of_pos (div_pos hd hx)) (fun y hy => div_pos hd (sqrt_pos_of_pos hy)) ?_ ?_
  · intro x hx
    change 0 < x at hx
    dsimp only
    rw [sqrt_sq (by positivity : 0 ≤ d / x)]
    field_simp
  · intro x hx
    change 0 < x at hx
    dsimp only
    rw [div_div_cancel₀ hd.ne',sq_sqrt hx.le]

/-- Every positive-width interval inside the support has strictly
positive limiting probability. -/
theorem window {E : Type*} [MeasurableSpace E] {Q : Measure E} [IsProbabilityMeasure Q]
    {Y : ℕ → Ω → ℝ} {Z : E → ℝ} (ht : TendstoInDistribution Y atTop Z (fun _ => P) Q)
    (h : PositiveDensity (Q.map Z)) (hx : 0 ≤ x) (hy : x < y) :
    ∃ p, 0 < p ∧ Tendsto (fun n => P.real {ω | Y n ω ∈ Ioo x y}) atTop (𝓝 p) := by
  have hz : Q.map Z (frontier (Ioo x y)) = 0 := by
    rw [frontier_Ioo hy]
    apply h.no_atoms
    exact (Set.finite_singleton y |>.insert x).measure_zero _
  have hw := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' ht.tendsto hz
  change Tendsto (fun n => P.map (Y n) (Ioo x y)) atTop (𝓝 (Q.map Z (Ioo x y))) at hw
  have := (Measure.isProbabilityMeasure_map_iff ht.aemeasurable_limit).mpr
    (inferInstance : IsProbabilityMeasure Q)
  refine ⟨_,ENNReal.toReal_pos (h.pos hx hy).ne' (measure_ne_top _ _),
    ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hw).congr fun n => ?_⟩
  simp only [comp_apply,Measure.map_apply_of_aemeasurable
    (ht.forall_aemeasurable n) measurableSet_Ioo]
  rfl

end PositiveDensity

variable {D : I → Basin q} {a : I} {β d x y : ℝ}

/-- Exact measure class of the revision law. -/
theorem turnover_positive_density (hν : Limit q (optimalScores D a) ν)
    (hi : ∀ i, Integrable (D i).reference q)
    (h₂ : ∀ i, MemLp ((D i).contrast (D a)) 2 q)
    (hc : ∃ i, (D i).loss = (D a).loss ∧ ¬ (D i).reference =ᵐ[q] (D a).reference) :
    PositiveDensity ((ν : Measure (State I)).map shortfall) := by
  have hu := turnover_density hν (Stream.iid q) hi h₂ hc
  have hp := shortfall_positive hν (Stream.iid q) hi h₂ hc
  refine ⟨?_,?_⟩
  · have he := hu.restrict (Ioi 0)
    have hh : ∀ᵐ x ∂(ν : Measure (State I)).map shortfall, x ∈ Ioi 0 :=
      (ae_map_iff continuous_shortfall.measurable.aemeasurable measurableSet_Ioi).mpr hp
    rwa [Measure.restrict_eq_self_of_ae_mem hh] at he
  obtain ⟨i,hg,hne⟩ := hc
  refine hν.positive (fair_optimal _ _ hi h₂) (i := i) (j := a) fun h => hne ?_
  filter_upwards [h] with z hz
  simp only [optimalScores,payoff,tied_self,(mem_tied D a i).mpr hg,↓reduceIte] at hz
  change (D i).reference z - (D a).reference z =
    (D a).reference z - (D a).reference z at hz
  exact sub_left_inj.mp hz

/-- Exact measure class for the limiting duration in units of the
squared budget scale. -/
theorem budget_positive_density (hν : Limit q (optimalScores D a) ν)
    (hi : ∀ i, Integrable (D i).reference q)
    (h₂ : ∀ i, MemLp ((D i).contrast (D a)) 2 q)
    (hc : ∃ i, (D i).loss = (D a).loss ∧ ¬ (D i).reference =ᵐ[q] (D a).reference)
    (hd : 0 < d) :
    PositiveDensity ((ν : Measure (State I)).map (fun z => (d / shortfall z)^2)) := by
  have h := (turnover_positive_density hν hi h₂ hc).inverse_square hd
  rw [Measure.map_map (by fun_prop) continuous_shortfall.measurable] at h
  exact h

/-- Positive limiting probabilities of arbitrary rescaled cost and
passage windows. Neither distribution can miss an interval. -/
theorem revision_windows (D : I → Basin q) (a : I) (hiid : IsIIDSample q Xs P)
    (ha : ∀ i, (D a).loss ≤ (D i).loss)
    (hi : ∀ i, Integrable (D i).reference q)
    (h₂ : ∀ i, MemLp ((D i).contrast (D a)) 2 q) (hβ : 0 < β)
    (hc : ∃ i, (D i).loss = (D a).loss ∧ ¬ (D i).reference =ᵐ[q] (D a).reference)
    (hx : 0 ≤ x) (hy : x < y) :
    (∃ p, 0 < p ∧ Tendsto (fun n => P.real {ω | turnover D β Xs n ω ∈ Ioo x y})
      atTop (𝓝 p)) ∧
    (∀ {B : ℕ → Ω → ℝ} {s : ℕ → ℝ} {d : ℝ}, Budget.Target P B β s d →
      ∀ C : Passage.Choice 0, ∃ p, 0 < p ∧ Tendsto (fun n =>
        P.real {ω | Budget.duration C (movement D β Xs) B s n ω ∈ Ioo x y}) atTop (𝓝 p)) := by
  obtain ⟨ν,hν,_⟩ := revision_limit D a hiid ha hi h₂ hβ
  exact ⟨(turnover_positive_density hν hi h₂ hc).window
    (turnover_of_limit hν hiid ha hi h₂ hβ) hx hy,
    fun hb C => (budget_positive_density hν hi h₂ hc hb.pos).window
      (budget_limit hν hiid ha hi h₂ hβ hc hb C) hx hy⟩

end Rati.SLT.Phase.Basin.Ensemble

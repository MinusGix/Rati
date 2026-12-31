/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.PanelRisk
import RatiSLT.Phase.MarkedPanels

/-!
# Joint Gaussian and marked Poisson likelihoods

Fix the ordered list of reports outside the background support. The
rest of the panel has a local multinomial likelihood. Its shift can
be dependent on the entire vector of novel intensities. Average the
product of the two likelihoods over the hidden state.

Joint weak convergence of the local parameters suffices. No moment
bounds on either latent component are required. In particular, the
singular boundary of a probability simplex is allowed.
-/

noncomputable section
namespace Rati.SLT.Phase.Panel.Marks

open Filter Topology MeasureTheory ProbabilityTheory Real Set Function
open Rati.Learning Local

variable {Ω Ω' Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} [IsProbabilityMeasure Q]
  [Fintype Y] {p : ProbDist Y ℝ} {m k : ℕ}
  {D O : ℕ → Source P Y} {N : ℕ → ℕ} {U V : Ω' → Y → ℝ}

/-- Conditional ordinary row O, unconditional panel row D. The
intensities use the full panel length. -/
def parameters (D O : ℕ → Source P Y) (p : ProbDist Y ℝ) (N : ℕ → ℕ)
    (n : ℕ) (ω : Ω) :=
  (intensity p (N n) (D n) ω, shifts O p N n ω)

structure Law (D O : ℕ → Source P Y) (p : ProbDist Y ℝ) (N : ℕ → ℕ)
    (Q : Measure Ω') [IsProbabilityMeasure Q] (U V : Ω' → Y → ℝ) : Prop where
  grows : Tendsto N atTop atTop
  support : ∀ᶠ n in atTop, ∀ᵐ ω ∂P, Same p ((O n).row ω)
  split : ∀ᶠ n in atTop, ∀ᵐ ω ∂P, ordinary p ((D n).row ω) =
    (1 - total (rare p ((D n).row ω))) • ((O n).row ω).prob
  limit : TendstoInDistribution (parameters D O p N) atTop (fun ω => (U ω, V ω)) (fun _ => P) Q

theorem Law.background (h : Law D O p N Q U V) : LocalLaw O p N Q V :=
  ⟨h.grows, h.support, h.limit.continuous_comp (g := Prod.snd) continuous_snd⟩

theorem Law.marks (h : Law D O p N Q U V) :
    TendstoInDistribution (fun n => intensity p (N n) (D n)) atTop U (fun _ => P) Q :=
  h.limit.continuous_comp (g := Prod.fst) continuous_fst

theorem remainder_grows {J : Type*} {l : Filter J} {M : J → ℕ}
    (h : Tendsto M l atTop) (k : ℕ) : Tendsto (fun x => M x - k) l atTop := by
  refine tendsto_atTop.mpr fun b => ?_
  filter_upwards [h.eventually_ge_atTop (b+k)] with x hx
  omega

/-- The number of ordinary observations is the panel length minus
the number of marks. -/
def remaining (k m : ℕ) := √(m-k:ℕ) / √m

theorem remaining_limit {J : Type*} {l : Filter J} {M : J → ℕ}
    (h : Tendsto M l atTop) (k : ℕ) :
    Tendsto (fun x => remaining k (M x)) l (𝓝 1) := by
  have hn : Tendsto (fun x => (M x:ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp h
  have ht := (((tendsto_const_nhds (x := (k:ℝ))).div_atTop hn).const_sub 1).sqrt
  rw [sub_zero, sqrt_one] at ht
  refine ht.congr' ?_
  filter_upwards [h.eventually_ge_atTop k, hn.eventually_gt_atTop 0] with x hx hp
  rw [remaining, ← sqrt_div' _ hp.le, Nat.cast_sub hx, sub_div, div_self hp.ne']

def term (p : ProbDist Y ℝ) (m : ℕ) (u : Fin k → Y) (z : Y → ℝ)
    (a : (Y → ℝ) × (Y → ℝ)) :=
  finiteWeight m a.1 u * likelihood p (m-k) z (remaining k m • a.2)

def kernel (p : ProbDist Y ℝ) (u : Fin k → Y) (z : Y → ℝ)
    (a : (Y → ℝ) × (Y → ℝ)) :=
  weight a.1 u * gaussian p z a.2

theorem term_measurable (p : ProbDist Y ℝ) (u : Fin k → Y) (m : ℕ) :
    Measurable (uncurry (term p m u)) := by
  unfold uncurry term likelihood cell envelope
  have h₁ := (continuous_finiteWeight m u).measurable
  refine Measurable.mul (h₁.comp (measurable_fst.comp measurable_snd)) ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  fun_prop

theorem kernel_continuous (p : ProbDist Y ℝ) (u : Fin k → Y) :
    Continuous (uncurry (kernel p u)) := by
  unfold uncurry kernel gaussian limitCell
  refine Continuous.mul ((continuous_weight u).comp continuous_snd.fst) ?_
  fun_prop

theorem term_at (p : ProbDist Y ℝ) (u : Fin k → Y) (m : ℕ) (z : Y → ℝ) :
    Measurable (term p m u z) := by
  have hh : Measurable (fun a : (Y → ℝ) × (Y → ℝ) => (z, a)) := by fun_prop
  have he := (term_measurable p u m).comp hh
  simpa only [comp_def, uncurry] using he

theorem kernel_at (p : ProbDist Y ℝ) (u : Fin k → Y) (z : Y → ℝ) :
    Continuous (kernel p u z) := by
  have hh : Continuous (fun a : (Y → ℝ) × (Y → ℝ) => (z, a)) := by fun_prop
  have he := (kernel_continuous p u).comp hh
  simpa only [comp_def, uncurry] using he

theorem term_bound (p : ProbDist Y ℝ) (u : Fin k → Y) (m : ℕ) (z : Y → ℝ) (a) :
    term p m u z a ∈ Icc (0:ℝ) (exp (envelope p z)) := by
  have hp : 0 ≤ likelihood p (m-k) z (remaining k m • a.2) := (exp_pos _).le
  exact ⟨mul_nonneg (finiteWeight_mem _ _ _).1 hp,
    (mul_le_of_le_one_left hp (finiteWeight_mem _ _ _).2).trans (likelihood_bound ..)⟩

theorem kernel_bound (p : ProbDist Y ℝ) (u : Fin k → Y) (z : Y → ℝ) (a) :
    kernel p u z a ∈ Icc (0:ℝ) (exp (envelope p z)) := by
  have hp : 0 ≤ gaussian p z a.2 := (exp_pos _).le
  exact ⟨mul_nonneg (weight_mem _ _).1 hp,
    (mul_le_of_le_one_left hp (weight_mem _ _).2).trans (gaussian_bound ..)⟩

theorem term_limit {J : Type*} {l : Filter J} {M : J → ℕ}
    {z : J → Y → ℝ} {a : J → (Y → ℝ) × (Y → ℝ)} {d : Y → ℝ} {c}
    (p : ProbDist Y ℝ) (u : Fin k → Y) (hm : Tendsto M l atTop)
    (hz : Tendsto z l (𝓝 d)) (ha : Tendsto a l (𝓝 c)) :
    Tendsto (fun x => term p (M x) u (z x) (a x)) l (𝓝 (kernel p u d c)) := by
  have ht := (remaining_limit hm k).smul ((continuous_snd.tendsto c).comp ha)
  rw [one_smul] at ht
  exact (weight_limit hm ((continuous_fst.tendsto c).comp ha) u).mul
    (likelihood_limit p (remainder_grows hm k) hz ht)

def marginal (D O : ℕ → Source P Y) (p : ProbDist Y ℝ) (N : ℕ → ℕ)
    (u : Fin k → Y) (n : ℕ) (z : Y → ℝ) :=
  ∫ ω, term p (N n) u z (parameters D O p N n ω) ∂P

/-- Joint limiting density at the ordered marks u and Gaussian
background statistic z. No independence of the latent signals. -/
def density (p : ProbDist Y ℝ) (Q : Measure Ω') (U V : Ω' → Y → ℝ)
    (u : Fin k → Y) (z : Y → ℝ) :=
  ∫ ω, kernel p u z (U ω, V ω) ∂Q

theorem Law.marginal_measurable (h : Law D O p N Q U V) (u : Fin k → Y) (n : ℕ) :
    Measurable (marginal D O p N u n) :=
  measurable_average (term_measurable p u (N n)) (h.limit.forall_aemeasurable n)

theorem Law.density_measurable (h : Law D O p N Q U V) (u : Fin k → Y) :
    Measurable (density p Q U V u) :=
  measurable_average (kernel_continuous p u).measurable h.limit.aemeasurable_limit

theorem Law.marginal_limit (h : Law D O p N Q U V) (u : Fin k → Y) (d : Y → ℝ) :
    Tendsto (uncurry (marginal D O p N u)) (atTop ×ˢ 𝓝 d) (𝓝 (density p Q U V u d)) := by
  refine tendsto_iff_seq_tendsto.mpr fun x hx => ?_
  let j := Prod.fst ∘ x
  let z := Prod.snd ∘ x
  have hj : Tendsto j atTop atTop := tendsto_fst.comp hx
  have hz : Tendsto z atTop (𝓝 d) := tendsto_snd.comp hx
  let g (n : ℕ) := term p (N (j n)) u (z n)
  let a := fun ω => (U ω, V ω)
  have hw : TendstoInDistribution (fun n => g n ∘ parameters D O p N (j n)) atTop
      (kernel p u d ∘ a) (fun _ => P) Q := by
    refine moving_map (C := univ) (g := g) (G := kernel p u d) (subsequence h.limit hj)
      (fun _ => .of_forall fun _ => trivial)
      (fun n => term_at p u (N (j n)) (z n))
      ((kernel_at p u d).measurable.comp_aemeasurable h.limit.aemeasurable_limit) ?_
    refine .of_forall fun _ => ?_
    rw [nhdsWithin_univ]
    exact term_limit p u ((h.grows.comp hj).comp tendsto_fst) (hz.comp tendsto_fst) tendsto_snd
  have hm := lt_add_one (exp (envelope p d))
  refine bounded_mean hw ((exp_pos _).le.trans hm.le) ?_
    (fun ω => ⟨(kernel_bound p u d (a ω)).1, (kernel_bound p u d (a ω)).2.trans hm.le⟩)
  filter_upwards [(((envelope_continuous p).tendsto _).comp hz).rexp.eventually_lt_const hm]
    with n hn ω
  exact ⟨(term_bound ..).1, (term_bound ..).2.trans hn.le⟩

/-- The actual integrated panel likelihood on each stratum. -/
theorem Law.block (h : Law D O p N Q U V) (u : Fin k → Y) :
    ∀ᶠ n in atTop, ∀ w : Fin (N n-k) → Y, grouped p (D n) (N n) u w =
      p.iid (N n-k) w * marginal D O p N u n (histogram p w) := by
  filter_upwards [h.split, h.support, h.grows.eventually_gt_atTop k] with n hs ho hn w
  have hm : 0 < N n := lt_of_le_of_lt (Nat.zero_le _) hn
  rw [grouped_eq p _ _ hs hm, marginal, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ho] with ω hw
  have ht : remaining k (N n) • shifts O p N n ω = drift p ((O n).row ω) (N n-k) := by
    ext y
    rw [Pi.smul_apply, smul_eq_mul, remaining, shifts, drift, drift, ← mul_assoc,
      div_mul_cancel₀ _ (by positivity)]
  simp only [term, parameters, ht]
  rw [mul_left_comm (p.iid _ w), finite_likelihood hw (Nat.sub_pos_of_lt hn)]

omit [IsProbabilityMeasure P] in
theorem marginal_nonneg (D O : ℕ → Source P Y) (p : ProbDist Y ℝ) (N : ℕ → ℕ)
    (u : Fin k → Y) (n : ℕ) (z : Y → ℝ) : 0 ≤ marginal D O p N u n z :=
  integral_nonneg fun _ => (term_bound ..).1

theorem density_nonneg (p : ProbDist Y ℝ) (Q : Measure Ω') (U V : Ω' → Y → ℝ)
    (u : Fin k → Y) (z : Y → ℝ) : 0 ≤ density p Q U V u z :=
  integral_nonneg fun _ => (kernel_bound ..).1

theorem Law.integrable_weight (h : Law D O p N Q U V) (u : Fin k → Y) :
    Integrable (fun ω => weight (U ω) u) Q := by
  refine .of_bound (((continuous_weight u).measurable.comp_aemeasurable
    h.marks.aemeasurable_limit).aestronglyMeasurable) 1 (.of_forall fun ω => ?_)
  rw [Real.norm_of_nonneg (weight_mem _ _).1]
  exact (weight_mem _ _).2

variable [MeasurableSpace Y] [MeasurableSingletonClass Y]
  {α : Type*} [MeasurableSpace α] {R : Measure α} [IsProbabilityMeasure R]
  {Z : α → Y → ℝ}

omit [IsProbabilityMeasure P] in
theorem integrable_marginal (D O : ℕ → Source P Y) (p : ProbDist Y ℝ)
    (N : ℕ → ℕ) (u : Fin k → Y) (n : ℕ) :
    Integrable (fun x => marginal D O p N u n (noise p (N n-k) x)) (nullLaw p) := by
  let f (w : Fin (N n-k) → Y) := marginal D O p N u n (histogram p w)
  exact ((word_law p (N n-k)).integrable_comp
    (measurable_of_countable f).aestronglyMeasurable).mpr .of_finite

omit [MeasurableSpace Y] [MeasurableSingletonClass Y] in
theorem Law.mass_limit (h : Law D O p N Q U V) (u : Fin k → Y) :
    Tendsto (fun n => ∫ ω, finiteWeight (N n) (intensity p (N n) (D n) ω) u ∂P)
      atTop (𝓝 (∫ ω, weight (U ω) u ∂Q)) := by
  let f := fun n a => finiteWeight (N n) a u
  have ht := moving_map (C := univ) (g := f) (G := fun a => weight a u) h.marks
    (fun _ => .of_forall fun _ => trivial) (fun n => (continuous_finiteWeight _ _).measurable)
    ((continuous_weight _).measurable.comp_aemeasurable h.marks.aemeasurable_limit)
    (.of_forall fun ω => by
      rw [nhdsWithin_univ]
      exact weight_limit (h.grows.comp tendsto_fst) tendsto_snd u)
  exact bounded_mean ht zero_le_one (.of_forall fun _ _ => finiteWeight_mem ..)
    (fun _ => weight_mem ..)

theorem Law.finite_mean (h : Law D O p N Q U V) (u : Fin k → Y) :
    ∀ᶠ n in atTop, ∫ x, marginal D O p N u n (noise p (N n-k) x) ∂nullLaw p =
      ∫ ω, finiteWeight (N n) (intensity p (N n) (D n) ω) u ∂P := by
  filter_upwards [h.block u, h.split, h.grows.eventually_gt_atTop 0] with n hn he hp
  let a (ω : Ω) := finiteWeight (N n) (intensity p (N n) (D n) ω) u
  have ha : AEMeasurable a P :=
    (continuous_finiteWeight _ _).measurable.comp_aemeasurable (h.marks.forall_aemeasurable n)
  have hi (w : Fin (N n-k) → Y) :
      Integrable (fun ω => a ω * ((O n).row ω).iid (N n-k) w) P := by
    refine .of_bound (ha.mul (((O n).replicate _).measurable w)).aestronglyMeasurable 1
      (.of_forall fun ω => ?_)
    have hv : a ω ∈ Icc (0:ℝ) 1 := finiteWeight_mem ..
    rw [Real.norm_of_nonneg (mul_nonneg hv.1 ((ProbDist.iid _ _).nonneg _))]
    exact (mul_le_of_le_one_left ((ProbDist.iid _ _).nonneg _) hv.2).trans
      ((ProbDist.iid _ _).le_one _)
  unfold noise
  rw [← word_expect p (N n-k) (fun w => marginal D O p N u n (histogram p w)),
    ProbDist.expect]
  simp only [← hn, grouped_eq p (D n) (O n) he hp]
  rw [← integral_finsetSum _ (fun w _ => hi w)]
  exact integral_congr_ae (.of_forall fun _ => by
    simp only [a, ← Finset.mul_sum, ProbDist.sum_eq_one, mul_one])

theorem Law.joint_integrable (h : Law D O p N Q U V) (g : Null p R Z) (u : Fin k → Y) :
    Integrable (fun z : α × Ω' => kernel p u (Z z.1) (U z.2, V z.2)) (R.prod Q) := by
  have h₁ : AEMeasurable (Z ∘ Prod.fst) (R.prod Q) :=
    g.limit.aemeasurable_limit.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
  have h₂ : AEMeasurable ((fun ω => (U ω, V ω)) ∘ Prod.snd) (R.prod Q) :=
    h.limit.aemeasurable_limit.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  refine (h.background.joint_integrable g).mono
    ((kernel_continuous p u).measurable.comp_aemeasurable
      (h₁.prodMk h₂)).aestronglyMeasurable (.of_forall fun z => ?_)
  have hp : 0 ≤ gaussian p (Z z.1) (V z.2) := (exp_pos _).le
  rw [Real.norm_of_nonneg (kernel_bound ..).1, Real.norm_of_nonneg hp]
  exact mul_le_of_le_one_left hp (weight_mem _ _).2

theorem Law.integrable (h : Law D O p N Q U V) (g : Null p R Z) (u : Fin k → Y) :
    Integrable (fun z => density p Q U V u (Z z)) R :=
  (h.joint_integrable g u).integral_prod_left

theorem Law.mean (h : Law D O p N Q U V) (g : Null p R Z) (u : Fin k → Y) :
    ∫ z, density p Q U V u (Z z) ∂R = ∫ ω, weight (U ω) u ∂Q := by
  unfold density
  rw [integral_integral_swap (h.joint_integrable g u)]
  apply integral_congr_ae
  filter_upwards [h.background.tangent_ae] with ω hw
  unfold kernel
  rw [integral_const_mul, gaussian_mean g hw, mul_one]

theorem Law.column_mass (h : Law D O p N Q U V) (g : Null p R Z) (u : Fin k → Y) :
    Tendsto (fun n => ∫ x, marginal D O p N u n (noise p (N n-k) x) ∂nullLaw p)
      atTop (𝓝 (∫ z, density p Q U V u (Z z) ∂R)) := by
  rw [h.mean g u]
  exact (h.mass_limit u).congr' ((h.finite_mean u).mono fun _ hh => hh.symm)

/-- All limiting stratum probabilities sum to one. In particular
there is no mass lost to infinitely many marks. -/
theorem Law.normalized (h : Law D O p N Q U V) (g : Null p R Z) :
    HasSum (fun k => ∑ u : Fin k → Y, ∫ z, density p Q U V u (Z z) ∂R) 1 := by
  let f (k : ℕ) (ω : Ω') := ∑ u : Fin k → Y, weight (U ω) u
  have hf (k) : Integrable (f k) Q := integrable_finsetSum _ (fun u _ => h.integrable_weight u)
  have hp (k ω) : 0 ≤ f k ω := Finset.sum_nonneg fun _ _ => (weight_mem ..).1
  have hs (ω) : HasSum (fun k => f k ω) 1 := poisson_sum |U ω|
  have he (k : ℕ) :
      ∑ u : Fin k → Y, ∫ z, density p Q U V u (Z z) ∂R = ∫ ω, f k ω ∂Q := by
    simp_rw [h.mean g]
    exact (integral_finsetSum _ (fun u _ => h.integrable_weight u)).symm
  simp_rw [he]
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun k => integral_nonneg (hp k))]
  have ht : Tendsto (fun n => ∫ ω, ∑ k ∈ Finset.range n, f k ω ∂Q) atTop
      (𝓝 (∫ _ : Ω', (1:ℝ) ∂Q)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
      (fun n => (integrable_finsetSum _ (fun k _ => hf k)).aestronglyMeasurable)
      (integrable_const _) (fun n => .of_forall fun ω => ?_)
      (.of_forall fun ω => (hs ω).tendsto_sum_nat)
    rw [Real.norm_of_nonneg (Finset.sum_nonneg (fun k _ => hp k ω))]
    exact ((hs ω).summable.sum_le_tsum (Finset.range n) (fun k _ => hp k ω)).trans_eq
      (hs ω).tsum_eq
  simpa [integral_finsetSum _ (fun k _ => hf k)] using ht

section Family

variable {I : Type*} [Finite I] {T S : I → Type*} [∀ i, MeasurableSpace (T i)]
  [∀ i, MeasurableSpace (S i)] {M : ∀ i, Measure (T i)} [∀ i, IsProbabilityMeasure (M i)]
  {A B : ∀ i, T i → Y → ℝ} {P : ∀ i, Measure (S i)} [∀ i, IsProbabilityMeasure (P i)]
  {D O : ∀ i, ℕ → Source (P i) Y}

def finiteRow (D O : ∀ i, ℕ → Source (P i) Y) (p : ProbDist Y ℝ) (N : ℕ → ℕ)
    (u : Fin k → Y) (n : ℕ) (x : ℕ → Y) (i : I) :=
  marginal (D i) (O i) p N u n (noise p (N n-k) x)

def limitRow (p : ProbDist Y ℝ) (M : ∀ i, Measure (T i)) (A B : ∀ i, T i → Y → ℝ)
    (Z : α → Y → ℝ) (u : Fin k → Y) (z : α) (i : I) :=
  density p (M i) (A i) (B i) u (Z z)

variable [Nonempty I] (g : Null p R Z) (h : ∀ i, Law (D i) (O i) p N (M i) (A i) (B i))

include g h

/-- Joint weak convergence of the conditional likelihood vector under
the background experiment, for any fixed list of novel outcomes. -/
theorem joint (u : Fin k → Y) :
    TendstoInDistribution (finiteRow D O p N u) atTop (limitRow p M A B Z u)
      (fun _ => nullLaw p) R := by
  let := Fintype.ofFinite I
  let F (n : ℕ) (z : Y → ℝ) (i : I) := marginal (D i) (O i) p N u n z
  let G (z : Y → ℝ) (i : I) := density p (M i) (A i) (B i) u z
  have ht := remainder_grows (h (Classical.arbitrary I)).grows k
  refine moving_map (C := univ) (g := F) (G := G) (noise_limit g ht)
    (fun _ => .of_forall fun _ => trivial)
    (fun n => Measurable.of_eval fun i => (h i).marginal_measurable u n)
    (AEMeasurable.of_eval fun i =>
      ((h i).density_measurable u).comp_aemeasurable g.limit.aemeasurable_limit) ?_
  refine .of_forall fun ω => ?_
  rw [nhdsWithin_univ]
  exact tendsto_pi_nhds.mpr fun i => (h i).marginal_limit u _

theorem integrate {f : (I → ℝ) → ℝ} (hf : Continuous f) (hh : Local.Homogeneous f)
    (u : Fin k → Y) :
    Tendsto (fun n => ∫ x, f (finiteRow D O p N u n x) ∂nullLaw p) atTop
      (𝓝 (∫ z, f (limitRow p M A B Z u z) ∂R)) := by
  let := Fintype.ofFinite I
  obtain ⟨c, hc⟩ := hh.bound hf
  have hi (n i) : Integrable (fun x => finiteRow D O p N u n x i) (nullLaw p) :=
    integrable_marginal _ _ _ _ _ _
  have hj (i) : Integrable (fun z => limitRow p M A B Z u z i) R := (h i).integrable g u
  refine enveloped_limit (joint g h u) hf (b := linearBound c) (by unfold linearBound; fun_prop)
    (fun n => (integrable_finsetSum _ (fun i _ => hi n i)).const_mul _)
    ((integrable_finsetSum _ (fun i _ => hj i)).const_mul _)
    (fun n ω => hc _ (fun i => marginal_nonneg ..))
    (fun z => hc _ (fun i => density_nonneg ..)) ?_ rfl
  unfold linearBound
  simp only [integral_const_mul, integral_finsetSum _ (fun i _ => hj i),
    integral_finsetSum _ (fun i _ => hi _ i)]
  exact (tendsto_finsetSum _ fun i _ => (h i).column_mass g u).const_mul _

end Family
end Rati.SLT.Phase.Panel.Marks
end

/-!
## The limiting decision experiment with new symbols

Sum the Gaussian experiment over all lists of marks. A bound by the
sum of the column masses and exact normalization justify the infinite
sum even when the random intensity has no first moment. This gives
every continuous degree-one statistic, hence also every finite decision
value, simulation error and binary risk curve.
-/

noncomputable section
namespace Rati.SLT.Phase.Panel.Marks

open Filter Topology MeasureTheory ProbabilityTheory Real Set Function
open Rati.Learning Local

section Series

private theorem lower_sum {f : ℕ → ℕ → ℝ} {F : ℕ → ℝ} {a : ℝ} {N : ℕ → ℕ}
    (hn : Tendsto N atTop atTop) (hp : ∀ n k, 0 ≤ f n k)
    (hf : ∀ k, Tendsto (fun n => f n k) atTop (𝓝 (F k))) (hh : HasSum F a)
    {r : ℝ} (hr : r < a) :
    ∀ᶠ n in atTop, r < ∑ k ∈ Finset.range (N n), f n k := by
  obtain ⟨m, hm⟩ := (hh.tendsto_sum_nat.eventually_const_lt hr).exists
  have ht := tendsto_finsetSum (Finset.range m) fun k _ => hf k
  filter_upwards [hn.eventually_ge_atTop m, ht.eventually_const_lt hm] with n h₁ h₂
  exact h₂.trans_le (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono h₁) (fun k _ _ => hp n k))

/-- Moving finite sums under a positive envelope whose total mass
is preserved. Individual terms need not converge monotonically. -/
theorem sum_limit {f g : ℕ → ℕ → ℝ} {F G : ℕ → ℝ} {a : ℝ} {N : ℕ → ℕ}
    (hn : Tendsto N atTop atTop) (hp : ∀ n k, |f n k| ≤ g n k)
    (hf : ∀ k, Tendsto (fun n => f n k) atTop (𝓝 (F k)))
    (hg : ∀ k, Tendsto (fun n => g n k) atTop (𝓝 (G k)))
    (he : ∀ n, ∑ k ∈ Finset.range (N n), g n k = a) (hh : HasSum G a) :
    Summable F ∧ Tendsto (fun n => ∑ k ∈ Finset.range (N n), f n k) atTop (𝓝 (∑' k, F k)) := by
  have hs : Summable F := hh.summable.of_norm_bounded fun k =>
    le_of_tendsto_of_tendsto' (hf k).norm (hg k) (fun n => by rw [norm_eq_abs]; exact hp n k)
  refine ⟨hs, tendsto_order.mpr ⟨fun r hr => ?_, fun r hr => ?_⟩⟩
  · have ht := lower_sum (f := fun n k => g n k + f n k) hn
      (fun n k => neg_le_iff_add_nonneg'.mp (abs_le.mp (hp n k)).1)
      (fun k => (hg k).add (hf k)) (hh.add hs.hasSum) (add_lt_add_right hr a)
    simpa only [Finset.sum_add_distrib, he, add_lt_add_iff_left] using ht
  have ht := lower_sum (f := fun n k => g n k - f n k) hn
    (fun n k => sub_nonneg.mpr (abs_le.mp (hp n k)).2)
    (fun k => (hg k).sub (hf k)) (hh.sub hs.hasSum) (sub_lt_sub_left hr a)
  simpa only [Finset.sum_sub_distrib, he, sub_lt_sub_iff_left] using ht

end Series

variable {I Y α : Type*} [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
  [MeasurableSpace α] {R : Measure α} [IsProbabilityMeasure R] {Z : α → Y → ℝ}
  {p : ProbDist Y ℝ} {N : ℕ → ℕ}
  {T S : I → Type*} [∀ i, MeasurableSpace (T i)] [∀ i, MeasurableSpace (S i)]
  {M : ∀ i, Measure (T i)} [∀ i, IsProbabilityMeasure (M i)]
  {P : ∀ i, Measure (S i)} [∀ i, IsProbabilityMeasure (P i)]
  {A B : ∀ i, T i → Y → ℝ} {D O : ∀ i, ℕ → Source (P i) Y}

def batch (D : ∀ i, ℕ → Source (P i) Y) (p : ProbDist Y ℝ) (N : ℕ → ℕ)
    (f : (I → ℝ) → ℝ) (n k : ℕ) :=
  ∑ u : Fin k → Y, ∑ v : Fin (N n-k) → Y, f (fun i => grouped p (D i n) (N n) u v)

def stratum (p : ProbDist Y ℝ) (M : ∀ i, Measure (T i)) (A B : ∀ i, T i → Y → ℝ)
    (R : Measure α) (Z : α → Y → ℝ) (f : (I → ℝ) → ℝ) (k : ℕ) :=
  ∑ u : Fin k → Y, ∫ z, f (limitRow p M A B Z u z) ∂R

def evaluate (p : ProbDist Y ℝ) (M : ∀ i, Measure (T i)) (A B : ∀ i, T i → Y → ℝ)
    (R : Measure α) (Z : α → Y → ℝ) (f : (I → ℝ) → ℝ) :=
  ∑' k, stratum p M A B R Z f k

section Bound

variable [Fintype I]

omit [MeasurableSpace Y] [MeasurableSingletonClass Y] [∀ i, IsProbabilityMeasure (P i)] in
theorem batch_bound (D : ∀ i, ℕ → Source (P i) Y) (p : ProbDist Y ℝ) (N : ℕ → ℕ)
    {c : ℝ} {f : (I → ℝ) → ℝ} (h : ∀ v, 0 ≤ v → ‖f v‖ ≤ linearBound c v)
    (n k : ℕ) : |batch D p N f n k| ≤ batch D p N (linearBound c) n k := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => ?_)
  rw [← norm_eq_abs]
  refine h _ fun i => mul_nonneg (Nat.cast_nonneg _) (integral_nonneg fun ω => ?_)
  exact mul_nonneg (word_nonneg (rare_nonneg p _) _)
    (word_nonneg (fun y => ite_nonneg le_rfl (((D i n).row ω).nonneg y)) _)

theorem linear_homogeneous (c : ℝ) : Homogeneous (linearBound c (I := I)) := by
  intro d hd z hz
  simp only [linearBound, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_left_comm]

omit [MeasurableSpace Y] [MeasurableSingletonClass Y] in
theorem batch_total (D : ∀ i, ℕ → Source (P i) Y) (p : ProbDist Y ℝ) (N : ℕ → ℕ)
    (c : ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range (N n+1), batch D p N (linearBound c) n k = c * Fintype.card I := by
  unfold batch
  rw [← statistic p (fun i => D i n) (N n) (linear_homogeneous c)]
  simp only [linearBound, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp [ProbDist.sum_eq_one]

variable (g : Null p R Z) (h : ∀ i, Law (D i) (O i) p N (M i) (A i) (B i))

include g h in
theorem stratum_total (c : ℝ) :
    HasSum (stratum p M A B R Z (linearBound c)) (c * Fintype.card I) := by
  have ht := (hasSum_sum (s := Finset.univ) (fun i _ => (h i).normalized g)).mul_left c
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at ht
  refine ht.congr_fun (fun k => ?_)
  rw [Finset.sum_comm]
  unfold stratum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  unfold linearBound limitRow
  rw [integral_const_mul, integral_finsetSum _ (fun i _ => (h i).integrable g u)]

end Bound

variable [Nonempty I] [Finite I] (g : Null p R Z)
  (h : ∀ i, Law (D i) (O i) p N (M i) (A i) (B i))

include g h

theorem batch_limit {f : (I → ℝ) → ℝ} (hf : Continuous f) (hh : Homogeneous f) (k : ℕ) :
    Tendsto (fun n => batch D p N f n k) atTop (𝓝 (stratum p M A B R Z f k)) := by
  refine tendsto_finsetSum _ fun u _ => (integrate g h hf hh u).congr' ?_
  filter_upwards [eventually_all.mpr fun i => (h i).block u] with n hn
  let F := fun w : Fin (N n-k) → Y => f (fun i => marginal
    (D i) (O i) p N u n (histogram p w))
  rw [show (fun ω => f (finiteRow D O p N u n ω)) = fun ω => F (Local.word (N n-k) ω)
    from rfl, ← word_expect p (N n-k) F, ProbDist.expect]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [hn]
  exact (hh _ ((p.iid _).nonneg w) _ (fun i => marginal_nonneg ..)).symm

theorem series {f : (I → ℝ) → ℝ} (hf : Continuous f) (hh : Homogeneous f) :
    Summable (stratum p M A B R Z f) ∧
    Tendsto (fun n => ∑ k ∈ Finset.range (N n+1), batch D p N f n k) atTop
      (𝓝 (evaluate p M A B R Z f)) := by
  let := Fintype.ofFinite I
  obtain ⟨c, hc⟩ := hh.bound hf
  have hn := (tendsto_add_atTop_nat 1).comp (h (Classical.arbitrary I)).grows
  exact sum_limit hn (batch_bound D p N hc) (batch_limit g h hf hh)
    (batch_limit g h (by unfold linearBound; fun_prop) (linear_homogeneous c))
    (batch_total D p N c) (stratum_total g h c)

/-- A single experiment gives all continuous positively homogeneous
column statistics. Rare lists remain visible to the decision maker. -/
theorem column_limit {f : (I → ℝ) → ℝ} (hf : Continuous f) (hh : Homogeneous f) :
    Tendsto (fun n => ∑ w, f (fun i => experiment D N n i w)) atTop
      (𝓝 (evaluate p M A B R Z f)) :=
  (series g h hf hh).2.congr fun n => (statistic p (fun i => D i n) (N n) hh).symm

section Decisions

variable [Fintype I]

def profile (p : ProbDist Y ℝ) (M : ∀ i, Measure (T i)) (A B : ∀ i, T i → Y → ℝ)
    (R : Measure α) (Z : α → Y → ℝ) (s : Channel.Menu I) :=
  evaluate p M A B R Z (reward s.utility)

/-- Uniform decision profile and hence the full asymptotic simulation
order against any sequence with a decision profile. -/
theorem values : Channel.ValueLimit (experiment D N) atTop (profile p M A B R Z) := by
  intro s
  simp only [Channel.Menu.value, Channel.optimum_sum]
  exact column_limit g h (reward_continuous s.utility) (reward_homogeneous s.utility)

theorem information_limit (prior : ProbDist I ℝ) :
    Tendsto (fun n => mutualInfo prior (experiment D N n)) atTop
      (𝓝 (entropy prior - evaluate p M A B R Z (uncertainty prior))) := by
  have hc : Continuous (uncertainty prior) := by unfold uncertainty entropyMass; fun_prop
  simp only [mutualInfo, uncertainty_sum]
  exact (column_limit g h hc (uncertainty_scale prior)).const_sub (entropy prior)

end Decisions

def risk (p : ProbDist Y ℝ) (M : ∀ i, Measure (T i)) (A B : ∀ i, T i → Y → ℝ)
    (R : Measure α) (Z : α → Y → ℝ) (i j : I) (t : ℝ) :=
  evaluate p M A B R Z (fun v => min (v i * t) (v j * (1-t)))

theorem risks (i j : I) :
    Channel.TwoState.RiskLimit (binary D N i j) atTop (risk p M A B R Z i j) := by
  intro t _
  have hh : Homogeneous (fun v : I → ℝ => min (v i * t) (v j * (1-t))) := by
    intro c hc v _
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, mul_min_of_nonneg _ _ hc]
  exact column_limit g h (by fun_prop) hh

omit g h [Nonempty I] [Finite I] in
private theorem difference (i j : I) : Homogeneous (fun v : I → ℝ => |v i - v j|) := by
  intro c hc v _
  simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul, abs_of_nonneg hc]

theorem variation (i j : I) :
    Tendsto (fun n => tvDist (observations (D i) N n) (observations (D j) N n)) atTop
      (𝓝 (1/2 * evaluate p M A B R Z (fun v => |v i - v j|))) :=
  (column_limit g h (by fun_prop) (difference i j)).const_mul _

theorem invisible_iff (i j : I) :
    Tendsto (fun n => tvDist (observations (D i) N n) (observations (D j) N n)) atTop (𝓝 0) ↔
      ∀ k (u : Fin k → Y), (density p (M i) (A i) (B i) u ∘ Z) =ᵐ[R]
        density p (M j) (A j) (B j) u ∘ Z := by
  let f := fun v : I → ℝ => |v i - v j|
  let F := stratum p M A B R Z f
  have hs : Summable F := (series g h (by fun_prop) (difference i j)).1
  have hv := variation g h i j
  have hp (k : ℕ) : 0 ≤ F k := Finset.sum_nonneg fun _ _ => integral_nonneg fun _ =>
    abs_nonneg _
  have hz (k : ℕ) : F k = 0 ↔ ∀ u : Fin k → Y,
      (density p (M i) (A i) (B i) u ∘ Z) =ᵐ[R] density p (M j) (A j) (B j) u ∘ Z := by
    unfold F stratum
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => integral_nonneg fun _ => abs_nonneg _)]
    simp only [Finset.mem_univ, forall_const]
    refine forall_congr' fun u => ?_
    have hi : Integrable (fun z => |density p (M i) (A i) (B i) u (Z z) -
        density p (M j) (A j) (B j) u (Z z)|) R :=
      (((h i).integrable g u).sub ((h j).integrable g u)).abs
    simp only [limitRow, f]
    rw [integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ => abs_nonneg _) hi]
    simp only [EventuallyEq, Pi.zero_apply, abs_eq_zero, sub_eq_zero, comp_apply]
  constructor
  · intro ht k
    have he : (1:ℝ)/2 * (∑' k, F k) = 0 := tendsto_nhds_unique hv ht
    exact (hz k).mp (le_antisymm ((hs.le_tsum k (fun l _ => hp l)).trans
      (by linarith)) (hp k))
  intro ht
  have he : evaluate p M A B R Z f = 0 := by
    change (∑' k, F k) = 0
    simp_rw [fun k => (hz k).mpr (ht k)]
    exact tsum_zero
  rw [show evaluate p M A B R Z (fun v => |v i-v j|) = 0 from he, mul_zero] at hv
  exact hv

omit g h [Nonempty I] [Finite I] in
private theorem minimum (i j : I) : Homogeneous (fun v : I → ℝ => min (v i) (v j)) := by
  intro c hc v _
  exact (mul_min_of_nonneg _ _ hc).symm

theorem overlap_limit (i j : I) :
    Tendsto (fun n => 1 - tvDist (observations (D i) N n) (observations (D j) N n))
      atTop (𝓝 (evaluate p M A B R Z (fun v => min (v i) (v j)))) := by
  refine (column_limit g h (by fun_prop) (minimum i j)).congr fun n => ?_
  exact sum_min_eq_one_sub_tvDist _ _

omit g [Nonempty I] [Finite I] [MeasurableSpace Y] [MeasurableSingletonClass Y] in
theorem empty_pos (i : I) (u : Fin 0 → Y) (z : Y → ℝ) :
    0 < density p (M i) (A i) (B i) u z := by
  have hp (ω : T i) : 0 < kernel p u z (A i ω, B i ω) := by
    simp only [kernel, weight, poisson, word, Finset.univ_eq_empty, Finset.prod_empty,
      gaussian, Nat.factorial_zero, Nat.cast_one]
    positivity
  have hi : Integrable (fun ω => kernel p u z (A i ω, B i ω)) (M i) :=
    .of_bound (((kernel_at p u z).measurable.comp_aemeasurable
      (h i).limit.aemeasurable_limit).aestronglyMeasurable) (exp (envelope p z))
      (.of_forall fun ω => by
        rw [Real.norm_of_nonneg (hp ω).le]
        exact (kernel_bound ..).2)
  refine (density_nonneg _ _ _ _ _ _).lt_of_ne fun he => ?_
  obtain ⟨ω, hw⟩ := ((integral_eq_zero_iff_of_nonneg_ae
    (.of_forall fun ω => (hp ω).le) hi).mp he.symm).exists
  exact (hp ω).ne' hw

/-- A common positive empty-list component excludes perfect recovery
under any finite random intensities, including mutually exclusive marks. -/
theorem overlap_pos (i j : I) :
    0 < evaluate p M A B R Z (fun v => min (v i) (v j)) := by
  let f := fun v : I → ℝ => min (v i) (v j)
  let F := stratum p M A B R Z f
  have hs : Summable F := (series g h (by fun_prop) (minimum i j)).1
  have hp (k : ℕ) : 0 ≤ F k := Finset.sum_nonneg fun _ _ => integral_nonneg fun _ =>
    le_min (density_nonneg ..) (density_nonneg ..)
  refine lt_of_lt_of_le ?_ (hs.le_tsum 0 (fun k _ => hp k))
  refine Finset.sum_pos (fun u _ => ?_) Finset.univ_nonempty
  have hh (z) : 0 < f (limitRow p M A B Z u z) :=
    lt_min (empty_pos h i u _) (empty_pos h j u _)
  have hi := ((h i).integrable g u).inf ((h j).integrable g u)
  refine (integral_nonneg fun z => (hh z).le).lt_of_ne fun he => ?_
  obtain ⟨z, hz⟩ := ((integral_eq_zero_iff_of_nonneg_ae
    (.of_forall fun z => (hh z).le) hi).mp he.symm).exists
  exact (hh z).ne' hz

/-- No decoder can distinguish two of these states with vanishing
error, even if only one state permits each particular mark. -/
theorem not_separates (i j : I) :
    ¬ Tendsto (fun n => tvDist (observations (D i) N n) (observations (D j) N n))
      atTop (𝓝 1) := by
  intro ht
  have he := tendsto_nhds_unique (overlap_limit g h i j) (ht.const_sub 1)
  rw [sub_self] at he
  exact (overlap_pos g h i j).ne' he

end Rati.SLT.Phase.Panel.Marks

/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.MarkedExperiment
import RatiSLT.Analytic.Panels
import RatiSLT.Phase.PanelWidths

/-!
# Novel reports in the posterior switching window

A rare posterior hypothesis can produce symbols outside a sensor's
ordinary support. This file connects the marked likelihood experiment
to actual pooled empirical evidence and to posterior cost gates.

The same hidden training sample can drive the probability of a rare
event, the signal sent on that event, and an ordinary sensor with its
own stochastic response. In the simplest case the sensor tells the
observer which hypothesis produced a mark. An exact finite disclosure
experiment then replaces panels of growing length.
-/

/-!
## When one new symbol reveals a state

Suppose a novel observation is possible under at most one hypothesis.
For an arbitrary continuous homogeneous statistic subtract its value
under full revelation. The residual then vanishes on every nonempty
list of marks. Only the experiment conditional on no arrivals remains,
including its selection bias when the two kinds of signal are dependent.

With no ordinary shift the whole experiment converges, in both
directions of simulation, to an erasure channel. Failure probabilities
can depend on the hypothesis.
-/

noncomputable section
namespace Rati.SLT.Phase.Panel.Marks

open Filter Topology MeasureTheory ProbabilityTheory Real Set Function
open Rati.Learning Local

variable {I Y : Type*} [Fintype Y] {p : ProbDist Y ℝ} {k : ℕ}
  {T : I → Type*} [∀ i, MeasurableSpace (T i)]
  {M : ∀ i, Measure (T i)} [∀ i, IsProbabilityMeasure (M i)]
  {A B : ∀ i, T i → Y → ℝ}

/-- Even with stochastic intensities each type of mark is specific
to at most one state. -/
def Revealing (M : ∀ i, Measure (T i)) (A : ∀ i, T i → Y → ℝ) : Prop :=
  ∀ i j, i ≠ j → ∀ y, (∀ᵐ ω ∂M i, A i ω y = 0) ∨ (∀ᵐ ω ∂M j, A j ω y = 0)

def missed (M : ∀ i, Measure (T i)) (A : ∀ i, T i → Y → ℝ) (i : I) :=
  ∫ ω, exp (-total |A i ω|) ∂M i

theorem no_mark (p : ProbDist Y ℝ) (M : ∀ i, Measure (T i)) (A : ∀ i, T i → Y → ℝ)
    (i : I) (u : Fin 0 → Y) (z : Y → ℝ) :
    density p (M i) (A i) 0 u z = missed M A i := by
  simp [density, kernel, weight, poisson, word, gaussian, limitCell, missed]

omit [∀ i, IsProbabilityMeasure (M i)] in
theorem impossible {i : I} (p : ProbDist Y ℝ) (B : ∀ i, T i → Y → ℝ) (z : Y → ℝ)
    {u : Fin k → Y} {l : Fin k} (hh : ∀ᵐ ω ∂M i, A i ω (u l) = 0) :
    density p (M i) (A i) (B i) u z = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [hh] with ω hω
  have hw : word |A i ω| u = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ l) (by change |A i ω (u l)| = 0; rw [hω, abs_zero])
  simp [kernel, weight, poisson, hw]

section Residual

variable [Fintype I] [DecidableEq I]

/-- Subtract the value achievable if every observation named the
state. This centers every column supported on one hypothesis. -/
def residual (f : (I → ℝ) → ℝ) (v : I → ℝ) :=
  f v - ∑ i, v i * f (Pi.single i 1)

theorem continuous_residual {f : (I → ℝ) → ℝ} (hf : Continuous f) :
    Continuous (residual f) := by unfold residual; fun_prop

theorem homogeneous_residual {f : (I → ℝ) → ℝ} (hh : Homogeneous f) :
    Homogeneous (residual f) := by
  intro c hc v hv
  simp only [residual, hh c hc v hv, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.mul_sum,
    mul_assoc]

theorem residual_single {f : (I → ℝ) → ℝ} (hh : Homogeneous f) (i : I)
    {c : ℝ} (hc : 0 ≤ c) : residual f (c • Pi.single i 1) = 0 := by
  have hp : (0 : I → ℝ) ≤ Pi.single i 1 := fun j => by
    simp only [Pi.single_apply, Pi.zero_apply]
    split <;> norm_num
  rw [residual, hh c hc _ hp, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  simp

theorem residual_zero {f : (I → ℝ) → ℝ} (hh : Homogeneous f) {v : I → ℝ}
    (hv : 0 ≤ v) (he : ∀ i j, i ≠ j → v i = 0 ∨ v j = 0) : residual f v = 0 := by
  by_cases h : ∃ i, v i ≠ 0
  · obtain ⟨i, hi⟩ := h
    have heq : v = v i • Pi.single i 1 := by
      ext j
      by_cases hj : j = i
      · subst j; simp
      simp [hj, (he j i hj).resolve_right hi]
    exact heq.symm ▸ residual_single hh i (show 0 ≤ v i from hv i)
  push Not at h
  have hz : v = 0 := funext h
  have h₀ : f 0 = 0 := by simpa using hh 0 le_rfl 0 le_rfl
  simp [hz, residual, h₀]

theorem residual_sum {W : Type*} [Fintype W] (D : Channel I W ℝ) (f : (I → ℝ) → ℝ) :
    ∑ w, residual f (fun i => D i w) =
      (∑ w, f (fun i => D i w)) - ∑ i, f (Pi.single i 1) := by
  simp only [residual, Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, ProbDist.sum_eq_one, one_mul]

variable {α : Type*} [MeasurableSpace α] {R : Measure α} [IsProbabilityMeasure R]
  {Z : α → Y → ℝ}

omit [∀ i, IsProbabilityMeasure (M i)] in
theorem Revealing.residual_limit (h : Revealing M A)
    (p : ProbDist Y ℝ) (B : ∀ i, T i → Y → ℝ) (R : Measure α) (Z : α → Y → ℝ)
    {f : (I → ℝ) → ℝ} (hh : Homogeneous f) :
    Marks.evaluate p M A B R Z (residual f) =
      ∫ z, residual f (limitRow p M A B Z Fin.elim0 z) ∂R := by
  rw [Marks.evaluate, tsum_eq_single 0]
  · rw [stratum, Fintype.sum_unique]
    exact congrArg (fun u : Fin 0 → Y => ∫ z, residual f (limitRow p M A B Z u z) ∂R)
      (Subsingleton.elim _ _)
  intro k hk
  let l : Fin k := ⟨0, Nat.pos_of_ne_zero hk⟩
  refine Finset.sum_eq_zero fun u _ => integral_eq_zero_of_ae (.of_forall fun z =>
    residual_zero hh (fun _ => density_nonneg ..) ?_)
  intro i j hij
  rcases h i j hij (u l) with hi|hj
  · exact .inl (impossible (A := A) (i := i) (l := l) (u := u) p B (Z z) hi)
  exact .inr (impossible (A := A) (i := j) (l := l) (u := u) p B (Z z) hj)

open Channel (disclosure disclosure_none disclosure_some disclosure_dominates_iff)

variable {r d : I → ℝ} {hr : ∀ i, r i ∈ Icc (0 : ℝ) 1} {hd : ∀ i, d i ∈ Icc (0 : ℝ) 1}

theorem erasure_residual {f : (I → ℝ) → ℝ} (hh : Homogeneous f) :
    ∑ w, residual f (fun i => disclosure r hr i w) = residual f r := by
  rw [Fintype.sum_option]
  simp only [disclosure_none, add_eq_left]
  refine Finset.sum_eq_zero fun i _ => ?_
  have he : (fun j => disclosure r hr j (some i)) = (1 - r i) • Pi.single i 1 := by
    ext j
    by_cases hj : j = i
    · subst j; simp
    simp [hj, Ne.symm hj]
  rw [he]
  exact residual_single hh i (sub_nonneg.mpr (hr i).2)

/-- When no state has zero probability of silence, simulation cannot
trade more missed reports in one state for fewer in another. -/
theorem disclosure_order [Nontrivial I] (hp : ∀ i, 0 < r i) :
    (disclosure r hr).BlackwellDominates (disclosure d hd) ↔ r ≤ d := by
  rw [disclosure_dominates_iff]
  constructor
  · rintro ⟨μ, hμ⟩
    have hz (j : I) : μ (some j) = 0 := by
      obtain ⟨i, hi⟩ := exists_ne j
      have hh := hμ i (some j)
      rw [disclosure_some, ite_eq_right (Ne.symm hi)] at hh
      exact le_antisymm (nonpos_of_mul_nonpos_right hh (hp i)) (μ.nonneg _)
    have ht := μ.sum_eq_one
    rw [Fintype.sum_option, Finset.sum_eq_zero (fun j _ => hz j), add_zero] at ht
    intro i
    simpa only [ht, mul_one, disclosure_none] using hμ i none
  intro h
  refine ⟨ProbDist.dirac none, fun i w => ?_⟩
  cases w with
  | none => simpa using h i
  | some j =>
    rw [ProbDist.dirac_apply, ite_eq_right (by simp), mul_zero]
    exact (disclosure d hd i).nonneg _

theorem comparison [Nontrivial I] {W W' : ℕ → Type*} [∀ n, Fintype (W n)]
    [∀ n, Fintype (W' n)] [∀ n, Nonempty (W n)] [∀ n, Nonempty (W' n)]
    {K : ∀ n, Channel I (W n) ℝ} {L : ∀ n, Channel I (W' n) ℝ}
    (ha : Channel.LimitExperiment K (disclosure r hr))
    (hb : Channel.LimitExperiment L (disclosure d hd)) (hp : ∀ i, 0 < r i) :
    Tendsto (fun n => (K n).deficiency (L n)) atTop (𝓝 0) ↔ r ≤ d := by
  rw [← disclosure_order (hr := hr) (hd := hd) hp, ← Channel.deficiency_zero]
  exact ⟨tendsto_nhds_unique (ha.compare hb), fun he => he ▸ ha.compare hb⟩

variable [MeasurableSpace Y] [MeasurableSingletonClass Y]
  {S : I → Type*} [∀ i, MeasurableSpace (S i)] {P : ∀ i, Measure (S i)}
  [∀ i, IsProbabilityMeasure (P i)] {D : ∀ i, ℕ → Source (P i) Y} {N : ℕ → ℕ}

theorem Revealing.centered [Nonempty I] (h : Revealing M A)
    (g : Null p R Z) (hs : ∀ i, Scaling (D i) p N (M i) (A i) (B i))
    {f : (I → ℝ) → ℝ} (hf : Continuous f) (hh : Homogeneous f) :
    Tendsto (fun n => (∑ w, f (fun i => experiment D N n i w)) - ∑ i, f (Pi.single i 1))
      atTop (𝓝 (∫ z, residual f (limitRow p M A B Z Fin.elim0 z) ∂R)) := by
  have ht := Scaling.column_limit g hs (continuous_residual hf) (homogeneous_residual hh)
  rw [h.residual_limit p B R Z hh] at ht
  exact ht.congr fun n => residual_sum _ _

omit [Fintype I] [DecidableEq I] [MeasurableSpace Y] [MeasurableSingletonClass Y] in
theorem missed_mem (hs : ∀ i, Scaling (D i) p N (M i) (A i) 0) (i : I) :
    missed M A i ∈ Ioc (0 : ℝ) 1 := by
  have hp := empty_pos (fun i => (hs i).law) i Fin.elim0 0
  change 0 < density p (M i) (A i) 0 Fin.elim0 0 at hp
  rw [no_mark] at hp
  refine ⟨hp, ?_⟩
  have ht := (hs i).law.integrable_weight (u := Fin.elim0)
  have hi : Integrable (fun ω => exp (-total |A i ω|)) (M i) := by
    simpa [weight, poisson, word] using ht
  have he := integral_mono hi (integrable_const (1:ℝ)) (fun ω =>
    exp_le_one_iff.mpr (neg_nonpos.mpr (Finset.sum_nonneg fun y _ =>
      (show 0 ≤ |A i ω| y from abs_nonneg _))))
  simpa only [integral_const, probReal_univ, one_smul, missed] using he

/-- The entire panel can be replaced by an erasure channel and vice
versa, with vanishing worst-case error over the hypotheses. -/
theorem Revealing.finite_limit [Nonempty I] [Nonempty Y] (h : Revealing M A)
    (hs : ∀ i, Scaling (D i) p N (M i) (A i) 0)
    (he : missed M A = r) (hr : ∀ i, r i ∈ Icc (0 : ℝ) 1) :
    Channel.LimitExperiment (experiment D N) (disclosure r hr) := by
  obtain ⟨_, _, R, _, Z, g⟩ := null p
  rw [Channel.LimitExperiment.iff_values]
  intro s
  let f := reward s.utility
  have hh := reward_homogeneous s.utility
  have ht := h.centered (B := fun _ => 0) g hs (reward_continuous _) hh
  have hr' (z) : limitRow p M A (fun _ => 0) Z Fin.elim0 z = r := by
    rw [← he]
    exact funext fun i => no_mark p M A i _ _
  simp only [hr', integral_const, probReal_univ, one_smul] at ht
  rw [← erasure_residual (hr := hr) hh, residual_sum] at ht
  simpa only [Channel.Menu.value, Channel.optimum_sum, sub_add_cancel, f, reward]
    using ht.add_const (∑ i, f (Pi.single i 1))

omit [Fintype I] in
/-- A loss vanishing upon revelation is incurred entirely on the
no-arrival component. Its ordinary likelihood contains the conditional
factor exp(-total intensity) inside the latent expectation. -/
theorem Revealing.no_arrival [Finite I] [Nonempty I] (h : Revealing M A)
    (g : Null p R Z) (hs : ∀ i, Scaling (D i) p N (M i) (A i) (B i))
    {f : (I → ℝ) → ℝ} (hf : Continuous f) (hh : Homogeneous f)
    (hz : ∀ i, f (Pi.single i 1) = 0) :
    Tendsto (fun n => ∑ w, f (fun i => experiment D N n i w)) atTop
      (𝓝 (∫ z, f (limitRow p M A B Z Fin.elim0 z) ∂R)) := by
  let := Fintype.ofFinite I
  simpa only [residual, hz, mul_zero, Finset.sum_const_zero, sub_zero] using
    h.centered g hs hf hh

omit [Fintype I] in
theorem Revealing.silent_cost [Finite I] [Nonempty I] (h : Revealing M A)
    (hs : ∀ i, Scaling (D i) p N (M i) (A i) 0)
    {f : (I → ℝ) → ℝ} (hf : Continuous f) (hh : Homogeneous f)
    (hz : ∀ i, f (Pi.single i 1) = 0) :
    Tendsto (fun n => ∑ w, f (fun i => experiment D N n i w)) atTop
      (𝓝 (f (missed M A))) := by
  obtain ⟨_, _, R, _, Z, g⟩ := null p
  have he (z) : limitRow p M A (fun _ => 0) Z Fin.elim0 z = missed M A :=
    funext fun i => no_mark p M A i _ _
  simpa only [he, integral_const, probReal_univ, one_smul] using
    h.no_arrival (B := fun _ => 0) g hs hf hh hz

omit [Fintype I] [DecidableEq I] in
theorem Revealing.confusion [Finite I] (h : Revealing M A)
    (hs : ∀ i, Scaling (D i) p N (M i) (A i) 0)
    {i j : I} (hij : i ≠ j) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Tendsto (fun n => ∑ w, min (experiment D N n i w * a) (experiment D N n j w * b))
      atTop (𝓝 (min (missed M A i * a) (missed M A j * b))) := by
  classical
  have : Nonempty I := ⟨i⟩
  let f (v : I → ℝ) := min (v i * a) (v j * b)
  have hh : Homogeneous f := by
    intro c hc v _
    simp only [f, Pi.smul_apply, smul_eq_mul, mul_assoc, mul_min_of_nonneg _ _ hc]
  refine h.silent_cost hs (by unfold f; fun_prop) hh fun k => ?_
  by_cases hi : i = k
  · subst k
    simp [f, Ne.symm hij, min_eq_right ha]
  by_cases hj : j = k
  · subst k
    simp [f, hij, min_eq_left hb]
  simp [f, hi, hj]

omit [Fintype I] [DecidableEq I] in
theorem Revealing.distance [Finite I] (h : Revealing M A)
    (hs : ∀ i, Scaling (D i) p N (M i) (A i) 0) {i j : I} (hij : i ≠ j) :
    Tendsto (fun n => tvDist (observations (D i) N n) (observations (D j) N n))
      atTop (𝓝 (1 - min (missed M A i) (missed M A j))) := by
  have hl := (h.confusion hs hij zero_le_one zero_le_one).const_sub 1
  simpa only [mul_one, sum_min_eq_one_sub_tvDist, sub_sub_cancel, experiment] using hl

omit [DecidableEq I] in
theorem Revealing.information [Nonempty I] (h : Revealing M A)
    (hs : ∀ i, Scaling (D i) p N (M i) (A i) 0) (prior : ProbDist I ℝ) :
    Tendsto (fun n => mutualInfo prior (experiment D N n)) atTop
      (𝓝 (entropy prior - uncertainty prior (missed M A))) := by
  classical
  have hc : Continuous (uncertainty prior) := by unfold uncertainty entropyMass; fun_prop
  simp only [mutualInfo, uncertainty_sum]
  refine (h.silent_cost hs hc (uncertainty_scale prior) ?_).const_sub _
  intro i
  simp [uncertainty, entropyMass, Pi.single_apply, mul_ite, apply_ite negMulLog]

end Residual
end Rati.SLT.Phase.Panel.Marks
end

/-! ## Gates and empirical local evidence -/

noncomputable section
namespace Rati.SLT.Phase

open Filter Topology MeasureTheory ProbabilityTheory Real Set Function
open Rati.Learning Panel Panel.Marks Panel.Local SingularLearningTheory

namespace Panel.Gate

variable {Ω Ω' Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} [IsProbabilityMeasure Q]
  [Fintype Y] {ν : ProbDist Y ℝ} {N : ℕ → ℕ} {G : Gate P}
  {O D : ℕ → Source P Y} {U V : Ω' → Y → ℝ} {L : Ω' → ℝ}

/-- Expected number of gate successes conditional on the training data. -/
def exposure (G : Gate P) (N : ℕ → ℕ) (n : ℕ) (ω : Ω) := N n * G.prob (n, ω)

/-- Both sensors can share the randomness that determined the gate. -/
def overlay (G : Gate P) (O D : ℕ → Source P Y) (n : ℕ) : Source P Y where
  row ω := ProbDist.mix (G.prob (n, ω)) (G.mem _).1 (G.mem _).2 ((O n).row ω) ((D n).row ω)
  measurable y := ((aemeasurable_const.sub (G.measurable n)).mul ((O n).measurable y)).add
    ((G.measurable n).mul ((D n).measurable y))

/-- Changing the symbol on a gate success makes an asymptotically
negligible contribution to the ordinary Gaussian shift. -/
theorem shift_small (G : Gate P) (O D : ℕ → Source P Y) (ν : ProbDist Y ℝ)
    (hs : Tendsto (fun x : ℕ × Ω => √(N x.1) * G.prob x) (inProbability P) (𝓝 0)) :
    Tendsto (fun x : ℕ × Ω =>
      shifts (G.overlay O D) ν N x.1 x.2 - shifts O ν N x.1 x.2) (inProbability P) (𝓝 0) := by
  refine tendsto_pi_nhds.mpr fun y => squeeze_zero_norm' (.of_forall fun x => ?_) hs
  let p := (O x.1).row x.2
  let q := (D x.1).row x.2
  simp only [Pi.sub_apply, shifts, drift, overlay, ProbDist.mix_apply, Prod.mk.eta,
    Real.norm_eq_abs]
  change |√(N x.1) * ((1 - G.prob x) * p y + G.prob x * q y - ν y) -
    √(N x.1) * (p y - ν y)| ≤ _
  rw [show √(N x.1) * ((1 - G.prob x) * p y + G.prob x * q y - ν y) -
    √(N x.1) * (p y - ν y) = √(N x.1) * G.prob x * (q y - p y) by ring, abs_mul]
  have hp := mul_nonneg (sqrt_nonneg (N x.1)) (G.mem x).1
  rw [abs_of_nonneg hp]
  exact mul_le_of_le_one_right hp (abs_le.mpr
    ⟨by linarith [q.nonneg y, p.le_one y], by linarith [p.nonneg y, q.le_one y]⟩)

/-- A gate may be too small for ordinary fluctuations and still leave
a nontrivial, dependent marked experiment. The hypotheses do not
require any particular limiting law for the exposure itself. -/
theorem scaling_overlay (hN : Tendsto N atTop atTop)
    (hs : Tendsto (fun x : ℕ × Ω => √(N x.1) * G.prob x) (inProbability P) (𝓝 0))
    (ho : ∀ᶠ x in inProbability P, ∀ y, ν y = 0 → (O x.1).row x.2 y = 0)
    (h : TendstoInDistribution (fun n ω =>
      (G.exposure N n ω • rare ν ((D n).row ω), shifts O ν N n ω)) atTop
      (fun z => (U z, V z)) (fun _ => P) Q) :
    Scaling (G.overlay O D) ν N Q U V := by
  let E := G.overlay O D
  let R (x : ℕ × Ω) :=
    (G.exposure N x.1 x.2 • rare ν ((D x.1).row x.2), shifts O ν N x.1 x.2)
  refine ⟨hN, tendstoInDistribution_of_tendstoInMeasure_sub _ _ h ?_ ?_⟩
  · refine (tendsto_inProbability_iff
      (f := fun x => parameters E E ν N x.1 x.2 - R x) (a := 0)).mp ?_
    rw [nhds_prod_eq, Filter.tendsto_prod_iff']
    refine ⟨tendsto_const_nhds.congr' ?_, shift_small G O D ν hs⟩
    filter_upwards [ho] with x hx
    change (0 : Y → ℝ) = intensity ν (N x.1) (E x.1) x.2 -
      G.exposure N x.1 x.2 • rare ν ((D x.1).row x.2)
    refine (sub_eq_zero.mpr (funext fun y => ?_)).symm
    by_cases hy : ν y = 0
    · simp [intensity, E, overlay, rare, hy, hx y hy, ProbDist.mix_apply, exposure, mul_assoc]
    simp [intensity, rare, hy]
  exact fun n => (intensity_measurable _ _ _).prodMk (AEMeasurable.of_eval fun y =>
    (((E n).measurable y).sub_const (ν y)).const_mul _)

/-- Finite exposure may itself be random and have infinite mean. -/
structure Arrival (G : Gate P) (N : ℕ → ℕ)
    (Q : Measure Ω') [IsProbabilityMeasure Q] (L : Ω' → ℝ) : Prop where
  grows : Tendsto N atTop atTop
  limit : TendstoInDistribution (G.exposure N) atTop L (fun _ => P) Q

theorem Arrival.small (h : G.Arrival N Q L) :
    Tendsto (fun x : ℕ × Ω => √(N x.1) * G.prob x) (inProbability P) (𝓝 0) := by
  have ht : Tight P (fun x => G.exposure N x.1 x.2) := Tight.of_law h.limit
  have hn : Tendsto (fun x : ℕ × Ω => (N x.1 : ℝ)) (inProbability P) atTop :=
    tendsto_natCast_atTop_atTop.comp (h.grows.comp horizon)
  refine (ht.mul_vanishing (tendsto_sqrt_atTop.comp hn).inv_tendsto_atTop).congr' ?_
  filter_upwards [hn.eventually_gt_atTop 0] with x hx
  have hp := sqrt_pos_of_pos hx
  simp only [exposure, comp_apply, Pi.inv_apply, Prod.mk.eta]
  field_simp
  rw [sq_sqrt hx.le, mul_comm]

theorem Arrival.nonneg (h : G.Arrival N Q L) : ∀ᵐ z ∂Q, 0 ≤ L z := by
  have ha (n : ℕ) : P.map (G.exposure N n) (Iio 0) = 0 := by
    rw [Measure.map_apply_of_aemeasurable (h.limit.forall_aemeasurable n) measurableSet_Iio]
    have he : G.exposure N n ⁻¹' Iio 0 = ∅ := Set.eq_empty_iff_forall_notMem.mpr
      fun ω => not_lt.mpr (mul_nonneg (Nat.cast_nonneg _) (G.mem _).1)
    rw [he, measure_empty]
  have hu := ProbabilityMeasure.le_liminf_measure_open_of_tendsto h.limit.tendsto
    (isOpen_Iio (a := 0))
  change Q.map L (Iio 0) ≤ liminf (fun n => P.map (G.exposure N n) (Iio 0)) atTop at hu
  simp only [ha, liminf_const, nonpos_iff_eq_zero] at hu
  rw [Measure.map_apply_of_aemeasurable h.limit.aemeasurable_limit measurableSet_Iio] at hu
  rw [ae_iff]
  simp only [not_le]
  exact hu

theorem Arrival.scaling (h : G.Arrival N Q L) (ν p : ProbDist Y ℝ) :
    Scaling (G.report ν p) ν N Q (fun z => L z • rare ν p) 0 := by
  have ht := h.limit.continuous_comp (g := fun t => (t • rare ν p, (0 : Y → ℝ))) (by fun_prop)
  refine scaling_overlay (O := fixed P fun _ => ν) (D := fixed P fun _ => p) h.grows h.small
    (.of_forall fun _ _ he => he) (ht.congr (fun n => .of_forall fun ω => ?_) .rfl)
  simp only [shifts, fixed, comp_apply, Prod.mk.injEq, true_and]
  ext y
  simp [drift]

variable {s : ℕ → ℝ} {c a : ℝ}

/-- Width times predicted rarity can tend to any finite constant. -/
theorem Tracks.arrival (h : G.Tracks s c) (hN : Tendsto N atTop atTop)
    (ha : Tendsto (fun n => N n * s n) atTop (𝓝 a)) :
    G.Arrival N P (fun _ => a * c) := by
  have he : Tendsto (fun x : ℕ × Ω => G.exposure N x.1 x.2) (inProbability P)
      (𝓝 (a * c)) := by
    refine ((ha.comp horizon).mul h.limit).congr' ?_
    filter_upwards [(horizon (P := P)).eventually h.positive] with x hx
    simp only [comp_apply, exposure, Prod.mk.eta]
    field_simp
  exact ⟨hN, (tendsto_inProbability_iff.mp he).tendstoInDistribution_of_aemeasurable
    (fun n => (G.measurable n).const_mul (N n : ℝ)) aemeasurable_const⟩

/-- The no-mark probability is a Laplace transform of the random
conditional exposure. -/
def silence (ν p : ProbDist Y ℝ) (Q : Measure Ω') (L : Ω' → ℝ) :=
  ∫ z, exp (-(L z * total (rare ν p))) ∂Q

theorem Arrival.missed_eq (h : G.Arrival N Q L) (ν p : ProbDist Y ℝ) :
    (∫ z, exp (-total |L z • rare ν p|) ∂Q) = silence ν p Q L := by
  refine integral_congr_ae (h.nonneg.mono fun z hz => ?_)
  simp only [abs_of_nonneg (smul_nonneg hz (rare_nonneg ν p)), total, Pi.smul_apply,
    smul_eq_mul, Finset.mul_sum]

section Family

variable {I : Type*} {S T : I → Type*} [∀ i, MeasurableSpace (S i)]
  [∀ i, MeasurableSpace (T i)] {P : ∀ i, Measure (S i)} [∀ i, IsProbabilityMeasure (P i)]
  {Q : ∀ i, Measure (T i)} [∀ i, IsProbabilityMeasure (Q i)]
  {G : ∀ i, Gate (P i)} {L : ∀ i, T i → ℝ} {p : I → ProbDist Y ℝ}

def Specific (ν : ProbDist Y ℝ) (p : I → ProbDist Y ℝ) :=
  ∀ i j, i ≠ j → ∀ y, ν y = 0 → p i y = 0 ∨ p j y = 0

omit [∀ i, IsProbabilityMeasure (Q i)] in
theorem Specific.revealing (hs : Specific ν p) (Q : ∀ i, Measure (T i)) (L : ∀ i, T i → ℝ) :
    Revealing Q (fun i z => L i z • rare ν (p i)) := by
  intro i j hij y
  by_cases hy : ν y = 0
  · rcases hs i j hij y hy with hi|hj
    · exact .inl (.of_forall fun z => by simp [rare, hy, hi])
    exact .inr (.of_forall fun z => by simp [rare, hy, hj])
  exact .inl (.of_forall fun z => by simp [rare, hy])

theorem missed_silence (h : ∀ i, (G i).Arrival N (Q i) (L i)) (ν : ProbDist Y ℝ)
    (p : I → ProbDist Y ℝ) :
    missed Q (fun i z => L i z • rare ν (p i)) = fun i => silence ν (p i) (Q i) (L i) :=
  funext fun i => (h i).missed_eq _ _

theorem Arrival.silence_mem (h : ∀ i, (G i).Arrival N (Q i) (L i)) (ν : ProbDist Y ℝ)
    (p : I → ProbDist Y ℝ) (i : I) : silence ν (p i) (Q i) (L i) ∈ Ioc (0 : ℝ) 1 := by
  have ht := missed_mem (fun i => (h i).scaling ν (p i)) i
  rwa [missed_silence h] at ht

variable [MeasurableSpace Y] [MeasurableSingletonClass Y]

/-- Multiple hidden states, arbitrary hidden experiments. Silence is
informative when their Laplace transforms differ. -/
theorem Specific.disclosure [Nonempty Y] [Fintype I] [DecidableEq I] [Nonempty I]
    (hs : Specific ν p) (h : ∀ i, (G i).Arrival N (Q i) (L i)) :
    Channel.LimitExperiment (experiment (fun i => (G i).report ν (p i)) N)
      (Channel.disclosure (fun i => silence ν (p i) (Q i) (L i)) (fun i =>
        ⟨(Arrival.silence_mem h ν p i).1.le, (Arrival.silence_mem h ν p i).2⟩)) :=
  (hs.revealing Q L).finite_limit (fun i => (h i).scaling ν (p i)) (missed_silence h ν p) _

theorem Specific.distance [Finite I] (hs : Specific ν p)
    (h : ∀ i, (G i).Arrival N (Q i) (L i)) {i j : I} (hij : i ≠ j) :
    Tendsto (fun n => tvDist (observations ((G i).report ν (p i)) N n)
      (observations ((G j).report ν (p j)) N n)) atTop
        (𝓝 (1 - min (silence ν (p i) (Q i) (L i)) (silence ν (p j) (Q j) (L j)))) := by
  have hl := (hs.revealing Q L).distance (fun i => (h i).scaling ν (p i)) hij
  rwa [missed_silence h] at hl

end Family

variable [MeasurableSpace Y] [MeasurableSingletonClass Y]

/-- The competing state may be the ordinary background itself. -/
theorem Arrival.distance (h : G.Arrival N Q L) (ν p : ProbDist Y ℝ) :
    Tendsto (fun n => tvDist (observations (G.report ν p) N n)
      (ν.iid (N n))) atTop (𝓝 (1 - silence ν p Q L)) := by
  let r (i : Bool) := if i then p else ν
  have hs : Specific ν r := by
    intro i j hij y hy
    cases i <;> cases j <;> simp_all [r]
  have hh (i : Bool) : G.Arrival N Q L := h
  have he := hs.distance (G := fun _ => G) (Q := fun _ => Q) (L := fun _ => L) hh
    (i := true) (j := false) (by decide)
  have hv : silence ν ν Q L = 1 := by
    have hz : rare ν ν = 0 := by ext y; by_cases hy : ν y = 0 <;> simp [rare, hy]
    simp [silence, hz, total]
  have hle : silence ν p Q L ≤ 1 :=
    (Arrival.silence_mem (G := fun _ : Bool => G) (Q := fun _ => Q) (L := fun _ => L)
      hh ν r true).2
  simp only [r, ite_true, Bool.false_eq_true, ite_false, hv, min_eq_left hle] at he
  refine he.congr fun n => congrArg _ ?_
  ext w
  have hh' (ω : Ω) : (G.report ν ν n).row ω = ν := by
    ext y
    simp only [report, ProbDist.mix_apply]
    ring
  change ∫ ω, ((G.report ν ν n).row ω).iid (N n) w ∂P = _
  simp [hh']

theorem Tracks.critical (h : G.Tracks s c) (hN : Tendsto N atTop atTop)
    (ha : Tendsto (fun n => N n * s n) atTop (𝓝 a)) (ν p : ProbDist Y ℝ) :
    Tendsto (fun n => tvDist (observations (G.report ν p) N n)
      (ν.iid (N n))) atTop (𝓝 (1 - exp (-(a * c * total (Marks.rare ν p))))) := by
  simpa only [silence, integral_const, probReal_univ, one_smul] using
    (h.arrival hN ha).distance ν p

/-! ## Uniform resolution of a signal against its background -/

def advantage (G : Gate P) (ν p : ProbDist Y ℝ) (n m : ℕ) :=
  tvDist (((G.report ν p n).replicate m).average) (ν.iid m)

def success (w t : ℝ) := 1 - exp (-(t * w))

def required (w δ : ℝ) := -log (1 - δ) / w

omit [MeasurableSpace Y] [MeasurableSingletonClass Y] in
theorem rate_pos {ν p : ProbDist Y ℝ} (hc : 0 < c) (hp : Novel ν p ν) :
    0 < c * total (Marks.rare ν p) := by
  obtain ⟨y, hy, hne⟩ := hp
  rw [hy] at hne
  have ht : 0 < Marks.rare ν p y := by
    simpa only [Marks.rare, hy, ite_true] using (p.nonneg y).lt_of_ne (Ne.symm hne)
  exact mul_pos hc (ht.trans_le (Finset.single_le_sum
    (fun i _ => rare_nonneg ν p i) (Finset.mem_univ y)))

theorem required_spec {w δ : ℝ} (hw : 0 < w) (hd : δ ∈ Ioo (0 : ℝ) 1) :
    0 < required w δ ∧ success w (required w δ) = δ := by
  have hp := sub_pos.mpr hd.2
  refine ⟨div_pos (neg_pos.mpr (log_neg hp (sub_lt_self _ hd.1))) hw, ?_⟩
  rw [success, required, div_mul_cancel₀ _ hw.ne', neg_neg, exp_log hp, sub_sub_cancel]

/-- The whole TV curve, including panel sizes much smaller or much
larger than the switching window. -/
theorem Tracks.novel_curve (h : G.Tracks s c) {ν p : ProbDist Y ℝ} (hp : Novel ν p ν) :
    Curve (G.advantage ν p) s (success (c * total (Marks.rare ν p))) := by
  have hw := rate_pos h.pos hp
  refine ⟨fun _ _ => ⟨tvDist_nonneg _ _, tvDist_le_one _ _⟩,
    fun n => baseline_mono (G.report ν p n) ν, h.positive, h.rare, ?_,
    (show Continuous (success (c * total (Marks.rare ν p))) by unfold success; fun_prop
      ).continuousOn, ?_, fun δ hd => ⟨_, required_spec hw hd⟩, ?_⟩
  · intro t ht
    exact ⟨sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht hw.le))),
      sub_lt_self _ (exp_pos _)⟩
  · intro t _ u _ htu
    exact sub_lt_sub_left (exp_lt_exp.mpr (neg_lt_neg (mul_lt_mul_of_pos_right htu hw))) _
  intro t ht
  obtain ⟨hn, hx⟩ := rounding h.rare h.positive ht
  simpa only [advantage, observations, success, ← mul_assoc] using h.critical hn hx ν p

theorem Tracks.novel_width (h : G.Tracks s c) {ν p : ProbDist Y ℝ} (hp : Novel ν p ν)
    {δ : ℝ} (hd : δ ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n => leastWidth (G.advantage ν p) δ n * s n) atTop
      (𝓝 (required (c * total (Marks.rare ν p)) δ)) := by
  obtain ⟨ht, he⟩ := required_spec (rate_pos h.pos hp) hd
  have hl := (h.novel_curve hp).least ht
  rwa [he] at hl

end Panel.Gate

namespace Basin

variable {I J X Ω Y : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  {q : Measure X} [IsProbabilityMeasure q] {P : Measure Ω} [IsProbabilityMeasure P]
  {Xs : ℕ → Ω → X} {b : ℕ × Ω → ℝ} {t : ℕ → ℝ}
  [Fintype I] [Fintype J] {D : I → Basin q} {E : J → Basin q}
  {v : I → ℝ} {u : J → ℝ} {i : I} {j : J}

/-- Multiplier of the rarity scale. All tied basins contribute their
prior weights and Wat09 volume amplitudes. -/
def multiplier (D : I → Basin q) (E : J → Basin q) (v : I → ℝ) (u : J → ℝ) (i : I) (j : J) :=
  leadingMass E u j / leadingMass D v i * ((E j).amplitude / (D i).amplitude)

variable (hD : Anchor D v i P Xs b t) (hE : Anchor E u j P Xs b t)
  (hc : Calibrated (D i) (E j) P Xs b t) (ht : PanelClock P b t)
  (hiid : IsIIDSample q Xs P) (ha : ((D i).profile 1).Ahead ((E j).profile 1))

include hD hE hc ha

theorem Anchor.arrival {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) {a : ℝ}
    (hw : Tendsto (fun n => N n * rarity (difficulty (D i) (E j)) t n) atTop (𝓝 a)) :
    (gate D E v u hiid ht).Arrival N P (fun _ => a * multiplier D E v u i j) :=
  (hD.tracks hE hc ht hiid ha).arrival hN hw

variable [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y] {ν p : ProbDist Y ℝ}

/-- The critical window and both tails for any two anchored sums of
empirical evidence with a sensor capable of a novel report. -/
theorem Anchor.novel_curve (hp : Novel ν p ν) :
    Curve ((gate D E v u hiid ht).advantage ν p) (rarity (difficulty (D i) (E j)) t)
      (Gate.success (multiplier D E v u i j * total (Marks.rare ν p))) :=
  (hD.tracks hE hc ht hiid ha).novel_curve hp

/-- Exact leading constant in the minimum panel size. The gate may
test a posterior subset or a tilted posterior cost. -/
theorem Anchor.novel_width (hp : Novel ν p ν) {δ : ℝ} (hd : δ ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n => leastWidth ((gate D E v u hiid ht).advantage ν p) δ n *
      rarity (difficulty (D i) (E j)) t n) atTop
        (𝓝 (-log (1 - δ) / (multiplier D E v u i j * total (Marks.rare ν p)))) :=
  (hD.tracks hE hc ht hiid ha).novel_width hp hd

end Basin
end Rati.SLT.Phase

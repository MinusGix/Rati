/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.Power
import RatiSLT.Phase.GibbsFamily
import RatiSLT.Phase.Sampling

/-!
# The square-root transition for the entire empirical posterior

At effective sample size s = nβ of order √n, the random term is
of constant order in distribution. It can still be unbounded on
one data stream. Only the candidates with optimal (loss, λ, −m)
remain. Their relative probabilities form an exponential family
with base weights given by [Wat09, Theorem 7.1(1)].

The same family describes the weak limit and every subsequential
limit on one typical stream. Even boundary points recur on long
intervals. No assumption of a common reference, full rank, or
collinear likelihoods is needed.
-/

noncomputable section
namespace Rati.SLT.Phase

open Filter MeasureTheory ProbabilityTheory Set Real Topology SingularLearningTheory

variable {I X Ω Ω' : Type*} [MeasurableSpace X] [MeasurableSpace Ω] [MeasurableSpace Ω']
  [Fintype X] [Nonempty X] [MeasurableSingletonClass X] {q : Measure X}
  [IsProbabilityMeasure q] {P : Measure Ω} [IsProbabilityMeasure P] {Xs : ℕ → Ω → X}
  {Q : Measure Ω'} [IsProbabilityMeasure Q] {Z : Ω' → X → ℝ}
  {ω : Ω} {b : ℕ → ℝ} {r c : ℝ}

namespace Frequencies

omit [Nonempty X] in
/-- Evaluate one [Wat09, Theorem 5.9] process at all the centered
indicators, including those of null symbols. -/
theorem bridge (hiid : IsIIDSample q Xs P) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (Q : Measure Ω') (_ : IsProbabilityMeasure Q)
        (Z : Ω' → X → ℝ), Bridge q Xs P Z Q := by
  let f := centered q
  obtain ⟨Ω',mΩ',Q,hQ,⟨E⟩⟩ := convergence_of_empirical_process q
    (Set.range (Coordinates.point (I := X))) (Set.finite_range _).isCompact
    2 ⟨0, by norm_num⟩ (Coordinates.linear f)
    (Coordinates.measurable (fun _ => measurable_of_countable _))
    (ae_of_all _ fun x => (Coordinates.continuous f x).continuousOn)
    (Coordinates.analytic fun _ => Walk.finite_lp _ _) Xs P hiid
  exact ⟨Ω',mΩ',Q,hQ,_,of_process E⟩

/-- A single event independent of all choices of basins, priors
and power calendars. -/
structure Typical (q : Measure X) [IsProbabilityMeasure q] (Xs : ℕ → Ω → X) (ω : Ω) : Prop
    extends Tame q Xs ω where
  small : Tendsto (fun n : ℕ => (log (log n))⁻¹ • fluctuation q Xs n ω) atTop (𝓝 0)
  visits : ∀ z ∈ tangent q, Sustained (fun n => fluctuation q Xs n ω) z
  power : ∀ B : Basin q, B.PowerPath Xs ω
  temper : ∀ (B : Basin q) {b r d c}, Basin.Effective b r d c →
    B.Tempering Xs (Filter.map (fun n => (n, ω)) atTop) (fun x => b x.1)

theorem typical (hiid : IsIIDSample q Xs P) : ∀ᵐ ω ∂P, Typical q Xs ω := by
  obtain ⟨_,_,_,_,_,h⟩ := bridge (Stream.iid q)
  filter_upwards [tame hiid, iterated_bound hiid, h.sustained hiid,
    Basin.ae_tempering_all hiid, Stream.all_prefix Xs P] with ω hw hb hs ht hu
  refine ⟨hw,sublog hb,hs,fun B => ⟨fun u _ h => ht B (fun x => u x.1) 0
    h.log_limit h.diverges, fun n => ?_⟩, fun B b r d c h => ?_⟩
  · exact hu n {ω' | ∀ β, 0 < evidence B.p B.W B.φ β Xs n ω'} (by
    intro ω₁ ω₂ he h₁ β
    have hf : empiricalNegativeLogLikelihood B.p Xs n ω₁ =
        empiricalNegativeLogLikelihood B.p Xs n ω₂ := by
      ext w
      exact congrArg (fun t : ℝ => -t/n) (Finset.sum_congr rfl fun i hi => by
        rw [he i (Finset.mem_range.mp hi)])
    unfold evidence
    rw [← hf]
    exact h₁ β)
      ((ae_regular B.standing B.prior B.zeroSet hiid n).mono fun _ hw β => (hw β).2)
  · obtain ⟨L, hs⟩ := h.small
    exact ht B _ L hs h.diverges

/-- The perturbation multiplying the reference log likelihood. -/
def shift (q : Measure X) (Xs : ℕ → Ω → X) (ω : Ω) (b : ℕ → ℝ) (n : ℕ) :=
  (b n * √n) • fluctuation q Xs n ω

/-- Linear parameter space including structural zeros. -/
def directions (q : Measure X) : Submodule ℝ (X → ℝ) where
  carrier := tangent q
  add_mem' := by
    intro a b ha hb
    exact ⟨by simp only [Pi.add_apply, Finset.sum_add_distrib, ha.1, hb.1, add_zero],
      fun x hx => by simp [ha.2 x hx, hb.2 x hx]⟩
  zero_mem' := by simp [tangent]
  smul_mem' := fun c _ hz => tangent_smul hz c

end Frequencies

open Frequencies

theorem PowerCalendar.of_sqrt_bounds {a A : ℝ} (ha : 0 < a) (hA : 0 < A)
    (h : ∀ᶠ n in atTop, b n * √n ∈ Icc a A) : PowerCalendar b (1 / 2) := by
  refine ⟨by norm_num,by norm_num,a,ha,A,hA,?_⟩
  filter_upwards [h] with n hn
  rw [← sqrt_eq_rpow, show n * b n = (b n * √n) * √n by
    rw [mul_assoc, mul_self_sqrt (Nat.cast_nonneg _), mul_comm]]
  exact ⟨mul_le_mul_of_nonneg_right hn.1 (sqrt_nonneg _),
    mul_le_mul_of_nonneg_right hn.2 (sqrt_nonneg _)⟩

theorem PowerCalendar.of_sqrt (hc : 0 < c)
    (h : Tendsto (fun n => b n * √n) atTop (𝓝 c)) : PowerCalendar b (1 / 2) :=
  of_sqrt_bounds (half_pos hc) (show 0 < c+1 by positivity)
    ((h.eventually_const_le (half_lt_self hc)).and (h.eventually_le_const (lt_add_one _)))

theorem PowerCalendar.sqrt_bound (h : PowerCalendar b r) (hr : r ≤ 1 / 2) :
    ∃ K > (0:ℝ), ∀ᶠ n in atTop, |b n * √n| ≤ K := by
  obtain ⟨_,_,K,hk,he⟩ := h.scale
  refine ⟨K,hk,?_⟩
  filter_upwards [he, h.positive, eventually_ge_atTop 1] with n hn hp h₁
  have h₁' : (1:ℝ) ≤ n := by exact_mod_cast h₁
  have ht := rpow_le_rpow_of_exponent_le h₁' hr
  rw [← sqrt_eq_rpow] at ht
  rw [abs_of_nonneg (by positivity)]
  apply le_of_mul_le_mul_right _ (sqrt_pos.mpr (zero_lt_one.trans_le h₁'))
  rw [mul_assoc, mul_self_sqrt (Nat.cast_nonneg _), mul_comm (b n)]
  exact hn.2.trans (mul_le_mul_of_nonneg_left ht hk.le)

theorem PowerCalendar.sqrt_log (h : PowerCalendar b r) (hr : r < 1 / 2) :
    Tendsto (fun n => b n * √n * log (log n)) atTop (𝓝 0) := by
  obtain ⟨_,_,K,hk,he⟩ := h.scale
  have ht := ((isLittleO_log_rpow_atTop (sub_pos.mpr hr)).tendsto_div_nhds_zero.comp
    tendsto_natCast_atTop_atTop).const_mul K
  rw [mul_zero] at ht
  refine squeeze_zero' ?_ ?_ ht
  · filter_upwards [h.positive,(tendsto_log_atTop.comp Profile.log_top).eventually_ge_atTop 0]
      with n hn hp
    exact mul_nonneg (by positivity) hp
  filter_upwards [he,h.positive,eventually_gt_atTop 0,Profile.log_top.eventually_gt_atTop 0]
    with n hn hb hn' hl
  have hp : (0:ℝ) < n := by positivity
  simp only [Function.comp_def, rpow_sub hp, ← sqrt_eq_rpow]
  apply le_trans (mul_le_mul_of_nonneg_left (log_le_self hl.le) (by positivity))
  rw [div_div_eq_mul_div, ← mul_div_assoc, mul_left_comm K]
  have hs : b n * √n ≤ K * (n : ℝ) ^ r / √n := by
    rw [le_div_iff₀ (by positivity),mul_assoc,mul_self_sqrt hp.le,mul_comm (b n)]
    exact hn.2
  convert mul_le_mul_of_nonneg_right hs hl.le using 1
  ring

section

omit [MeasurableSpace Ω] [MeasurableSingletonClass X]

theorem Frequencies.Typical.small_shift (hw : Typical q Xs ω) (h : PowerCalendar b r)
    (hr : r ≤ 1 / 2) :
    Tendsto (fun n : ℕ => (log (log n))⁻¹ • shift q Xs ω b n) atTop (𝓝 0) := by
  obtain ⟨K,hk,he⟩ := h.sqrt_bound hr
  have ht := hw.small.norm.const_mul K
  rw [norm_zero,mul_zero] at ht
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [he] with n hn
  rw [shift,smul_comm,norm_smul,norm_eq_abs]
  exact mul_le_mul_of_nonneg_right hn (norm_nonneg _)

theorem Frequencies.Typical.shift_zero (hw : Typical q Xs ω) (h : PowerCalendar b r)
    (hr : r < 1 / 2) : Tendsto (shift q Xs ω b) atTop (𝓝 0) := by
  have ht := (h.sqrt_log hr).smul hw.small
  rw [zero_smul] at ht
  refine ht.congr' ?_
  filter_upwards [(tendsto_log_atTop.comp Profile.log_top).eventually_gt_atTop 0] with n hn
  change 0 < log (log (n:ℝ)) at hn
  rw [smul_smul, mul_assoc, mul_inv_cancel₀ hn.ne', mul_one]
  rfl

end

/-- A bounded, strictly positive continuous feedback rule on standardized
counts. At the critical scale it prescribes β√n up to vanishing error. -/
structure TemperatureRule (a : (X → ℝ) → ℝ) : Prop where
  cont : Continuous a
  band : ∃ m > (0:ℝ), ∃ M > (0:ℝ), ∀ z, a z ∈ Icc m M

namespace TemperatureRule

variable {a : (X → ℝ) → ℝ}

omit [Fintype X] [Nonempty X] [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem constant (hc : 0 < c) : TemperatureRule (fun _ : X → ℝ => c) :=
  ⟨continuous_const,c,hc,c,hc,fun _ => ⟨le_rfl,le_rfl⟩⟩

omit [Nonempty X] [MeasurableSingletonClass X] [IsProbabilityMeasure q] in
/-- Such a feedback may change the distribution but cannot remove
directions or leave a hole along any ray. -/
theorem covers (ha : TemperatureRule a) {y : X → ℝ} (hy : y ∈ tangent q) :
    ∃ z ∈ tangent q, a z • z = y := by
  obtain ⟨m,hm,_,_,hh⟩ := ha.band
  let f (t : ℝ) := a (t • y) * t
  have hf : Continuous f := (ha.cont.comp (continuous_id.smul continuous_const)).mul continuous_id
  have hu : 1 ∈ Icc (f 0) (f m⁻¹) := by
    refine ⟨by simp [f],?_⟩
    exact (mul_inv_cancel₀ hm.ne').symm.le.trans
      (mul_le_mul_of_nonneg_right (hh _).1 (by positivity))
  obtain ⟨t,_,ht⟩ := intermediate_value_Icc (by positivity : 0 ≤ m⁻¹) hf.continuousOn hu
  refine ⟨_,tangent_smul hy t,?_⟩
  rw [smul_smul, show a (t • y) * t = 1 from ht, one_smul]

omit [Fintype X] [Nonempty X] [MeasurableSingletonClass X] [MeasurableSpace X] in
theorem bounds (ha : TemperatureRule a) :
    ∃ m > (0:ℝ), ∃ M > (0:ℝ), ∃ ε > (0:ℝ), ∀ z u, |u - a z| < ε → u ∈ Icc m M := by
  obtain ⟨m,hm,M,hM,hh⟩ := ha.band
  refine ⟨m/2, by positivity,M+m/2, by positivity,m/2, by positivity,fun z u hu => ?_⟩
  exact ⟨by linarith [(abs_lt.mp hu).1,(hh z).1], by linarith [(abs_lt.mp hu).2,(hh z).2]⟩

omit [Fintype X] [Nonempty X] [MeasurableSingletonClass X] [MeasurableSpace X] in
theorem calendar (ha : TemperatureRule a) {x : ℕ → X → ℝ}
    (h : Tendsto (fun n => b n * √n - a (x n)) atTop (𝓝 0)) :
    PowerCalendar b (1 / 2) := by
  obtain ⟨m,hm,M,hM,ε,hε,hu⟩ := ha.bounds
  have ht := h.abs
  rw [abs_zero] at ht
  exact PowerCalendar.of_sqrt_bounds hm hM
    ((ht.eventually_lt_const hε).mono fun n hn => hu (x n) _ hn)

end TemperatureRule

variable {a : (X → ℝ) → ℝ}

namespace Basin

variable {B C : Basin q} {D : I → Basin q} {v : I → ℝ}

def champions (D : I → Basin q) := {i | Optimal (profiles D 1) i}

omit [IsProbabilityMeasure q] [Fintype X] [Nonempty X] [MeasurableSingletonClass X] in
theorem champions_nonempty [Finite I] [Nonempty I] (D : I → Basin q) :
    (champions D).Nonempty := exists_optimal _

/-- Deterministic part of free energy at effective sample size s. -/
def meanScore (B : Basin q) (s : ℝ) :=
  s * B.loss + B.lam * log s - (B.m - 1 : ℝ) * log (log s)

/-- The additive shift v encodes relative model priors as negative
log weights. The local amplitude includes each within-model prior. -/
def intercept (D : I → Basin q) (v : I → ℝ) (i : I) := log (D i).amplitude - v i

def response (D : I → Basin q) (z : X → ℝ) (i : I) := pairing z (D i).reference

def criticalMass [Fintype I] (D : I → Basin q) (v : I → ℝ) (z : X → ℝ) :=
  Gibbs.law (champions D) (intercept D v + response D z)

/-- Actual posterior vector, computed from integrated empirical
likelihoods. -/
def trajectory [Fintype I] [Nonempty I] (D : I → Basin q) (Xs : ℕ → Ω → X) (ω : Ω)
    (b : ℕ → ℝ) (v : I → ℝ) (n : ℕ) := (posterior (path D Xs ω b v n)).prob

omit [MeasurableSingletonClass X] [Nonempty X] in
theorem criticalMass_continuous [Fintype I] [Nonempty I] (D : I → Basin q) (v : I → ℝ) :
    Continuous (criticalMass D v) :=
  (Gibbs.continuous (champions_nonempty D)).comp
    (continuous_const.add (continuous_pi fun i => pairing_continuous (D i).reference))

section
omit [MeasurableSpace Ω]

omit [Nonempty X] in
theorem fit_eq (B : Basin q) (ω : Ω) (b : ℕ → ℝ) {n : ℕ} (hn : 0 < n) :
    b n * (n * B.fit Xs (n,ω)) + pairing (shift q Xs ω b n) B.reference =
      n * b n * B.loss := by
  have hp : (0:ℝ) < n := by positivity
  rw [shift, pairing_smul, sample_eq, mul_assoc (b n) (√n),
    mul_inv_cancel_left₀ (sqrt_pos.mpr hp).ne']
  simp only [fit, loss, reference, expectedNegativeLogLikelihood, empiricalNegativeLogLikelihood,
    mul_div_cancel₀ _ hp.ne']
  ring

omit [Nonempty X] in
/-- Simultaneous additive expansion, with the observable counts
carrying the entire random term. -/
theorem PowerPath.expand (hb : B.PowerPath Xs ω) (h : PowerCalendar b r) :
    Tendsto (fun n => B.energy (b n) Xs (n,ω) + log B.amplitude +
      pairing (shift q Xs ω b n) B.reference - B.meanScore (n * b n)) atTop (𝓝 0) := by
  have ht := (tendsto_map'_iff.mp (hb.tempering b r h).energy_limit).add_const (log B.amplitude)
  rw [neg_add_cancel] at ht
  refine ht.congr' ?_
  filter_upwards [h.diverges.eventually_gt_atTop 1,eventually_gt_atTop 0] with n hn hn'
  have hp := one_pos.trans hn
  simp only [Function.comp_def, approximation, laplaceScale, meanScore,
    log_mul (rpow_pos_of_pos hp _).ne' (rpow_pos_of_pos (log_pos hn) _).ne',
    log_rpow hp, log_rpow (log_pos hn)]
  linarith [B.fit_eq (Xs := Xs) ω b hn']

omit [MeasurableSingletonClass X] in
private theorem effect (hw : Typical q Xs ω) (h : PowerCalendar b r) (hr : r ≤ 1 / 2)
    (f : X → ℝ) :
    Tendsto (fun n : ℕ => pairing (shift q Xs ω b n) f / log (log n)) atTop (𝓝 0) := by
  have ht := ((pairing_continuous f).tendsto _).comp (hw.small_shift h hr)
  simpa only [Function.comp_def, pairing_smul, inv_mul_eq_div,
    show pairing 0 f = 0 by simp [pairing]] using ht

private theorem precision (B : Basin q) (hw : Typical q Xs ω) (h : PowerCalendar b r)
    (hr : r ≤ 1 / 2) :
    Tendsto (fun n : ℕ => (B.energy (b n) Xs (n,ω) -
      ((n * b n) * B.loss + B.lam * log (n * b n))) / log (log n))
      atTop (𝓝 (1 - B.m : ℝ)) := by
  have ht := (hw.power B).expand h
  have hh := h.log_scale.log h.pos.ne'
  have hl : Tendsto (fun n : ℕ => log (log n)) atTop atTop :=
    tendsto_log_atTop.comp Profile.log_top
  have hu := ((ht.sub_const (log B.amplitude)).add (hh.const_mul (1 - B.m : ℝ))).div_atTop hl
  have he := (hu.sub (effect hw h hr B.reference)).add_const (1 - B.m : ℝ)
  rw [sub_zero,zero_add] at he
  refine he.congr' ?_
  filter_upwards [hl.eventually_gt_atTop 0,h.diverges.eventually_gt_atTop 1,
    Profile.log_top.eventually_gt_atTop 0] with n hn hs hn'
  rw [log_div (log_pos hs).ne' hn'.ne']
  unfold meanScore
  field_simp
  ring

/-- At or below the square-root scale the lexicographic comparison
works even at distinct references. -/
theorem sqrt_gap (hw : Typical q Xs ω) (h : PowerCalendar b r) (hr : r ≤ 1 / 2)
    (hbc : (B.profile 1).Ahead (C.profile 1)) :
    Tendsto (fun n => C.energy (b n) Xs (n,ω) - B.energy (b n) Xs (n,ω)) atTop atTop := by
  have hp := (precision C hw h hr).sub (precision B hw h hr)
  rcases (Profile.basin_ahead_iff one_pos).mp hbc with h' | ⟨he, h' | ⟨hl, hm⟩⟩
  · exact (hw.power B).wins (hw.power C) hw.toTame h (.inl h')
  · refine Profile.gap_of_linear Profile.log_top ?_ (mul_pos (sub_pos.mpr h') h.pos)
    have hg := (hp.mul Profile.logLog_div_log).add (h.log_scale.const_mul (C.lam - B.lam))
    rw [mul_zero,zero_add] at hg
    refine hg.congr' ?_
    filter_upwards [(tendsto_log_atTop.comp Profile.log_top).eventually_gt_atTop 0] with n hn
    change 0 < log (log (n:ℝ)) at hn
    rw [he, ← sub_div, div_mul_div_cancel₀ hn.ne']
    ring
  refine Profile.gap_of_linear (tendsto_log_atTop.comp Profile.log_top) ?_ (sub_pos.mpr
    (sub_lt_sub_left (Nat.cast_lt (α := ℝ) |>.mpr hm) 1))
  simpa only [he,hl,← sub_div,sub_sub_sub_cancel_right,Function.comp_def] using hp

variable [Fintype I] [Nonempty I]

/-- Almost sure approximation by the Gibbs family on the optimal
stratum, evaluated at the *actual* empirical perturbation. Applies
simultaneously to all bounded adaptive power prefactors. -/
theorem tracks_critical (D : I → Basin q) (hw : Typical q Xs ω) (h : PowerCalendar b r)
    (hr : r ≤ 1 / 2) (v : I → ℝ) :
    Tendsto (fun n => trajectory D Xs ω b v n -
      criticalMass D v (shift q Xs ω b n)) atTop (𝓝 0) := by
  refine Gibbs.posterior_tracks (u := path D Xs ω b v)
    (v := fun n => intercept D v + response D (shift q Xs ω b n))
    (champions_nonempty D) ?_ ?_
  · intro i hi
    obtain ⟨j,hj⟩ := not_forall.mp (show ¬ Optimal (profiles D 1) i from hi)
    have hg := sqrt_gap (B := D j) (C := D i) hw h hr (not_not.mp hj)
    refine ⟨j,?_⟩
    exact (hg.atTop_add (tendsto_const_nhds (x := v i - v j))).congr fun n => by
      simp only [path,energies,Pi.add_apply]
      ring
  intro i hi j hj
  have he : (D i).profile 1 = (D j).profile 1 :=
    Optimal.eq_of_optimal (s := profiles D 1) hi hj
  have he' : ∀ t, (D i).meanScore t = (D j).meanScore t := by
    intro t
    simpa only [profile,Profile.basin,one_mul,meanScore] using
      congrArg (fun a => t * a.linear + a.logCoeff * log t - a.logLogCoeff * log (log t)) he
  have ht := ((hw.power (D i)).expand h).sub ((hw.power (D j)).expand h)
  rw [sub_zero] at ht
  exact ht.congr fun n => by
    simp only [path,energies,Pi.add_apply,intercept,response,he']
    ring

/-- Below the square-root window the full posterior converges
almost surely. Tied optimal basins retain their relative amplitudes. -/
theorem subcritical (D : I → Basin q) (hw : Typical q Xs ω) (h : PowerCalendar b r)
    (hr : r < 1 / 2) (v : I → ℝ) :
    Tendsto (trajectory D Xs ω b v) atTop (𝓝 (criticalMass D v 0)) := by
  have ht := ((criticalMass_continuous D v).tendsto _).comp (hw.shift_zero h hr)
  simpa only [Function.comp_def,sub_add_cancel,zero_add] using
    (tracks_critical D hw h hr.le v).add ht

/-- At the square-root scale every cluster point is a recurrent
plateau. For any tolerance there are infinitely many starting
dates n with this accuracy through n + ⌊δn⌋, for some δ > 0. -/
theorem controlled_sustained (D : I → Basin q) (hw : Typical q Xs ω)
    (ha : TemperatureRule a)
    (h : Tendsto (fun n => b n * √n - a (fluctuation q Xs n ω)) atTop (𝓝 0))
    (v : I → ℝ) {p : I → ℝ} (hp : p ∈ closure (criticalMass D v '' tangent q)) :
    Sustained (trajectory D Xs ω b v) p := by
  refine ((sustained_closed (trajectory D Xs ω b v)).closure_subset_iff.mpr ?_) hp
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨y,hy,he⟩ := ha.covers hz
  have hs := (hw.visits _ hy).pair h
  let f (p : (X → ℝ) × ℝ) := criticalMass D v ((p.2 + a p.1) • p.1)
  have hf : Continuous f := (criticalMass_continuous D v).comp
    ((continuous_snd.add (ha.cont.comp continuous_fst)).smul continuous_fst)
  have ht : Sustained (fun n => criticalMass D v (shift q Xs ω b n))
      (criticalMass D v z) := by
    simpa only [f, shift, sub_add_cancel, zero_add, he] using hs.map hf.continuousAt
  have hu := ht.pair (tracks_critical D hw (ha.calendar h) le_rfl v)
  change Sustained (trajectory D Xs ω b v) (criticalMass D v z)
  simpa only [Pi.add_apply,add_sub_cancel,add_zero] using
    hu.map (continuous_fst.add continuous_snd).continuousAt

theorem critical_sustained (D : I → Basin q) (hw : Typical q Xs ω)
    (hc : 0 < c) (h : Tendsto (fun n => b n * √n) atTop (𝓝 c)) (v : I → ℝ)
    {p : I → ℝ} (hp : p ∈ closure (criticalMass D v '' tangent q)) :
    Sustained (trajectory D Xs ω b v) p :=
  controlled_sustained D hw (TemperatureRule.constant hc)
    (by simpa only [sub_self] using h.sub_const c) v hp

/-- There are no other limits, even when the relative scale is
chosen using the data and does not converge. -/
theorem critical_upper (D : I → Basin q) (hw : Typical q Xs ω)
    (h : PowerCalendar b r) (hr : r ≤ 1 / 2) (v : I → ℝ)
    {p : I → ℝ} (hp : MapClusterPt p atTop (trajectory D Xs ω b v)) :
    p ∈ closure (criticalMass D v '' tangent q) := by
  obtain ⟨φ,hφ,ht⟩ := hp.tendsto_subseq
  have he := ht.sub ((tracks_critical D hw h hr v).comp hφ.tendsto_atTop)
  simp only [Function.comp_def,sub_sub_cancel,sub_zero] at he
  exact mem_closure_of_tendsto he (Eventually.of_forall fun n => ⟨_,
    tangent_smul (sample_mem hw.support (φ n)) _,rfl⟩)

/-- Equivalence of long recurrence and ordinary recurrence. -/
theorem critical_recurrent (D : I → Basin q) (hw : Typical q Xs ω)
    (hc : 0 < c) (h : Tendsto (fun n => b n * √n) atTop (𝓝 c)) (v p : I → ℝ) :
    Sustained (trajectory D Xs ω b v) p ↔ MapClusterPt p atTop (trajectory D Xs ω b v) :=
  ⟨fun hp => hp.cluster, fun hp => critical_sustained D hw hc h v
    (critical_upper D hw (PowerCalendar.of_sqrt hc h) le_rfl v hp)⟩

end

omit [Nonempty X] [MeasurableSingletonClass X] [IsProbabilityMeasure q] in
private def scoreMap (D : I → Basin q) : directions q →ₗ[ℝ] (I → ℝ) where
  toFun z := response D z
  map_add' := by
    intro x y
    ext i
    simp only [response,pairing,Submodule.coe_add,Pi.add_apply,add_mul,Finset.sum_add_distrib,
      add_div]
  map_smul' := by
    intro c z
    ext i
    exact pairing_smul _ _ _

variable [Fintype I] [Nonempty I]

omit [Nonempty X] [MeasurableSingletonClass X] in
theorem critical_closure (D : I → Basin q) (v p : I → ℝ) :
    p ∈ closure (criticalMass D v '' tangent q) ↔
      ∃ y ∈ tangent q, ∃ z ∈ tangent q, p =
        Gibbs.law (Gibbs.face (champions D) (response D y)) (intercept D v + response D z) := by
  have hh : criticalMass D v '' tangent q =
      range fun z => Gibbs.law (champions D) (intercept D v + scoreMap D z) := by
    ext p
    exact ⟨fun ⟨z,hz,he⟩ => ⟨⟨z,hz⟩,he⟩,fun ⟨z,he⟩ => ⟨z.val,z.property,he⟩⟩
  rw [hh,Gibbs.closure_iff (champions_nonempty _)]
  exact ⟨fun ⟨y,z,he⟩ => ⟨y.val,y.property,z.val,z.property,he⟩,
    fun ⟨y,hy,z,hz,he⟩ => ⟨⟨y,hy⟩,⟨z,hz⟩,he⟩⟩

omit [MeasurableSpace Ω] in
/-- The full cluster law at nβ ∼ c√n. The first feasible direction
exposes the support inside the best stratum. The second determines
the mixing weights. The set is independent of c > 0. -/
theorem critical_clusters (D : I → Basin q) (hw : Typical q Xs ω)
    (hc : 0 < c) (h : Tendsto (fun n => b n * √n) atTop (𝓝 c)) (v p : I → ℝ) :
    MapClusterPt p atTop (trajectory D Xs ω b v) ↔
      ∃ y ∈ tangent q, ∃ z ∈ tangent q, p =
        Gibbs.law (Gibbs.face (champions D) (response D y)) (intercept D v + response D z) := by
  rw [← critical_closure]
  exact ⟨critical_upper D hw (PowerCalendar.of_sqrt hc h) le_rfl v,
    fun hp => (critical_sustained D hw hc h v hp).cluster⟩

/-! ## Weak limit, including temperatures estimated on the same sample -/

variable {u : ℕ → Ω → ℝ}

omit [Fintype X] [Nonempty X] [MeasurableSingletonClass X] [IsProbabilityMeasure P]
  [IsProbabilityMeasure q] in
theorem trajectory_measurable (D : I → Basin q) (hiid : IsIIDSample q Xs P)
    (hu : ∀ n, AEMeasurable (u n) P) (v : I → ℝ) (n : ℕ) :
    AEMeasurable (fun ω => trajectory D Xs ω (fun k => u k ω) v n) P := by
  have hm (i : I) : AEMeasurable (fun ω => path D Xs ω (fun k => u k ω) v n i) P :=
    (adaptive_energy_measurable (D i).standing.measurable
      ((D i).prior.continuousOn.integrableOn_compact (D i).standing.compact)
      hiid (hu n) n).add_const _
  refine AEMeasurable.of_eval fun i => ?_
  simp only [trajectory,posterior_apply]
  exact (hm i).neg.exp.div (Finset.aemeasurable_fun_sum _ fun j _ => (hm j).neg.exp)

omit [Nonempty X] [MeasurableSingletonClass X] in
private theorem approximation_measurable (D : I → Basin q) (h : Bridge q Xs P Z Q)
    (hu : ∀ n, AEMeasurable (u n) P) (v : I → ℝ) (n : ℕ) :
    AEMeasurable (fun ω => criticalMass D v (shift q Xs ω (fun k => u k ω) n)) P :=
  (criticalMass_continuous D v).measurable.comp_aemeasurable
    (((hu n).mul_const _).smul (h.limit.forall_aemeasurable n))

/-- The compact band need only hold with high probability. In
particular it need not eventually hold on any sample trajectory. -/
theorem tracks_inMeasure (D : I → Basin q) (hiid : IsIIDSample q Xs P)
    (hu : ∀ n, AEMeasurable (u n) P) {m M : ℝ} (hm : 0 < m) (hm' : m ≤ M)
    (h : ∀ᶠ x in inProbability P, u x.1 x.2 * √x.1 ∈ Icc m M) (v : I → ℝ) :
    TendstoInMeasure P (fun n ω => trajectory D Xs ω (fun k => u k ω) v n -
      criticalMass D v (shift q Xs ω (fun k => u k ω) n)) atTop (fun _ => 0) := by
  obtain ⟨_,_,_,_,_,hd⟩ := bridge hiid
  let t (n : ℕ) (ω : Ω) := max m (min M (u n ω * √n)) / √n
  have ht (n : ℕ) : AEMeasurable (t n) P :=
    (aemeasurable_const.max (aemeasurable_const.min ((hu n).mul_const _))).div_const _
  let Y (w : ℕ → Ω → ℝ) (x : ℕ × Ω) :=
    trajectory D Xs x.2 (fun k => w k x.2) v x.1 -
      criticalMass D v (shift q Xs x.2 (fun k => w k x.2) x.1)
  have he : Tendsto (Y t) (inProbability P) (𝓝 0) := by
    refine tendsto_inProbability_iff.mpr (tendstoInMeasure_of_tendsto_ae (fun n =>
      ((trajectory_measurable D hiid ht v n).sub
        (approximation_measurable D hd ht v n)).aestronglyMeasurable) ?_)
    filter_upwards [typical hiid] with ω hw
    refine tracks_critical D hw (PowerCalendar.of_sqrt_bounds hm (hm.trans_le hm') ?_) le_rfl v
    filter_upwards [eventually_gt_atTop 0] with n hn
    unfold t
    rw [div_mul_cancel₀ _ (by positivity)]
    exact ⟨le_max_left ..,max_le hm' (min_le_left ..)⟩
  refine (tendsto_inProbability_iff (f := Y u)).mp (he.congr' ?_)
  filter_upwards [h,horizon.eventually (eventually_gt_atTop 0)] with x hx hn
  change 0 < x.1 at hn
  have htu : t x.1 x.2 = u x.1 x.2 := by
    unfold t
    rw [min_eq_right hx.2,max_eq_right hx.1,mul_div_cancel_right₀ _ (by positivity)]
  simp only [Y,trajectory,path,shift,htu]

/-- Weak limit for estimated feedback. Its law is a continuous
transform of one Gaussian vector. Only convergence *in probability*
of the feedback error is needed. -/
theorem controlled_weak (D : I → Basin q) (hiid : IsIIDSample q Xs P) (h : Bridge q Xs P Z Q)
    (ha : TemperatureRule a) (hu : ∀ n, AEMeasurable (u n) P)
    (he : TendstoInMeasure P (fun n ω => u n ω * √n - a (fluctuation q Xs n ω))
      atTop (fun _ => 0)) (v : I → ℝ) :
    TendstoInDistribution (fun n ω => trajectory D Xs ω (fun k => u k ω) v n)
      atTop (fun ω => criticalMass D v (a (Z ω) • Z ω)) (fun _ => P) Q := by
  obtain ⟨m,hm,M,_,ε,hε,hb⟩ := ha.bounds
  have hm' := (hb 0 (a 0) (by simpa only [sub_self,abs_zero] using hε))
  have ht := ((tendsto_inProbability_iff (f := fun x =>
    u x.1 x.2 * √x.1 - a (fluctuation q Xs x.1 x.2))).mpr he).abs
  rw [abs_zero] at ht
  have hh := tracks_inMeasure D hiid hu hm (hm'.1.trans hm'.2)
    ((ht.eventually_lt_const hε).mono fun x hx => hb _ _ hx) v
  let f (p : (X → ℝ) × ℝ) := criticalMass D v ((p.2 + a p.1) • p.1)
  have hf : Continuous f := (criticalMass_continuous D v).comp
    ((continuous_snd.add (ha.cont.comp continuous_fst)).smul continuous_fst)
  have hl := TendstoInDistribution.continuous_comp_prodMk_of_tendstoInMeasure_const hf
    h.limit he (fun n => ((hu n).mul_const _).sub
      (ha.cont.measurable.comp_aemeasurable (h.limit.forall_aemeasurable n)))
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ ?_ hh
    (trajectory_measurable D hiid hu v)
  simpa only [f,shift,sub_add_cancel,zero_add] using hl

/-- A Gaussian softmax on the best stratum at a constant asymptotic
scale. The inverse temperature itself can be random. -/
theorem critical_weak (D : I → Basin q) (hiid : IsIIDSample q Xs P) (h : Bridge q Xs P Z Q)
    (hc : 0 < c) (hu : ∀ n, AEMeasurable (u n) P)
    (he : TendstoInMeasure P (fun n ω => u n ω * √n) atTop (fun _ => c)) (v : I → ℝ) :
    TendstoInDistribution (fun n ω => trajectory D Xs ω (fun k => u k ω) v n)
      atTop (fun ω => criticalMass D v (c • Z ω)) (fun _ => P) Q := by
  refine controlled_weak D hiid h (TemperatureRule.constant hc) hu ?_ v
  have ht := ((tendsto_inProbability_iff (f := fun x =>
    u x.1 x.2 * √x.1)).mpr he).sub_const c
  rw [sub_self] at ht
  exact tendsto_inProbability_iff.mp ht

omit [Nonempty X] in
/-- Support of the limiting law, including the boundary of the
Gibbs family. Feedback can redistribute probabilities without
changing this support. -/
theorem controlled_support (D : I → Basin q) (h : Bridge q Xs P Z Q)
    (ha : TemperatureRule a) (v : I → ℝ) :
    (Q.map (fun ω => criticalMass D v (a (Z ω) • Z ω))).support =
      closure (criticalMass D v '' tangent q) := by
  let f (z : X → ℝ) := criticalMass D v (a z • z)
  have hf : Continuous f := (criticalMass_continuous D v).comp (ha.cont.smul continuous_id)
  change (Q.map (f ∘ Z)).support = _
  rw [← AEMeasurable.map_map_of_aemeasurable hf.measurable.aemeasurable
    h.limit.aemeasurable_limit]
  apply le_antisymm
  · refine Measure.support_subset_of_isClosed isClosed_closure ?_
    change ∀ᵐ y ∂(Q.map Z).map f, y ∈ closure (criticalMass D v '' tangent q)
    rw [ae_map_iff (p := fun y => y ∈ closure (criticalMass D v '' tangent q))
      hf.measurable.aemeasurable isClosed_closure.measurableSet]
    filter_upwards [Measure.support_mem_ae (μ := Q.map Z)] with z hz
    rw [h.support] at hz
    exact subset_closure ⟨_,tangent_smul hz _,rfl⟩
  refine Measure.isClosed_support.closure_subset_iff.mpr ?_
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨y,hy,he⟩ := ha.covers hz
  rw [← h.support] at hy
  rw [← he, Measure.support_eq_forall_isOpen]
  intro U hu ho
  rw [Measure.map_apply hf.measurable ho.measurableSet]
  exact (Measure.mem_support_iff_forall _).mp hy _ (hf.continuousAt (ho.mem_nhds hu))

/-- On one typical stream the recurrent plateaus, the entire
cluster set and the support of the Gaussian limit agree. -/
theorem support_recurrent (D : I → Basin q) (hw : Typical q Xs ω)
    (h : Bridge q Xs P Z Q) (ha : TemperatureRule a)
    (he : Tendsto (fun n => b n * √n - a (fluctuation q Xs n ω)) atTop (𝓝 0))
    (v p : I → ℝ) :
    (p ∈ (Q.map (fun ω => criticalMass D v (a (Z ω) • Z ω))).support ↔
      Sustained (trajectory D Xs ω b v) p) ∧
    (Sustained (trajectory D Xs ω b v) p ↔ MapClusterPt p atTop (trajectory D Xs ω b v)) := by
  rw [controlled_support D h ha]
  have hu := critical_upper D hw (ha.calendar he) le_rfl v (p := p)
  have hl := controlled_sustained D hw ha he v (p := p)
  exact ⟨⟨hl,fun hp => hu hp.cluster⟩,⟨fun hp => hp.cluster,hl ∘ hu⟩⟩

/-! ## Which observables stay stable? -/

section Reports

omit [MeasurableSpace Ω]

/-- Within the best stratum, group labels by their predictive law at
the reference, ignoring null letters. -/
def referenceClass (D : I → Basin q) (i : I) : Set I :=
  {j ∈ champions D | (D j).reference =ᵐ[q] (D i).reference}

def classMass (D : I → Basin q) (v : I → ℝ) (i : I) :=
  Gibbs.law (referenceClass D i) (intercept D v)

omit [Fintype I] [Nonempty I] [Nonempty X] in
theorem response_eq_iff {i j : I} (he : (D j).loss = (D i).loss) :
    (∀ z ∈ tangent q, response D z j = response D z i) ↔
      (D j).reference =ᵐ[q] (D i).reference := by
  constructor
  · intro h
    refine ae_iff_of_countable.mpr fun y hy => ?_
    let z (x : X) := centered q x y
    have hp (f : X → ℝ) : pairing z f = f y - ∫ x, f x ∂q := by
      rw [pairing,show ∑ x, z x * f x = _ from centered_sum q f y]
      ring
    have hz : z ∈ tangent q := by
      rw [tangent_iff]
      exact fun f hf => (hp f).trans (sub_eq_zero.mpr (ae_iff_of_countable.mp hf _ hy))
    have ht := h z hz
    rw [response,response,hp,hp] at ht
    change -(∫ x, (D j).reference x ∂q) = -(∫ x, (D i).reference x ∂q) at he
    linarith
  intro h z hz
  refine congrArg (· / (2:ℝ)) (Finset.sum_congr rfl fun x _ => ?_)
  by_cases hx : q {x} = 0
  · simp only [hz.2 x hx,zero_mul]
  rw [ae_iff_of_countable.mp h _ hx]

omit [Fintype I] [Nonempty I] [Nonempty X] in
private theorem score_fiber {i : I} (hi : i ∈ champions D) :
    Gibbs.fiber (champions D) (scoreMap D) i = referenceClass D i := by
  ext j
  refine and_congr_right fun hj => ?_
  have he := Optimal.eq_of_optimal (s := profiles D 1) hj hi
  have hl : (D j).loss = (D i).loss := by
    simpa only [profiles,profile,Profile.basin,one_mul] using congrArg Profile.linear he
  rw [← response_eq_iff hl]
  exact ⟨fun h z hz => h ⟨z,hz⟩,fun h z => h z.val z.property⟩

omit [Fintype X] [Nonempty X] [MeasurableSingletonClass X] [IsProbabilityMeasure q]
  [MeasurableSpace X] [Fintype I] [Nonempty I] in
private theorem band (h : PowerCalendar b (1 / 2)) :
    ∃ m > (0:ℝ), ∃ M, ∀ᶠ n in atTop, b n * √n ∈ Icc m M := by
  obtain ⟨m,hm,M,_,he⟩ := h.scale
  refine ⟨m,hm,M,?_⟩
  filter_upwards [he,eventually_gt_atTop 0] with n hn hp
  rw [← sqrt_eq_rpow, show n * b n = (b n * √n) * √n by
    rw [mul_assoc, mul_self_sqrt (Nat.cast_nonneg _), mul_comm]] at hn
  exact ⟨le_of_mul_le_mul_right hn.1 (by positivity),le_of_mul_le_mul_right hn.2 (by positivity)⟩

/-- Necessity is robust to entirely arbitrary bounded adaptation. If
the class means differ, even avoiding sustained departures from one
fixed level is impossible. -/
theorem class_necessary (D : I → Basin q) (hw : Typical q Xs ω)
    (hb : PowerCalendar b (1 / 2)) (v g : I → ℝ) (L : ℝ)
    (hn : ¬ Departures (fun n => Gibbs.mean (trajectory D Xs ω b v n) g) L) :
    ∀ i ∈ champions D, Gibbs.mean (classMass D v i) g = L := by
  obtain ⟨m,hm,M,he⟩ := band hb
  have hr (y : directions q) :
      ∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧ ∀ n, Gibbs.mean
        (Gibbs.law (champions D) (intercept D v + scoreMap D (t n • y))) g = L := by
    let f (p : ((X → ℝ) × (I → ℝ)) × ℝ) :=
      Gibbs.mean (criticalMass D v (p.2 • p.1.1) + p.1.2) g
    have hf : Continuous f := (Gibbs.mean_continuous g).comp
      (((criticalMass_continuous D v).comp (continuous_snd.smul continuous_fst.fst)).add
        continuous_fst.snd)
    have hu (n : ℕ) : ∃ c ∈ Icc m M, Gibbs.mean
        (criticalMass D v (c • ((n:ℝ) • y.val))) g = L := by
      have hs := (hw.visits _ (tangent_smul y.property (n:ℝ))).pair
        (tracks_critical D hw hb le_rfl v)
      have hh := hs.selection isCompact_Icc he hf (y := L) (by
        simpa only [f,shift,add_sub_cancel] using hn)
      simpa only [f,add_zero] using hh
    choose c hc ht using hu
    refine ⟨fun n => c n * n,tendsto_atTop_mono (fun n =>
      mul_le_mul_of_nonneg_right (hc n).1 (Nat.cast_nonneg _))
      (tendsto_natCast_atTop_atTop.const_mul_atTop hm),fun n => ?_⟩
    rw [mul_smul]
    exact ht n
  intro i hi
  have hh := Gibbs.rigidity (intercept D v) g (scoreMap D) L hr i hi
  rw [score_fiber hi] at hh
  exact hh

/-- A scalar report stabilizes at L exactly when its amplitude- and
prior-weighted mean within *every* optimal reference class equals L.
This includes interior classes and permits arbitrary bounded feedback. -/
theorem stable_iff (D : I → Basin q) (hw : Typical q Xs ω)
    (hb : PowerCalendar b (1 / 2)) (v g : I → ℝ) (L : ℝ) :
    Tendsto (fun n => Gibbs.mean (trajectory D Xs ω b v n) g) atTop (𝓝 L) ↔
      ∀ i ∈ champions D, Gibbs.mean (classMass D v i) g = L := by
  refine ⟨fun ht => class_necessary D hw hb v g L fun h => h.not_tendsto ht,fun h => ?_⟩
  have h' (z : X → ℝ) (hz : z ∈ tangent q) : Gibbs.mean (criticalMass D v z) g = L := by
    refine Gibbs.invariant (intercept D v) g (scoreMap D) L (champions_nonempty D)
      ?_ ⟨z,hz⟩
    intro i hi
    rw [score_fiber hi]
    exact h i hi
  have he := (Gibbs.mean_continuous g).continuousAt.tendsto.comp
    (tracks_critical D hw hb le_rfl v)
  have hz : Gibbs.mean 0 g = 0 := by simp [Gibbs.mean]
  rw [hz] at he
  have ht := he.add_const L
  rw [zero_add] at ht
  refine ht.congr fun n => ?_
  rw [← h' _ (tangent_smul (sample_mem hw.support n) (b n * √n))]
  simp only [Function.comp_def,Gibbs.mean,shift,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib,
    sub_add_cancel]

/-- Failure of stability entails repeated macroscopic departures. -/
theorem departures_iff (D : I → Basin q) (hw : Typical q Xs ω)
    (hb : PowerCalendar b (1 / 2)) (v g : I → ℝ) (L : ℝ) :
    Departures (fun n => Gibbs.mean (trajectory D Xs ω b v n) g) L ↔
      ∃ i ∈ champions D, Gibbs.mean (classMass D v i) g ≠ L := by
  constructor
  · intro h
    by_contra! ht
    exact h.not_tendsto ((stable_iff D hw hb v g L).mpr ht)
  rintro ⟨i,hi,he⟩
  exact by_contra fun hn => he (class_necessary D hw hb v g L hn i hi)

open scoped Classical in
theorem coordinate_iff (D : I → Basin q) (hw : Typical q Xs ω)
    (hb : PowerCalendar b (1 / 2)) (v : I → ℝ) (j : I) (L : ℝ) :
    Tendsto (fun n => trajectory D Xs ω b v n j) atTop (𝓝 L) ↔
      ∀ i ∈ champions D, classMass D v i j = L := by
  simpa only [Gibbs.mean,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true] using
    stable_iff D hw hb v (fun k => if k = j then 1 else 0) L

/-- An exact criterion for the *entire* empirical posterior to settle
at criticality, including arbitrarily oscillatory feedback. -/
theorem converges_iff (D : I → Basin q) (hw : Typical q Xs ω)
    (hb : PowerCalendar b (1 / 2)) (v : I → ℝ) :
    (∃ p, Tendsto (trajectory D Xs ω b v) atTop (𝓝 p)) ↔
      ∀ i ∈ champions D, ∀ j ∈ champions D, (D i).reference =ᵐ[q] (D j).reference := by
  constructor
  · rintro ⟨p,hp⟩ i hi j hj
    have hh := (coordinate_iff D hw hb v i _).mp (tendsto_pi_nhds.mp hp i)
    have ht : 0 < classMass D v i i := Gibbs.pos
      (show i ∈ referenceClass D i from ⟨hi,EventuallyEq.rfl⟩) _
    rw [hh i hi,← hh j hj] at ht
    exact ((Gibbs.pos_iff ..).mp ht).2
  intro h
  refine ⟨criticalMass D v 0,tendsto_pi_nhds.mpr fun i =>
    (coordinate_iff D hw hb v i _).mpr fun j hj => ?_⟩
  have he : referenceClass D j = champions D :=
    Set.ext fun k => ⟨fun hk => hk.1,fun hk => ⟨hk,h k hk j hj⟩⟩
  have hz : response D 0 = 0 := by ext; simp [response,pairing]
  rw [criticalMass,classMass,he,hz,add_zero]

theorem sqrt_vanishes_iff (D : I → Basin q) (hw : Typical q Xs ω)
    (h : PowerCalendar b r) (hr : r ≤ 1 / 2) (v : I → ℝ) (i : I) :
    Tendsto (fun n => trajectory D Xs ω b v n i) atTop (𝓝 0) ↔ i ∉ champions D := by
  rcases hr.eq_or_lt with rfl|hr
  · rw [coordinate_iff D hw h]
    refine ⟨fun he hi => ?_,fun hi j _ => Gibbs.zero
      (show i ∉ referenceClass D j from fun hh => hi hh.1) _⟩
    exact (Gibbs.pos (show i ∈ referenceClass D i from ⟨hi,EventuallyEq.rfl⟩)
      (intercept D v)).ne' (he i hi)
  have ht := tendsto_pi_nhds.mp (subcritical D hw h hr v) i
  exact ⟨fun hu hi => (Gibbs.pos hi _).ne' (tendsto_nhds_unique ht hu), fun hi => by
    simpa only [criticalMass,Gibbs.zero hi] using ht⟩

open Disclosure Disclosure.Dated LogicalInduction LogicalInduction.Imprecise in
/-- Below and at the transition, no disclosure delay can rescue a
discount equal to the posterior share of a champion. Every other
share admits some monotone batch schedule. -/
theorem sqrt_delay_iff (D : I → Basin q) (hw : Typical q Xs ω)
    (h : PowerCalendar b r) (hr : r ≤ 1 / 2) (hv : ∀ i, 0 < v i) (i : I)
    {R : Pay} (hR : PositiveReserve R) :
    (∃ τ : ℕ → ℕ, (∀ n, n ≤ τ n) ∧ Monotone τ ∧ (∀ n, τ (τ n) = τ n) ∧
      IsBidAskLogicalInductor (live τ) payoff Set.univ (book τ (share D i v Xs ω b) R)) ↔
      i ∉ champions D := by
  rw [some_delay_iff (fun n => (share_mem D hv i Xs ω b n).1) hR,
    ← sqrt_vanishes_iff D hw h hr (fun j => -log (v j)) i]
  have he (n : ℕ) (j : I) : exp (-(energies D (b n) Xs (n, ω) j + -log (v j))) =
      v j * evidence (D j).p (D j).W (D j).φ (b n) Xs n ω := by
    rw [energies,energy,freeEnergy,← neg_add,neg_neg,exp_add,
      exp_log ((hw.power (D j)).pos ..),exp_log (hv j),mul_comm]
  simp only [trajectory,path,posterior_apply,Pi.add_apply,he]
  rfl

end Reports

end Basin
end Rati.SLT.Phase

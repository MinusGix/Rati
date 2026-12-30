/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.Recurrence
import RatiSLT.Analytic.VertexMarket
import RatiSLT.Phase.Synchrony

/-!
# Posterior phase diagrams at effective sizes n^r (log n)^d

The scale law is pathwise. The inverse temperature may be chosen from
observations. The same expansion handles ordinary powers, WBIC and
mixtures of polynomial and logarithmic cooling. The first penalty is
r λ log n, the second is (d λ - m + 1) log log n.

Along a line of competing references, at effective sizes growing
faster than √n log n, we classify **all** posterior cluster points
under a local regularity condition on successive temperatures. In
particular the classifier does not require a second-order expansion
of the changing temperature. A discontinuous choice at the scale
of the condition can exclude a whole interval of limiting odds.
-/

noncomputable section
namespace Rati.SLT.Phase

open MeasureTheory Filter Real Set SingularLearningTheory Topology

variable {I X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  {q : Measure X} {P : Measure Ω} {Xs : ℕ → Ω → X}
  {D : I → Basin q} {a : I → ℝ} {f : X → ℝ}
  {b : ℕ → ℝ} {r d c : ℝ}

namespace Basin

/-- Effective size nβ divided by n^r (log n)^d tends to c > 0.
The last field is used for the simultaneous pathwise version of
the local analytic theorem. -/
structure Effective (b : ℕ → ℝ) (r d c : ℝ) : Prop where
  pos : 0 < c
  power : 0 < r
  positive : ∀ᶠ n in atTop, 0 < b n
  rate : Tendsto (fun n => log (n * b n) - r * log n - d * log (log n)) atTop (𝓝 (log c))
  small : ∃ L : ℝ, Tendsto (fun n => b n * log n) atTop (𝓝 L)

namespace Effective

theorem zero (h : Effective b r d c) : Tendsto b atTop (𝓝 0) := by
  obtain ⟨_, ht⟩ := h.small
  refine (ht.div_atTop Profile.log_top).congr' ?_
  filter_upwards [Profile.log_top.eventually_gt_atTop 0] with n hn
  exact mul_div_cancel_right₀ _ hn.ne'

theorem leading (h : Effective b r d c) :
    Tendsto (fun n => log (n * b n) / log n) atTop (𝓝 r) := by
  have he := ((h.rate.div_atTop Profile.log_top).add_const r).add
    (Profile.logLog_div_log.const_mul d)
  rw [zero_add, mul_zero, add_zero] at he
  refine he.congr' ?_
  filter_upwards [Profile.log_top.eventually_gt_atTop 0] with n hn
  field_simp
  ring

theorem diverges (h : Effective b r d c) :
    Tendsto (fun n => n * b n) atTop atTop := by
  have he := Profile.gap_of_linear Profile.log_top h.leading h.power
  refine (tendsto_exp_atTop.comp he).congr' ?_
  filter_upwards [h.positive, eventually_gt_atTop 0] with n hn hn'
  exact exp_log (by positivity)

theorem loglog (h : Effective b r d c) :
    Tendsto (fun n => log (log (n * b n)) - log (log n)) atTop (𝓝 (log r)) := by
  refine (h.leading.log h.power.ne').congr' ?_
  filter_upwards [h.diverges.eventually_gt_atTop 1, Profile.log_top.eventually_gt_atTop 0]
    with n hn hn'
  exact log_div (log_pos hn).ne' hn'.ne'

/-- Both sides of the transition out of the logarithmic windows. -/
theorem large (h : Effective b r d c) (hr : 1 / 2 < r ∨ r = 1 / 2 ∧ 1 < d) :
    Tendsto (fun n => b n * √(n : ℝ) / log n) atTop atTop := by
  have he : Tendsto (fun n : ℕ => log (n * b n) - 1 / 2 * log n - log (log n))
      atTop atTop := by
    rcases hr with hr|⟨rfl, hd⟩
    · refine Profile.gap_of_linear Profile.log_top ?_ (sub_pos.mpr hr)
      have ht := (h.leading.sub_const (1 / 2)).sub Profile.logLog_div_log
      rw [sub_zero] at ht
      refine ht.congr' ?_
      filter_upwards [Profile.log_top.eventually_gt_atTop 0] with n hn
      field_simp
    have hh := (tendsto_log_atTop.comp Profile.log_top).const_mul_atTop (sub_pos.mpr hd)
    refine (h.rate.add_atTop hh).congr fun n => ?_
    simp only [Function.comp_def]
    ring
  refine (tendsto_exp_atTop.comp he).congr' ?_
  filter_upwards [h.positive, Profile.log_top.eventually_gt_atTop 0,
    eventually_gt_atTop 0] with n hn hl hn'
  have hp : 0 < (n : ℝ) := by positivity
  rw [Function.comp_apply, exp_sub, exp_sub, exp_log (by positivity), exp_log hl,
    mul_comm (1 / 2), ← rpow_def_of_pos hp, ← sqrt_eq_rpow]
  congr 1
  rw [div_eq_iff (sqrt_pos.mpr hp).ne', mul_assoc, mul_self_sqrt hp.le, mul_comm]

theorem fine (h : Effective b r d c) (hr : 1 / 2 < r ∨ r = 1 / 2 ∧ 1 < d)
    (hs : Tendsto (fun n => (b (n + 1) / b n - 1) * log n) atTop (𝓝 0)) :
    Walk.FineScale b :=
  ⟨h.positive, h.zero, h.large hr, hs⟩

end Effective

/-- Standard power cooling. The initial value is immaterial. -/
def power (r c : ℝ) (n : ℕ) := c * (n : ℝ) ^ (r - 1)

theorem power_calendar (hr : r ∈ Ioo (0 : ℝ) 1) (hc : 0 < c) :
    PowerCalendar (power r c) r :=
  PowerCalendar.of_scale (v := fun _ => c) hr hc hc (Eventually.of_forall fun _ => ⟨le_rfl, le_rfl⟩)

theorem power_effective (hr : r ∈ Ioo (0 : ℝ) 1) (hc : 0 < c) :
    Effective (power r c) r 0 c := by
  have hh := power_calendar hr hc
  refine ⟨hc, hr.1, hh.positive, tendsto_const_nhds.congr' ?_, 0, hh.log_limit⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hp : 0 < (n : ℝ) := by positivity
  rw [power, rpow_sub hp, rpow_one, mul_left_comm, mul_div_cancel₀ _ hp.ne',
    log_mul hc.ne' (by positivity), log_rpow hp, add_sub_cancel_right, zero_mul, sub_zero]

theorem Cooling.effective (h : Cooling b c) : Effective b 1 (-1) c := by
  have hp : ∀ᶠ n in atTop, 0 < b n :=
    h.rate.eventually (lt_mem_nhds h.pos) |>.mono fun _ hn =>
      pos_of_mul_pos_left hn (log_natCast_nonneg _)
  refine ⟨h.pos, one_pos, hp, ?_, c, h.rate⟩
  refine (h.rate.log h.pos.ne').congr' ?_
  filter_upwards [hp, Profile.log_top.eventually_gt_atTop 0,
    eventually_gt_atTop 0] with n hn hl hn'
  rw [log_mul hn.ne' hl.ne', log_mul (by positivity) hn.ne']
  ring

theorem power_fine (hr : r ∈ Ioo (1 / 2 : ℝ) 1) (hc : 0 < c) :
    Walk.FineScale (power r c) := by
  have hr' : 0 < r := by linarith [hr.1]
  refine (power_effective ⟨hr', hr.2⟩ hc).fine (.inl hr.1) ?_
  refine squeeze_zero_norm' ?_ (Profile.log_div.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hp : 0 < (n : ℝ) := by positivity
  have ht : 1 ≤ ((n : ℝ) + 1) / n := (one_le_div hp).mpr (by linarith)
  have hl := rpow_le_rpow_of_exponent_le ht (show (-1 : ℝ) ≤ r - 1 by linarith)
  have hu := rpow_le_rpow_of_exponent_le ht (sub_nonpos.mpr hr.2.le)
  rw [rpow_neg_one, inv_div] at hl
  rw [rpow_zero] at hu
  rw [power, power, Nat.cast_succ, mul_div_mul_left _ _ hc.ne', ← div_rpow (by positivity) hp.le,
    Real.norm_eq_abs, abs_mul, abs_of_nonpos (sub_nonpos.mpr hu), abs_of_nonneg
      (log_natCast_nonneg _), Function.comp_apply, div_eq_mul_one_div (log n), mul_comm (log n)]
  apply mul_le_mul_of_nonneg_right _ (log_natCast_nonneg _)
  have he : -((n : ℝ) / (n + 1) - 1) = 1 / (n + 1) := by field_simp; ring
  exact le_trans (neg_le_neg (sub_le_sub hl le_rfl)) (he.le.trans
    (one_div_le_one_div_of_le hp (by linarith)))

/-- The correction d to the effective sample size enters at precisely
the same order as multiplicity. -/
def scaleProfile (D : I → Basin q) (r d : ℝ) (i : I) : Profile :=
  ⟨(D i).loss, r * (D i).lam, (D i).m - 1 - d * (D i).lam⟩

variable [IsProbabilityMeasure q]

def scaleOffset (D : I → Basin q) (r c : ℝ) (v : I → ℝ) (i : I) : ℝ :=
  (D i).lam * log c - (D i).amplitude.log - ((D i).m - 1 : ℝ) * log r + v i

omit [MeasurableSpace Ω] in
/-- Additive o(1) expansion of local energy for mixed power and log
scales. The empirical fit is retained without averaging. -/
theorem scale_center (hb : Effective b r d c) (ω : Ω) (v : I → ℝ) (i : I)
    (ht : (D i).Tempering Xs (Filter.map (fun n => (n, ω)) atTop) (fun x => b x.1)) :
    Tendsto (fun n => path D Xs ω b v n i - (b n * (n * (D i).fit Xs (n, ω)) +
      (scaleProfile D r d i).logCoeff * log n -
        (scaleProfile D r d i).logLogCoeff * log (log n)))
      atTop (𝓝 (scaleOffset D r c v i)) := by
  have he := (((hb.rate.const_mul (D i).lam).add (tendsto_map'_iff.mp ht.energy_limit)).sub
    (hb.loglog.const_mul ((D i).m - 1 : ℝ))).add_const (v i)
  rw [scaleOffset, sub_eq_add_neg (_ * log c)]
  refine he.congr' ?_
  filter_upwards [hb.diverges.eventually_gt_atTop 1] with n hn
  have hp := one_pos.trans hn
  simp only [Function.comp_def, approximation, scaleProfile, path, energies, Pi.add_apply,
    laplaceScale, log_mul (rpow_pos_of_pos hp _).ne' (rpow_pos_of_pos (log_pos hn) _).ne',
    log_rpow hp, log_rpow (log_pos hn)]
  ring

section
variable [Fintype X] [Nonempty X] {ω : Ω}
omit [MeasurableSpace Ω]

/-- Normalize the entire path by the effective sample size, on a
single realization of the count bounds and tempering conditions. -/
theorem path_scale (hb : Effective b r d c) (hw : Frequencies.Tame q Xs ω)
    (ht : ∀ i, (D i).Tempering Xs (Filter.map (fun n => (n, ω)) atTop) (fun x => b x.1))
    (v : I → ℝ) (i : I) :
    Tendsto (fun n => path D Xs ω b v n i / (n * b n)) atTop (𝓝 (D i).loss) := by
  have hu := tendsto_map'_iff.mp ((ht i).energy_scale (tendsto_map' ((D i).fit_limit hw)))
  simpa only [add_div, add_zero, path, energies, Pi.add_apply] using!
    hu.add ((tendsto_const_nhds (x := v i)).div_atTop hb.diverges)

theorem OnLine.sharp_of_tame (h : OnLine D a f) (hb : Effective b r d c)
    (hw : Frequencies.Tame q Xs ω)
    (ht : ∀ i, (D i).Tempering Xs (Filter.map (fun n => (n, ω)) atTop) (fun x => b x.1))
    (v : I → ℝ) :
    Line.Sharp (path D Xs ω b v) (scaleProfile D r d) a
      (fun n => b n * Walk.sum f Xs n ω) (scaleOffset D r c v) := by
  constructor
  · intro i j hij
    refine Profile.gap_of_linear hb.diverges ?_ (sub_pos.mpr hij)
    simpa only [sub_div, scaleProfile] using
      (path_scale hb hw ht v j).sub (path_scale hb hw ht v i)
  intro i j hi he
  have hc (k) := scale_center (D := D) hb ω v k (ht k)
  refine ((hc j).sub (hc i)).congr fun n => ?_
  have hh : n * (D i).fit Xs (n, ω) - n * (D j).fit Xs (n, ω) =
      (a j - a i) * Walk.sum f Xs n ω := by
    rw [← contrast_sum, Walk.sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ =>
      ae_iff_of_countable.mp (h.parallel i j hi he) _ (hw.support k)
  change (D j).loss = (D i).loss at he
  simp only [Line.difference, scaleProfile, Profile.score, he]
  linear_combination b n * hh

end

variable [Finite X] [Nonempty X] [MeasurableSingletonClass X] [IsProbabilityMeasure P]

theorem OnLine.scale_sharp (h : OnLine D a f) (hiid : IsIIDSample q Xs P) :
    ∀ᵐ ω ∂P, ∀ b r d c, Effective b r d c → ∀ v : I → ℝ,
      Line.Sharp (path D Xs ω b v) (scaleProfile D r d) a
        (fun n => b n * Walk.sum f Xs n ω) (scaleOffset D r c v) := by
  let := Fintype.ofFinite X
  filter_upwards [Frequencies.tame hiid, ae_tempering_all hiid] with ω hw ht b r d c hb
  obtain ⟨L, hs⟩ := hb.small
  exact h.sharp_of_tame hb hw (fun i => ht (D i) _ L hs hb.diverges)

end Basin

namespace Walk

/-- Visit every displaced log/log-log target, on the same starting
dates for all fixed forward offsets. -/
theorem FineScale.windows {S D : ℕ → ℝ} {C : ℝ} (hb : FineScale b)
    (hw : Crossings S D C) (hs : ∃ K : ℝ, ∀ᶠ n in atTop, |S (n + 1) - S n| ≤ K)
    (w : Line.Window) (z : ℝ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k : ℕ, Tendsto
      (fun n => b (φ n + k) * S (φ n + k) - Line.center w (φ n + k)) atTop (𝓝 z) := by
  let g (n : ℕ) := Line.center w n + z
  have hg : Tendsto (fun n => g n / log n) atTop (𝓝 (ofLex w).1) := by
    simpa only [g, add_div, add_zero] using (Basin.center_ratio w).add
      (tendsto_const_nhds (x := z) |>.div_atTop Profile.log_top)
  have hd : Tendsto (fun n => g (n + 1) - g n) atTop (𝓝 0) := by
    have hh := (Target.log_steps.1.const_mul (ofLex w).1).add
      (Target.log_steps.2.const_mul (ofLex w).2)
    rw [mul_zero, mul_zero, add_zero] at hh
    exact hh.congr fun n => by unfold g Line.center; ring
  obtain ⟨φ, hφ, he⟩ := hb.visit hw hs hg hd
  refine ⟨φ, hφ, fun k => ?_⟩
  simpa only [g, ← sub_sub, sub_add_cancel, zero_add] using (he k).add_const z

end Walk

namespace Basin

/-- Change coordinates in the logarithmic plane. The signed
log-log correction d shears every penalty by the same amount
per unit of the first penalty. -/
def scaleWindow (r d : ℝ) (w : Line.Window) : Line.Window :=
  toLex (r * (ofLex w).1, (ofLex w).2 + d * (ofLex w).1)

theorem scale_ahead (hr : 0 < r) (d : ℝ) (w : Line.Window) (i j : I) :
    (Line.adjust (scaleProfile D r d) a (scaleWindow r d w) i).Ahead
      (Line.adjust (scaleProfile D r d) a (scaleWindow r d w) j) ↔
    (Line.adjust (fixedProfile D) a w i).Ahead (Line.adjust (fixedProfile D) a w j) := by
  simp only [Profile.Ahead, Line.adjust, scaleProfile, fixedProfile, scaleWindow, ofLex_toLex]
  have he (i) : r * (D i).lam - a i * (r * (ofLex w).1) =
      r * ((D i).lam - a i * (ofLex w).1) := by ring
  rw [he i, he j, mul_lt_mul_iff_right₀ hr, mul_right_inj' hr.ne']
  refine or_congr Iff.rfl (and_congr_right fun _ => or_congr Iff.rfl
    (and_congr_right fun hh => ?_))
  constructor <;> intro h <;> linarith [congrArg (d * ·) hh]

theorem scaleWindow_surjective (hr : 0 < r) (d : ℝ) :
    Function.Surjective (scaleWindow r d) := by
  intro w
  refine ⟨toLex ((ofLex w).1 / r, (ofLex w).2 - d * ((ofLex w).1 / r)), ?_⟩
  simp only [scaleWindow, ofLex_toLex, mul_div_cancel₀ _ hr.ne', sub_add_cancel]
  rfl

theorem optimal_scaleWindow (hr : 0 < r) (d : ℝ) (w : Line.Window) (i : I) :
    Optimal (Line.adjust (scaleProfile D r d) a (scaleWindow r d w)) i ↔
      Optimal (Line.adjust (fixedProfile D) a w) i :=
  forall_congr' fun j => not_congr (scale_ahead hr d w j i)

/-- Every exposed fixed-temperature profile remains exposed
throughout this range, including pure multiplicity tie breaks. -/
theorem scale_exposed (hr : 0 < r) (d : ℝ) {i : I}
    (h : Line.Exposed (fixedProfile D) a i) :
    Line.Exposed (scaleProfile D r d) a i := by
  obtain ⟨w, hw⟩ := h
  exact ⟨scaleWindow r d w, fun j hj => (scale_ahead hr d w i j).mpr (hw j hj)⟩

variable [Fintype I] [Nonempty I] [Finite X] [Nonempty X] [MeasurableSingletonClass X]
  [IsProbabilityMeasure q] [IsProbabilityMeasure P]

/-- Complete cluster law. Only the leading asymptotic scale and
local regularity matter. The posterior may be chosen adaptively
on one common event. -/
theorem OnLine.smooth_clusters (h : OnLine D a f) (hiid : IsIIDSample q Xs P) :
    ∀ᵐ ω ∂P, ∀ b r d c, Effective b r d c → Walk.FineScale b → ∀ v : I → ℝ,
      Line.ClusterLaw (path D Xs ω b v)
        (Line.Mixture (scaleProfile D r d) a (scaleOffset D r c v)) := by
  let := Fintype.ofFinite X
  obtain ⟨_, hc⟩ := Walk.crossings hiid h.centered h.variance
  filter_upwards [h.scale_sharp hiid, hc] with ω hh hw b r d c hb hs v
  have he := hh b r d c hb v
  refine ⟨fun h' => he.necessary h', ?_⟩
  rintro p ⟨hn, hp, w, z, ho, he'⟩
  obtain ⟨φ, hφ, hz⟩ := hs.windows hw (Walk.bounded_steps f Xs ω) w z
  exact ⟨φ, hφ, fun k => he.realize hn hp ho he' (fun _ _ h => Nat.add_lt_add_right (hφ h) _)
    (hz k)⟩

theorem OnLine.power_clusters (h : OnLine D a f) (hiid : IsIIDSample q Xs P) :
    ∀ᵐ ω ∂P, ∀ r ∈ Ioo (1 / 2 : ℝ) 1, ∀ c : ℝ, 0 < c → ∀ v : I → ℝ,
      Line.ClusterLaw (path D Xs ω (power r c) v)
        (Line.Mixture (scaleProfile D r 0) a (scaleOffset D r c v)) := by
  filter_upwards [h.smooth_clusters hiid] with ω hh r hr c hc
  exact hh _ _ _ _ (power_effective ⟨by linarith [hr.1], hr.2⟩ hc) (power_fine hr hc)

/-- If every phase is exposed, the whole chain of adjacent
probability edges recurs at every regular supercritical scale. -/
theorem OnLine.edges (h : OnLine D a f) (hiid : IsIIDSample q Xs P)
    (he : ∀ i, Line.Exposed (fixedProfile D) a i) :
    ∀ᵐ ω ∂P, ∀ b r d c, Effective b r d c → Walk.FineScale b → ∀ v : I → ℝ,
      Line.ClusterLaw (path D Xs ω b v) (Line.Adjacent a) := by
  filter_upwards [h.smooth_clusters hiid] with ω hh b r d c hb hs v
  have hx := hh _ _ _ _ hb hs v
  have ht := fun i => scale_exposed hb.power d (he i)
  rwa [funext fun p => propext (Line.mixture_iff_adjacent ht (scaleOffset D r c v) p)] at hx

end Basin

/-! ## Exact control of finite log-odds limits -/

namespace Adjustment

variable {H W α T : ℕ → ℝ} {L δ : ℝ} {S : Set ℝ}

/-- A relative change of at most δ/T(n) when |α| ≤ δ. -/
def change (T b α : ℕ → ℝ) (n : ℕ) := b n * (1 + α n / T n)

/-- The leading gap at an unperturbed reference contrast W. -/
def gap (H W b : ℕ → ℝ) (n : ℕ) := H n - b n * W n

/-- The finite subsequential limits of a real sequence. -/
def limits (x : ℕ → ℝ) := {z | MapClusterPt z atTop x}

/-- Every real number lies within R of the set. Endpoints count. -/
def Covers (R : ℝ) (S : Set ℝ) := ∀ x, ∃ y ∈ S, |x - y| ≤ R

theorem limits_closed (x : ℕ → ℝ) : IsClosed (limits x) := isClosed_setOfPred_clusterPt

theorem limits_eq {x y : ℕ → ℝ} (h : Tendsto (fun n => x n - y n) atTop (𝓝 0)) :
    limits x = limits y := by
  ext z
  constructor
  · intro hz
    obtain ⟨φ, hφ, he⟩ := MapClusterPt.tendsto_subseq (show MapClusterPt z atTop x from hz)
    apply MapClusterPt.of_comp hφ.tendsto_atTop
    apply Tendsto.mapClusterPt
    simpa only [sub_zero, Function.comp_def, sub_sub_cancel] using he.sub (h.comp hφ.tendsto_atTop)
  intro hz
  obtain ⟨φ, hφ, he⟩ := MapClusterPt.tendsto_subseq (show MapClusterPt z atTop y from hz)
  apply MapClusterPt.of_comp hφ.tendsto_atTop
  apply Tendsto.mapClusterPt
  simpa only [zero_add, Function.comp_def, sub_add_cancel] using (h.comp hφ.tendsto_atTop).add he

theorem relative (hT : Tendsto T atTop atTop) (ha : ∀ n, |α n| ≤ δ) :
    Tendsto (fun n => 1 + α n / T n) atTop (𝓝 1) := by
  have hh : Tendsto (fun n => α n / T n) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := δ)).div_atTop hT)
    filter_upwards [hT.eventually_gt_atTop 0] with n hn
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hn]
    exact div_le_div_of_nonneg_right (ha n) hn.le
  simpa using hh.const_add 1

theorem effective (hT : Tendsto T atTop atTop)
    (hb : Basin.Effective b r d c) (ha : ∀ n, |α n| ≤ δ) :
    Basin.Effective (change T b α) r d c := by
  have ht := relative hT ha
  have hp := ht.eventually (lt_mem_nhds one_pos)
  refine ⟨hb.pos, hb.power, (hb.positive.and hp).mono fun _ hn => mul_pos hn.1 hn.2, ?_, ?_⟩
  · have hh := hb.rate.add (ht.log one_ne_zero)
    rw [log_one, add_zero] at hh
    refine hh.congr' ?_
    filter_upwards [hb.positive, hp, eventually_gt_atTop 0] with n hn hn' h
    rw [change, ← mul_assoc, log_mul (by positivity) hn'.ne']
    ring
  obtain ⟨A, he⟩ := hb.small
  refine ⟨A, ?_⟩
  simpa only [change, mul_right_comm (b _) _ (log _), mul_one] using he.mul ht

/-- Near a finite limit of *either* gap, the temperature correction
has exactly the effect of subtracting L times the control. -/
theorem local_change (hT : Tendsto T atTop atTop)
    (hL : Tendsto (fun n => H n / T n) atTop (𝓝 L))
    (ha : ∀ n, |α n| ≤ δ) {φ : ℕ → ℕ} (hφ : StrictMono φ) {z : ℝ}
    (hz : Tendsto (gap H W b ∘ φ) atTop (𝓝 z) ∨
      Tendsto (gap H W (change T b α) ∘ φ) atTop (𝓝 z)) :
    Tendsto (fun k => gap H W (change T b α) (φ k) -
      (gap H W b (φ k) - L * α (φ k))) atTop (𝓝 0) := by
  have hf := hT.comp hφ.tendsto_atTop
  have hx : Tendsto (fun k => b (φ k) * W (φ k) / T (φ k)) atTop (𝓝 L) := by
    rcases hz with hz | hz
    · simpa only [Function.comp_def, gap, sub_div, sub_sub_cancel, sub_zero] using
        (hL.comp hφ.tendsto_atTop).sub (hz.div_atTop hf)
    have hh := ((hL.comp hφ.tendsto_atTop).sub (hz.div_atTop hf)).div
      ((relative hT ha).comp hφ.tendsto_atTop) one_ne_zero
    rw [sub_zero, div_one] at hh
    refine hh.congr' ?_
    filter_upwards [((relative hT ha).comp hφ.tendsto_atTop).eventually (lt_mem_nhds one_pos),
      hf.eventually_gt_atTop 0] with k hk hk'
    simp only [Function.comp_def, gap, change, Pi.div_apply] at hk hk' ⊢
    rw [← sub_div, sub_sub_cancel, mul_right_comm (b (φ k)), div_right_comm,
      mul_div_cancel_right₀ _ hk.ne']
  have hd := hx.const_sub L
  rw [sub_self] at hd
  have hu : IsBoundedUnder (· ≤ ·) atTop (fun k => ‖α (φ k)‖) :=
    ⟨δ, eventually_map.mpr (Eventually.of_forall fun k => by simpa using ha (φ k))⟩
  refine (hd.zero_mul_isBoundedUnder_le (g := α ∘ φ) hu).congr' ?_
  filter_upwards [hf.eventually_gt_atTop 0] with k hk
  simp only [gap, change, Function.comp_def] at hk ⊢
  field_simp
  ring

/-- Every smooth baseline gap visits every finite value. A bounded
relative adjustment leaves some recurrent value within Lδ of each. -/
theorem covers (hT : Tendsto T atTop atTop)
    (hL : Tendsto (fun n => H n / T n) atTop (𝓝 L)) (hp : 0 < L)
    (ha : ∀ n, |α n| ≤ δ) (hx : ∀ x, MapClusterPt x atTop (gap H W b)) :
    Covers (L * δ) (limits (gap H W (change T b α))) := by
  intro x
  obtain ⟨φ, hφ, h⟩ := (hx x).tendsto_subseq
  obtain ⟨s, hs, ψ, hψ, he⟩ := isCompact_Icc.tendsto_subseq
    (x := α ∘ φ) (fun k => abs_le.mp (ha (φ k)))
  have ht := (local_change hT hL ha hφ (b := b) (W := W) (.inl h)).comp hψ.tendsto_atTop
  refine ⟨x - L * s, ?_, ?_⟩
  · apply MapClusterPt.of_comp (hφ.comp hψ).tendsto_atTop
    apply Tendsto.mapClusterPt
    simpa only [Function.comp_def, sub_add_cancel, zero_add] using
      ht.add ((h.comp hψ.tendsto_atTop).sub (he.const_mul L))
  rw [sub_sub_cancel, abs_mul, abs_of_pos hp]
  exact mul_le_mul_of_nonneg_left (abs_le.mpr hs) hp.le

/-- Feedback uses the current unperturbed gap as its only data.
Choose a nearest point of S with any fixed way to break ties. -/
def project (pick : ℝ → ℝ) (L : ℝ) (x : ℕ → ℝ) (n : ℕ) := (x n - pick (x n)) / L

open scoped Classical in
/-- A fixed nearest-point rule, independent of the realized sample. -/
def nearest (S : Set ℝ) (x : ℝ) :=
  if h : IsClosed S ∧ S.Nonempty then (h.1.exists_infDist_eq_dist h.2 x).choose else x

theorem realize (hT : Tendsto T atTop atTop)
    (hL : Tendsto (fun n => H n / T n) atTop (𝓝 L)) (hp : 0 < L)
    (hx : ∀ x, MapClusterPt x atTop (gap H W b)) (hs : IsClosed S) (hc : Covers (L * δ) S) :
    let pick := nearest S
    (∀ x, pick x ∈ S ∧ |x - pick x| ≤ L * δ) ∧
      limits (gap H W (change T b (project pick L (gap H W b)))) = S := by
  obtain ⟨x, hx', _⟩ := hc 0
  let pick := nearest S
  have he' (z : ℝ) : pick z ∈ S ∧ Metric.infDist z S = dist z (pick z) := by
    have ht : IsClosed S ∧ S.Nonempty := ⟨hs, x, hx'⟩
    simpa only [pick, nearest, dite_eq_left ht] using (hs.exists_infDist_eq_dist ht.2 z).choose_spec
  have hm (z : ℝ) := (he' z).1
  have hd (z : ℝ) := (he' z).2
  have hn (x y) (hy : y ∈ S) : |x - pick x| ≤ |x - y| := by
    simpa only [hd x, Real.dist_eq] using (Metric.infDist_le_dist_of_mem (x := x) hy)
  have hb (z) : |z - pick z| ≤ L * δ := by
    obtain ⟨y, hy, he⟩ := hc z
    exact (hn z y hy).trans he
  let F := gap H W b
  let u := project pick L F
  have ha (n) : |u n| ≤ δ := by
    unfold u
    rw [project, abs_div, abs_of_pos hp, div_le_iff₀ hp, mul_comm δ]
    exact hb _
  have he (n) : F n - L * u n = pick (F n) := by
    simp only [u, project, mul_div_cancel₀ _ hp.ne', sub_sub_cancel]
  refine ⟨fun z => ⟨hm z, hb z⟩, ?_⟩
  ext z
  constructor
  · intro hz
    obtain ⟨φ, hφ, ht⟩ := MapClusterPt.tendsto_subseq
      (show MapClusterPt z atTop (gap H W (change T b u)) from hz)
    have hu := ht.sub (local_change hT hL ha hφ (.inr ht))
    refine hs.mem_of_tendsto (b := atTop) (f := pick ∘ F ∘ φ) ?_
      (Eventually.of_forall fun k => hm _)
    simp only [Function.comp_def, sub_sub_cancel, sub_zero] at hu
    exact hu.congr fun k => he (φ k)
  intro hz
  obtain ⟨φ, hφ, ht⟩ := (hx z).tendsto_subseq
  have hu : Tendsto (fun k => F (φ k) - pick (F (φ k))) atTop (𝓝 0) := by
    have hh := (ht.sub_const z).abs
    rw [sub_self, abs_zero] at hh
    exact squeeze_zero_norm' (Eventually.of_forall fun _ => by
      rw [Real.norm_eq_abs]
      exact hn _ z hz) hh
  have hh := ht.sub hu
  rw [sub_zero] at hh
  apply MapClusterPt.of_comp hφ.tendsto_atTop
  apply Tendsto.mapClusterPt
  have ht' := (local_change hT hL ha hφ (.inl ht)).add hh
  simp only [Function.comp_def, sub_sub_cancel, zero_add, F] at ht'
  refine ht'.congr fun k => ?_
  rw [← he (φ k)]
  exact sub_add_cancel ..

end Adjustment

namespace Basin

open Adjustment

variable [Fintype I] [Nonempty I] [Finite X] [Nonempty X] [MeasurableSingletonClass X]
  [IsProbabilityMeasure q] [IsProbabilityMeasure P] {i j : I}

/-- Subtract the order-one displacement implied by the two priors
and the effective size. -/
def adjustedOdds (D : I → Basin q) (i j : I) (Xs : ℕ → Ω → X) (ω : Ω) (b : ℕ → ℝ)
    (r c : ℝ) (v : I → ℝ) (n : ℕ) :=
  logOdds (path D Xs ω b v) i j n - (scaleOffset D r c v j - scaleOffset D r c v i)

omit [Fintype I] [Nonempty I] [MeasurableSpace X] [MeasurableSpace Ω]
  [Finite X] [Nonempty X] [MeasurableSingletonClass X] [IsProbabilityMeasure q] in
theorem baseline_full {s t : Profile} (he : t.linear = s.linear) {k : ℝ} (hk : k ≠ 0)
    {S N : ℕ → ℝ} {C : ℝ} (hb : Walk.FineScale b) (hw : Walk.Crossings S N C)
    (hs : ∃ K : ℝ, ∀ᶠ n in atTop, |S (n + 1) - S n| ≤ K) (z : ℝ) :
    MapClusterPt z atTop (gap (fun n => t.score n - s.score n) (fun n => k * S n) b) := by
  let w : Line.Window := toLex ((t.logCoeff - s.logCoeff) / k, (s.logLogCoeff - t.logLogCoeff) / k)
  obtain ⟨φ, hφ, h⟩ := hb.windows hw hs w (-z / k)
  apply MapClusterPt.of_comp hφ.tendsto_atTop
  apply Tendsto.mapClusterPt
  have hh := (h 0).const_mul (-k)
  rw [show -k * (-z / k) = z by field_simp] at hh
  refine hh.congr fun n => ?_
  simp only [Nat.add_zero, Line.center, w, ofLex_toLex, gap, Function.comp_def, Profile.score, he]
  field_simp
  ring

/-- First distinguishing order of the two penalties. -/
def penaltyScale (B C : Basin q) (n : ℕ) :=
  if B.lam = C.lam then log (log n) else log n

def penaltyGap (B C : Basin q) (r : ℝ) :=
  if B.lam = C.lam then (B.m : ℝ) - C.m else r * (C.lam - B.lam)

omit [IsProbabilityMeasure q] [Finite X] [Nonempty X] [MeasurableSingletonClass X] in
theorem penalty_scale (B C : Basin q) (hr : 0 < r) (d : ℝ)
    (hp : B.lam < C.lam ∨ B.lam = C.lam ∧ C.m < B.m) (he : C.loss = B.loss) :
    Tendsto (penaltyScale B C) atTop atTop ∧ 0 < penaltyGap B C r ∧
    Tendsto (fun n => ((Profile.mk C.loss (r * C.lam) (C.m - 1 - d * C.lam)).score n -
      (Profile.mk B.loss (r * B.lam) (B.m - 1 - d * B.lam)).score n) / penaltyScale B C n)
      atTop (𝓝 (penaltyGap B C r)) := by
  unfold penaltyScale penaltyGap
  rcases hp with h|⟨h, hm⟩
  · simp only [h.ne, ite_false, mul_sub]
    exact ⟨Profile.log_top, sub_pos.mpr (mul_lt_mul_of_pos_left h hr), Line.score_ratio he⟩
  simp only [h, ite_true, he, Profile.score]
  have ht := tendsto_log_atTop.comp Profile.log_top
  refine ⟨ht, sub_pos.mpr (by exact_mod_cast hm), tendsto_const_nhds.congr' ?_⟩
  filter_upwards [ht.eventually_gt_atTop 0] with n hn
  simp only [Function.comp_def] at hn
  field_simp
  ring

/-- The prefix rule for any specified target set. It uses no future
observations and the same controls apply for all prior weights. -/
def feedback (D : I → Basin q) (a : I → ℝ) (f : X → ℝ) (i j : I) (Xs : ℕ → Ω → X)
    (ω : Ω) (b : ℕ → ℝ) (r d : ℝ) (S : Set ℝ) :=
  let s := scaleProfile D r d
  project (nearest S) (penaltyGap (D i) (D j) r)
    (gap (fun n => (s j).score n - (s i).score n)
      (fun n => (a j - a i) * Walk.sum f Xs n ω) b)

omit [Fintype I] [Nonempty I] [MeasurableSpace Ω] [IsProbabilityMeasure q] [Finite X]
    [Nonempty X] [MeasurableSingletonClass X] in
theorem feedback_prefix (D : I → Basin q) (a : I → ℝ) (f : X → ℝ) (i j : I)
    (b : ℕ → ℝ) (r d : ℝ) (S : Set ℝ) {ω ω' : Ω} {n : ℕ}
    (he : ∀ k < n, Xs k ω = Xs k ω') :
    feedback D a f i j Xs ω b r d S n = feedback D a f i j Xs ω' b r d S n := by
  have hh : Walk.sum f Xs n ω = Walk.sum f Xs n ω' :=
    Finset.sum_congr rfl fun k hk => congrArg f (he k (Finset.mem_range.mp hk))
  simp only [feedback, project, gap, hh]

/-- **Exact adaptive control at the distinguishing penalty scale.**
For distinct slopes and different pole data, a relative change of
at most δ divided by that scale can realize exactly the closed sets
of centered log odds with covering radius (penalty gap) times δ.
The assertion includes an explicit feedback rule. -/
theorem OnLine.attainable_iff (h : OnLine D a f) (hiid : IsIIDSample q Xs P)
    (hi : ∀ k, (D i).loss ≤ (D k).loss) (hj : (D j).loss = (D i).loss)
    (ha : a i ≠ a j)
    (hp : (D i).lam < (D j).lam ∨ (D i).lam = (D j).lam ∧ (D j).m < (D i).m) :
    ∀ᵐ ω ∂P, ∀ b r d c, Effective b r d c → Walk.FineScale b → ∀ δ : ℝ, ∀ S : Set ℝ,
      let T := penaltyScale (D i) (D j)
      let realizes := fun α => (∀ n, |α n| ≤ δ) ∧ ∀ v : I → ℝ,
        limits (adjustedOdds D i j Xs ω (change T b α) r c v) = S
      let feasible := IsClosed S ∧ Covers (penaltyGap (D i) (D j) r * δ) S
      ((∃ α, realizes α) ↔ feasible) ∧
        (feasible → realizes (feedback D a f i j Xs ω b r d S)) := by
  let := Fintype.ofFinite X
  obtain ⟨_, hc⟩ := Walk.crossings hiid h.centered h.variance
  filter_upwards [hc, h.scale_sharp hiid] with ω hw ht b r d c hb hs δ S
  let s := scaleProfile D r d
  let H := fun n => (s j).score n - (s i).score n
  let W := fun n => (a j - a i) * Walk.sum f Xs n ω
  let L := penaltyGap (D i) (D j) r
  let T := penaltyScale (D i) (D j)
  obtain ⟨hT, hL, hl⟩ := penalty_scale (D i) (D j) hb.power d hp hj
  change Tendsto (fun n => H n / T n) atTop (𝓝 L) at hl
  have hx : ∀ x, MapClusterPt x atTop (gap H W b) :=
    baseline_full hj (sub_ne_zero.mpr ha.symm) hs hw (Walk.bounded_steps f Xs ω)
  have he (α : ℕ → ℝ) (he : ∀ n, |α n| ≤ δ) (v : I → ℝ) :
      limits (adjustedOdds D i j Xs ω (change T b α) r c v) =
        limits (gap H W (change T b α)) := by
    apply limits_eq
    have hh := ((ht _ _ _ _ (effective hT hb he) v).error i j hi hj).sub_const
      (scaleOffset D r c v j - scaleOffset D r c v i)
    rw [sub_self] at hh
    refine hh.congr fun n => ?_
    simp only [adjustedOdds, logOdds, log_odds, gap, H, W, s, Line.difference]
    ring
  let α := feedback D a f i j Xs ω b r d S
  have hu (hclosed : IsClosed S) (hcov : Covers (L * δ) S) :
      (∀ n, |α n| ≤ δ) ∧ ∀ v : I → ℝ,
        limits (adjustedOdds D i j Xs ω (change T b α) r c v) = S := by
    obtain ⟨hm, hh⟩ := realize hT hl hL hx hclosed hcov
    have he' (n) : |α n| ≤ δ := by
      change |(gap H W b n - nearest S (gap H W b n)) / L| ≤ δ
      rw [abs_div, abs_of_pos hL, div_le_iff₀ hL, mul_comm δ]
      exact (hm _).2
    exact ⟨he', fun v => (he α he' v).trans hh⟩
  refine ⟨⟨?_, fun h => ⟨α, hu h.1 h.2⟩⟩, fun h => hu h.1 h.2⟩
  rintro ⟨u, he', hv⟩
  rw [← hv 0, he u he' 0]
  exact ⟨limits_closed _, covers hT hl hL he' hx⟩

omit [Fintype I] [Nonempty I] [MeasurableSpace X] [MeasurableSpace Ω] [IsProbabilityMeasure q]
    [Finite X] [Nonempty X] [MeasurableSingletonClass X] in
/-- The same power and logarithmic exponents ensure convergence of
the temperature ratio. The leading constants may be different. -/
theorem Effective.ratio {u : ℕ → ℝ} {c' : ℝ} (hb : Effective b r d c)
    (hu : Effective u r d c') : Tendsto (fun n => u n / b n) atTop (𝓝 (c' / c)) := by
  have hh := (hu.rate.sub hb.rate).rexp
  rw [exp_sub, exp_log hu.pos, exp_log hb.pos] at hh
  refine hh.congr' ?_
  filter_upwards [hb.positive, hu.positive, eventually_gt_atTop 0] with n hn hn' hn''
  rw [sub_sub_sub_cancel_right, sub_sub_sub_cancel_right, exp_sub, exp_log (by positivity),
    exp_log (by positivity), mul_div_mul_left _ _ (by positivity)]

/-- Smaller changes preserve all finite limits, without any local
regularity requirement on the new schedule u. At identical pole data
the gap H vanishes, so even the two leading constants may differ. -/
theorem OnLine.rigidity (h : OnLine D a f) (hiid : IsIIDSample q Xs P)
    (hi : ∀ k, (D i).loss ≤ (D k).loss) (hj : (D j).loss = (D i).loss)
    (ha : a i ≠ a j) :
    ∀ᵐ ω ∂P, ∀ b r d c, Effective b r d c → Walk.FineScale b →
      ∀ u c', Effective u r d c' →
      let s := scaleProfile D r d
      Tendsto (fun n => (u n / b n - 1) * ((s j).score n - (s i).score n)) atTop (𝓝 0) →
      ∀ v : I → ℝ, limits (logOdds (path D Xs ω u v) i j) = univ := by
  let := Fintype.ofFinite X
  obtain ⟨_, hc⟩ := Walk.crossings hiid h.centered h.variance
  filter_upwards [hc, h.scale_sharp hiid] with ω hw ht b r d c hb hs u c' hu s he v
  let H := fun n => (s j).score n - (s i).score n
  let W := fun n => (a j - a i) * Walk.sum f Xs n ω
  let y := scaleOffset D r c' v j - scaleOffset D r c' v i
  have herror : Tendsto (fun n => logOdds (path D Xs ω u v) i j n - gap H W u n)
      atTop (𝓝 y) := by
    refine ((ht _ _ _ _ hu v).error i j hi hj).congr fun n => ?_
    rw [logOdds, log_odds]
    simp only [gap, H, W, s, Line.difference]
    ring
  refine eq_univ_of_forall fun z => ?_
  have hx : MapClusterPt ((z - y) / (c' / c)) atTop (gap H W b) :=
    baseline_full hj (sub_ne_zero.mpr ha.symm) hs hw (Walk.bounded_steps f Xs ω) _
  obtain ⟨φ, hφ, hv⟩ := hx.tendsto_subseq
  have hh := (herror.comp hφ.tendsto_atTop).add
    ((((hb.ratio hu).comp hφ.tendsto_atTop).mul hv).sub (he.comp hφ.tendsto_atTop))
  rw [mul_div_cancel₀ _ (div_pos hu.pos hb.pos).ne', sub_zero, show y + (z - y) = z by ring] at hh
  apply MapClusterPt.of_comp hφ.tendsto_atTop
  apply Tendsto.mapClusterPt
  refine hh.congr' ?_
  filter_upwards [hφ.tendsto_atTop.eventually hb.positive] with k hk
  simp only [Function.comp_def, gap, H, s]
  field_simp
  ring

/-! ## Arbitrary disclosure latency, including nonvertices -/

/-- A tie for best adjusted profile already produces positive
limiting mass. There need not be a strict optimum in any window. -/
theorem OnLine.survival_iff (h : OnLine D a f) (hiid : IsIIDSample q Xs P) :
    ∀ᵐ ω ∂P, ∀ b r d c, Effective b r d c → Walk.FineScale b →
      ∀ v : I → ℝ, (∀ i, 0 < v i) → ∀ i,
      (¬ Tendsto (share D i v Xs ω b) atTop (𝓝 0)) ↔
        ∃ w, Optimal (Line.adjust (fixedProfile D) a w) i := by
  let := Fintype.ofFinite X
  obtain ⟨_, hc⟩ := Walk.crossings hiid h.centered h.variance
  filter_upwards [hc, h.scale_sharp hiid, ae_share D hiid] with ω hw ht hp b r d c hb hs v hv i
  let F := path D Xs ω b (fun j => -log (v j))
  have he : share D i v Xs ω b = fun n => posterior (F n) i :=
    funext fun n => hp v hv b n i
  rw [he]
  have hF := ht b r d c hb (fun j => -log (v j))
  have hv : Line.Visits (fun n => b n * Walk.sum f Xs n ω) := by
    intro w
    obtain ⟨φ, hφ, hz⟩ := hs.windows hw (Walk.bounded_steps f Xs ω) w 0
    exact ⟨φ, hφ, (hz 0).abs.isBoundedUnder_le.eventually_le⟩
  rw [hF.competition.survival_iff hv, (scaleWindow_surjective hb.power d).exists]
  exact exists_congr fun w => optimal_scaleWindow hb.power d w i

open Disclosure Disclosure.Dated LogicalInduction LogicalInduction.Imprecise

/-- Some safe delay exists exactly for phases that never even tie
in the adjusted comparison. This applies to interior references. -/
theorem OnLine.delay_iff (h : OnLine D a f) (hiid : IsIIDSample q Xs P) :
    ∀ᵐ ω ∂P, ∀ b r d c, Effective b r d c → Walk.FineScale b →
      ∀ v : I → ℝ, (∀ i, 0 < v i) → ∀ i, ∀ R : Pay, PositiveReserve R →
      ((∃ τ : ℕ → ℕ, (∀ n, n ≤ τ n) ∧ Monotone τ ∧ (∀ n, τ (τ n) = τ n) ∧
        IsBidAskLogicalInductor (live τ) payoff Set.univ (book τ (share D i v Xs ω b) R)) ↔
        ∀ w, ¬ Optimal (Line.adjust (fixedProfile D) a w) i) := by
  filter_upwards [h.survival_iff hiid] with ω hw b r d c hb hs v hv i R hR
  rw [some_delay_iff (fun n => (share_mem D hv i Xs ω b n).1) hR, ← not_exists,
    ← hw b r d c hb hs v hv i, not_not]

end Basin
end Rati.SLT.Phase

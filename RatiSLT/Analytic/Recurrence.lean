/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.Risk
import RatiSLT.Analytic.Tempering
import RatiSLT.Phase.Recurrence

/-!
# Excursions of actual Bayesian posteriors

A unit cost on a recurrent phase suffices for arbitrarily long
near-unit risk episodes, even when *every* visible pair predicts
a summable rate. At inverse-log temperatures the fluctuation in
each local evidence after centering decays and the individual walk
steps shrink. This determines the full set of subsequential posterior
limits, including mixing weights at the boundaries.
-/

noncomputable section

namespace Rati.SLT.Phase

open Filter MeasureTheory Real Topology SingularLearningTheory

variable {I X Ω : Type*} [Fintype I] [Nonempty I] [MeasurableSpace X] [MeasurableSpace Ω]
  {q : Measure X} {P : Measure Ω} {Xs : ℕ → Ω → X}
  {D : I → Basin q} {a : I → ℝ} {f : X → ℝ}

namespace Basin

variable [Finite X] [Nonempty X] [MeasurableSingletonClass X]
  [IsProbabilityMeasure q] [IsProbabilityMeasure P]

/-- Almost surely the same starting times work for every fixed
forward offset. A fixed buy order has unbounded settled profit. -/
theorem OnLine.spikes (h : OnLine D a f) (hiid : IsIIDSample q Xs P)
    (T : ∀ i, (D i).Tilt) {i : I} (hi : Line.Exposed (fixedProfile D) a i)
    (hT : T i = (D i).unitTilt) (hu : ∀ j w, w ∈ (D j).W → (T j).cost w ≤ 1)
    {v : I → ℝ} (hv : ∀ j, 0 < v j) {β : ℝ} (hβ : 0 < β) :
    ∀ᵐ ω ∂P, let Y := fun n => pooledCost D T v β Xs n ω
      (∀ n, Y n ∈ Set.Ioc (0 : ℝ) 1) ∧
      (∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ r : ℕ, Tendsto (fun k => Y (φ k + r)) atTop (𝓝 1)) ∧
      Disclosure.Settled Y (fun _ => 1) := by
  let := Fintype.ofFinite X
  filter_upwards [h.repeated hiid, pooledCost_bounds D T hv hiid β hu,
    ae_all_iff.mpr fun n => ae_pooledCost D T hv hiid β n] with ω hw hb he
  let F (n : ℕ) := energies D β Xs (n, ω) + priorCorrection v
  let G (n : ℕ) := energies (tilted D T) β Xs (n, ω) + priorCorrection v
  have hle (n : ℕ) : posterior (F n) i ≤ pooledCost D T v β Xs n ω := by
    have hi' : G n i = F n i := by
      simp only [F, G, Pi.add_apply, energies, energy, tilted, hT, unitTilt, Tilt.basin, one_mul]
    rw [he, evidenceRatio_expect, Learning.ProbDist.expect]
    calc
      _ = posterior (F n) i * exp (F n i - G n i) := by rw [hi', sub_self, exp_zero, mul_one]
      _ ≤ _ := Finset.single_le_sum (f := fun j => posterior (F n) j * exp (F n j - G n j))
        (fun j _ => mul_nonneg ((posterior _).nonneg j) (exp_pos _).le) (Finset.mem_univ i)
  obtain ⟨φ, hφ, _, ht⟩ := (hw β hβ (priorCorrection v)).runs hi
  have hl (r : ℕ) : Tendsto (fun k => pooledCost D T v β Xs (φ k + r) ω) atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le (ht r) tendsto_const_nhds
      (fun _ => hle _) (fun _ => (hb _).2)
  refine ⟨hb, ⟨φ, hφ, hl⟩, Disclosure.buy_settled (fun n => (hb n).1.le) fun hs => ?_⟩
  exact one_ne_zero (tendsto_nhds_unique (hl 0) (hs.tendsto_atTop_zero.comp hφ.tendsto_atTop))


/-- The extra λ in the second penalty comes from log(nβ) at
inverse logarithmic temperature. -/
def logProfile (D : I → Basin q) (i : I) : Profile :=
  ⟨(D i).loss, (D i).lam, (D i).lam + (D i).m - 1⟩

/-- The constant term on this scale, including the user's additive
energy shifts. For prior multipliers V use v = -log V. -/
def logOffset (D : I → Basin q) (c : ℝ) (v : I → ℝ) (i : I) :=
  (D i).lam * log c - log (D i).amplitude + v i

/-- Logarithmic inverse temperature, allowed to vary along the
realised path. The limit constant must be strictly positive. -/
structure Cooling (b : ℕ → ℝ) (c : ℝ) : Prop where
  pos : 0 < c
  rate : Tendsto (fun n => b n * log n) atTop (𝓝 c)

variable {b : ℕ → ℝ} {c : ℝ}

theorem Cooling.zero (hb : Cooling b c) : Tendsto b atTop (𝓝 0) := by
  refine (hb.rate.div_atTop Profile.log_top).congr' ?_
  filter_upwards [Profile.log_top.eventually_gt_atTop 0] with n hn
  exact mul_div_cancel_right₀ _ hn.ne'

theorem Cooling.scale (hb : Cooling b c) : Tendsto (fun n => n * b n) atTop atTop := by
  have ht := (invLog_scale (Ω := Unit) one_pos (l := Filter.map (fun n : ℕ => (n, ())) atTop)
    (tendsto_map' tendsto_id))
  refine ((tendsto_map'_iff.mp ht).atTop_mul_pos hb.pos hb.rate).congr' ?_
  filter_upwards [Profile.log_top.eventually_gt_atTop 0] with n hn
  simp only [Function.comp_def, invLog]
  field_simp

theorem Cooling.standard (hc : 0 < c) : Cooling (fun n => c / log n) c := by
  refine ⟨hc, tendsto_const_nhds.congr' ?_⟩
  filter_upwards [Profile.log_top.eventually_gt_atTop 0] with n hn
  exact (div_mul_cancel₀ _ hn.ne').symm

/-- Actual energies along a data trajectory. -/
def path (D : I → Basin q) (Xs : ℕ → Ω → X) (ω : Ω) (b : ℕ → ℝ)
    (v : I → ℝ) (n : ℕ) := energies D (b n) Xs (n, ω) + v

omit [Fintype I] [Nonempty I] in
/-- One full event, uniform in the schedule and shifts. Even schedules
that depend on the entire trajectory obey the necessary conditions
on cluster points. -/
theorem OnLine.sharp [Finite I] (h : OnLine D a f) (hiid : IsIIDSample q Xs P) :
    ∀ᵐ ω ∂P, ∀ b c, Cooling b c → ∀ v : I → ℝ,
      Line.Sharp (path D Xs ω b v) (logProfile D) a
        (fun n => b n * Walk.sum f Xs n ω) (logOffset D c v) := by
  filter_upwards [h.fit hiid, ae_all_iff.mpr fun i => (D i).ae_tempering hiid,
    ae_all_iff.mpr fun i => (D i).fit_ae_tendsto hiid Integrable.of_finite]
    with ω hf ht hl b c hb v
  let l := Filter.map (fun n : ℕ => (n, ω)) atTop
  let t (x : ℕ × Ω) := b x.1
  have hn : Tendsto Prod.fst l atTop := tendsto_map' tendsto_id
  have ht' (i) : (D i).Tempering Xs l t := ht i t c hb.rate hb.scale
  have hscale (i) : Tendsto (fun n => path D Xs ω b v n i / (n * b n))
      atTop (𝓝 (D i).loss) := by
    have hu := tendsto_map'_iff.mp ((ht' i).energy_scale (tendsto_map' (hl i)))
    simpa only [add_div, add_zero, path, energies, t, Pi.add_apply] using!
      hu.add ((tendsto_const_nhds (x := v i)).div_atTop hb.scale)
  have hc (i) : Tendsto (fun n => path D Xs ω b v n i - (D i).logCenter t Xs (n, ω))
      atTop (𝓝 (logOffset D c v i)) := by
    have hu := tendsto_map'_iff.mp (logCenter_limit (ht' i) hn hb.pos
      (tendsto_map' hb.rate))
    exact (hu.add_const (v i)).congr fun n => by
      simp only [Function.comp_def, path, energies, t, Pi.add_apply]
      ring
  constructor
  · intro i j hij
    have hj : 0 < (D j).loss - (D i).loss := sub_pos.mpr hij
    refine (((hscale j).sub (hscale i)).pos_mul_atTop hj hb.scale).congr' ?_
    filter_upwards [hb.scale.eventually_gt_atTop 0] with n hn
    rw [← sub_div, div_mul_cancel₀ _ hn.ne']
  intro i j hi he
  refine ((hc j).sub (hc i)).congr fun n => ?_
  have hh := hf i j hi he n
  change (D j).loss = (D i).loss at he
  simp only [logCenter, t, Line.difference, logProfile, Profile.score, he]
  linear_combination b n * hh

end Basin

namespace Line

/-- Besides admitting no other subsequential limits, F realizes
every point of the given set throughout arbitrarily long blocks.
Each fixed forward offset uses the very same starting dates. -/
structure ClusterLaw (F : ℕ → I → ℝ) (L : (I → ℝ) → Prop) : Prop where
  necessary : ∀ {φ p}, Limit F φ p → L p
  runs : ∀ {p}, L p → ∃ φ : ℕ → ℕ, StrictMono φ ∧
    ∀ r : ℕ, Limit F (fun k => φ k + r) p

namespace ClusterLaw

variable {F : ℕ → I → ℝ} {L : (I → ℝ) → Prop} (h : ClusterLaw F L)
include h

theorem iff (p : I → ℝ) : (∃ φ, Limit F φ p) ↔ L p := by
  refine ⟨fun ⟨_, hp⟩ => h.necessary hp, fun hp => ?_⟩
  obtain ⟨_, _, ht⟩ := h.runs hp
  exact ⟨_, ht 0⟩

/-- Every infinite word of permitted *mixtures*, with arbitrary
precision and duration separately for each letter. -/
theorem itinerary (p : ℕ → I → ℝ) (hp : ∀ k, L (p k)) (m : ℕ → ℕ)
    (ε : ℕ → ℝ) (he : ∀ k, 0 < ε k) :
    ∃ t : ℕ → ℕ, (∀ k, t k + m k < t (k + 1)) ∧
      ∀ k r, r ≤ m k → ∀ i, |posterior (F (t k + r)) i - p k i| < ε k := by
  have hv (k N : ℕ) : ∃ n > N, ∀ r ≤ m k, ∀ i, |posterior (F (n + r)) i - p k i| < ε k := by
    obtain ⟨φ, hφ, ht⟩ := h.runs (hp k)
    have hu : ∀ᶠ j in atTop, ∀ r : Fin (m k + 1), ∀ i,
        |posterior (F (φ j + r.val)) i - p k i| < ε k := by
      refine eventually_all.mpr fun r => eventually_all.mpr fun i => ?_
      simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp ((ht r.val).tendsto i) _ (he k)
    obtain ⟨j, hj, hn⟩ := (hu.and (hφ.tendsto_atTop.eventually_gt_atTop N)).exists
    exact ⟨φ j, hn, fun r hr => hj ⟨r, Nat.lt_succ_of_le hr⟩⟩
  choose f hf hg using hv
  let t : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) (f 0 0) (fun k u => f (k + 1) (u + m k))
  refine ⟨t, fun k => hf (k + 1) (t k + m k), ?_⟩
  rintro (_ | k)
  · exact hg 0 0
  exact hg (k + 1) (t k + m k)

end ClusterLaw
end Line

namespace Basin

variable {b : ℕ → ℝ} {c : ℝ}

/-- Targets on the original walk scale. This condition concerns
the schedule alone, not the occurrence of any random crossing. -/
def Tracks (b : ℕ → ℝ) : Prop :=
  ∀ w z, ∃ g, Walk.Target g ∧ Tendsto (fun n => b n * g n - Line.center w n) atTop (𝓝 z)

theorem center_ratio (w : Line.Window) :
    Tendsto (fun n => Line.center w n / log n) atTop (𝓝 (ofLex w).1) := by
  have hu := (tendsto_const_nhds (x := (ofLex w).1)).add
    (Profile.logLog_div_log.const_mul (ofLex w).2)
  rw [mul_zero, add_zero] at hu
  refine hu.congr' ?_
  filter_upwards [Profile.log_top.eventually_gt_atTop 0] with n hn
  rw [Line.center, add_div, mul_div_cancel_right₀ _ hn.ne', mul_div_assoc]

/-- A second order correction d to c/log n is allowed and shifts
the target by a constant. Any smaller perturbation can be arbitrary. -/
theorem Cooling.tracks (hb : Cooling b c) {d : ℝ}
    (hd : Tendsto (fun n => (b n * log n - c) * log n) atTop (𝓝 d)) :
    Tracks b := by
  intro w z
  let r := z - d * (ofLex w).1 / c
  refine ⟨_, ((Walk.Target.logs (ofLex w).1 (ofLex w).2 r).2.scale c⁻¹), ?_⟩
  have ht := center_ratio w
  have hh := ((hd.mul ht).add (hb.rate.mul_const r)).div_const c
  rw [show (d * (ofLex w).1 + c * r) / c = z by
    unfold r
    have := hb.pos
    field_simp
    ring] at hh
  refine hh.congr' ?_
  filter_upwards [Profile.log_top.eventually_gt_atTop 0] with n hn
  have := hb.pos
  unfold Line.center
  field_simp
  ring

theorem Cooling.standard_tracks (hc : 0 < c) : Tracks (fun n => c / log n) := by
  refine (standard hc).tracks (d := 0) (tendsto_const_nhds.congr' ?_)
  filter_upwards [Profile.log_top.eventually_gt_atTop 0] with n hn
  rw [div_mul_cancel₀ _ hn.ne', sub_self, zero_mul]

/-- The overshoot of the walk is bounded, so the overshoot in
energy units vanishes. All offsets r share the starting dates. -/
theorem Cooling.visit {S D : ℕ → ℝ} {C : ℝ} (hb : Cooling b c) (ht : Tracks b)
    (hw : Walk.Crossings S D C) (hs : ∃ A, ∀ᶠ n in atTop, |S (n + 1) - S n| ≤ A)
    (w : Line.Window) (z : ℝ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ r : ℕ,
      Tendsto (fun k => b (φ k + r) * S (φ k + r) - Line.center w (φ k + r)) atTop (𝓝 z) := by
  obtain ⟨g, hg, hl⟩ := ht w z
  obtain ⟨K, φ, hφ⟩ := hw.passage hs hg
  refine ⟨φ, hφ.strict, fun r => ?_⟩
  have hh : StrictMono (fun k => φ k + r) := fun i j h =>
    Nat.add_lt_add_right (hφ.strict h) _
  have hzero : Tendsto (fun k => b (φ k + r) * (S (φ k + r) - g (φ k + r))) atTop (𝓝 0) := by
    have hu := (hb.zero.comp hh.tendsto_atTop).abs.mul_const ((r + 1 : ℝ) * K)
    rw [abs_zero, zero_mul] at hu
    refine squeeze_zero_norm' ?_ hu
    have hf := tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hφ.strict.tendsto_atTop)
    filter_upwards [hf.eventually_ge_atTop (r * K * 4)] with k hk
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hφ.bound k r
      ((le_div_iff₀ (by norm_num : (0:ℝ) < 4)).mpr hk)).2 (abs_nonneg _)
  have he := hzero.add (hl.comp hh.tendsto_atTop)
  rw [zero_add] at he
  refine he.congr fun k => ?_
  simp only [Function.comp_def]
  ring

variable [Finite X] [Nonempty X] [MeasurableSingletonClass X]
  [IsProbabilityMeasure q] [IsProbabilityMeasure P]

/-- On a *single* probability-one event the cluster set is the
specified family of mixtures. Priors and cooling schedules can
be chosen after seeing the stream. -/
theorem OnLine.clusters (h : OnLine D a f) (hiid : IsIIDSample q Xs P) :
    ∀ᵐ ω ∂P, ∀ b c, Cooling b c → Tracks b → ∀ v : I → ℝ,
      Line.ClusterLaw (path D Xs ω b v) (Line.Mixture (logProfile D) a (logOffset D c v)) := by
  let := Fintype.ofFinite X
  obtain ⟨C, hc⟩ := Walk.crossings hiid h.centered h.variance
  filter_upwards [h.sharp hiid, hc] with ω hu hw b c hb ht v
  have hh := hu b c hb v
  refine ⟨fun h' => hh.necessary h', ?_⟩
  rintro p ⟨hn, hp, w, z, ho, he⟩
  obtain ⟨φ, hφ, hz⟩ := hb.visit ht hw (Walk.bounded_steps f Xs ω) w z
  exact ⟨φ, hφ, fun r => hh.realize hn hp ho he (fun i j h => Nat.add_lt_add_right (hφ h) _)
    (hz r)⟩

/-- Complete criterion for limiting posterior probabilities at
the inverse-log temperatures used in WBIC. In particular the offset
involves the Laplace amplitude of each actual local prior. -/
theorem OnLine.invLog_clusters (h : OnLine D a f) (hiid : IsIIDSample q Xs P) :
    ∀ᵐ ω ∂P, ∀ c : ℝ, 0 < c → ∀ v : I → ℝ,
      Line.ClusterLaw (path D Xs ω (fun n => c / log n) v)
        (Line.Mixture (logProfile D) a (logOffset D c v)) := by
  filter_upwards [h.clusters hiid] with ω hw c hc v
  exact hw _ _ (Cooling.standard hc) (Cooling.standard_tracks hc) v

end Basin

/-! ## Can an adaptive temperature skip the boundary? -/

namespace Line

/-- The log odds pass through every polynomial scale along a
subsequence. This leaves open what happens at bounded odds. -/
def Sweep (x : ℕ → ℝ) : Prop :=
  ∀ z : ℝ, ∃ φ : ℕ → ℕ, StrictMono φ ∧
    Tendsto (fun k => x (φ k) / log (φ k)) atTop (𝓝 z)

/-- Arbitrarily large reversals on *consecutive* dates, infinitely
often in both directions. -/
def Jumps (x : ℕ → ℝ) : Prop :=
  ∀ A : ℝ, (∃ᶠ n in atTop, x n < -A ∧ A < x (n + 1)) ∧
    (∃ᶠ n in atTop, A < x n ∧ x (n + 1) < -A)

private theorem crossing {x : ℕ → ℝ} {A : ℝ}
    (hl : ∃ᶠ n in atTop, x n < 0) (hu : ∃ᶠ n in atTop, 0 < x n)
    (hd : ∀ᶠ n in atTop, A < |x n|) :
    ∃ᶠ n in atTop, x n < -A ∧ A < x (n + 1) := by
  by_contra! hn
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hd.and hn)
  obtain ⟨k, hk, h₀⟩ := frequently_atTop.mp hl N
  obtain ⟨m, hm, h₁⟩ := frequently_atTop.mp hu k
  refine h₁.not_ge (le_of_lt ?_)
  clear h₁
  induction m, hm using Nat.le_induction with
  | base => exact h₀
  | succ m hm ih =>
    have ht := (hN m (hk.trans hm)).1
    rw [abs_of_neg ih] at ht
    have he := (hN m (hk.trans hm)).2 (by linarith)
    have hh := (hN (m + 1) (by omega)).1
    exact lt_of_not_ge fun hv => by rw [abs_of_nonneg hv] at hh; exact hh.not_ge he

theorem Sweep.jumps {x : ℕ → ℝ} (hs : Sweep x)
    (h : Tendsto (fun n => |x n|) atTop atTop) : Jumps x := by
  have hp : ∃ᶠ n in atTop, 0 < x n := by
    obtain ⟨φ, hφ, ht⟩ := hs 1
    refine hφ.tendsto_atTop.frequently (Eventually.frequently ?_)
    filter_upwards [ht.eventually (lt_mem_nhds one_pos)] with n hn
    exact lt_of_not_ge fun h' =>
      hn.not_ge (div_nonpos_of_nonpos_of_nonneg h' (log_natCast_nonneg _))
  have hn : ∃ᶠ n in atTop, x n < 0 := by
    obtain ⟨φ, hφ, ht⟩ := hs (-1)
    refine hφ.tendsto_atTop.frequently (Eventually.frequently ?_)
    filter_upwards [ht.eventually (gt_mem_nhds neg_one_lt_zero)] with n hn
    exact lt_of_not_ge fun h' => hn.not_ge (div_nonneg h' (log_natCast_nonneg _))
  intro A
  have hd := h.eventually_gt_atTop (max A 0)
  have hs' := crossing hn hp hd
  have ht := crossing (x := fun n => -x n) (A := max A 0)
    (hp.mono fun _ h' => neg_neg_of_pos h') (hn.mono fun _ h' => neg_pos.mpr h')
    (by simpa only [abs_neg] using hd)
  exact ⟨hs'.mono fun n h' => ⟨h'.1.trans_le (neg_le_neg (le_max_left _ _)),
    lt_of_le_of_lt (le_max_left _ _) h'.2⟩, ht.mono fun n h' =>
    ⟨lt_of_le_of_lt (le_max_left _ _) (neg_lt_neg_iff.mp h'.1),
      (lt_neg.mp h'.2).trans_le (neg_le_neg (le_max_left _ _))⟩⟩

theorem score_ratio {s t : Profile} (hl : t.linear = s.linear) :
    Tendsto (fun n => (t.score n - s.score n) / log n) atTop (𝓝 (t.logCoeff - s.logCoeff)) := by
  have ht := (tendsto_const_nhds (x := t.logCoeff - s.logCoeff)).add
    (Profile.logLog_div_log.const_mul (s.logLogCoeff - t.logLogCoeff))
  rw [mul_zero, add_zero] at ht
  refine ht.congr' ?_
  filter_upwards [Profile.log_top.eventually_gt_atTop 0] with n hn
  rw [Profile.score, Profile.score, hl]
  field_simp
  ring

end Line

namespace Basin

variable {b η : ℕ → ℝ} {c : ℝ}

/-- On each prefix, amplify or damp the ordinary inverse-log
temperature according to which side of the leading boundary the
contrast W has reached. The procedure only uses current information. -/
def deflect (c : ℝ) (η H W : ℕ → ℝ) (n : ℕ) :=
  c / log n * (if c / log n * W n < H n then 1 - η n else 1 + η n)

theorem deflect_cooling (hc : 0 < c) (hη : Tendsto η atTop (𝓝 0)) (H W : ℕ → ℝ) :
    Cooling (deflect c η H W) c := by
  have hu : Tendsto (fun n : ℕ => if c / log n * W n < H n then 1 - η n else 1 + η n)
      atTop (𝓝 1) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    refine (show Tendsto (fun n => |η n|) atTop (𝓝 0) by simpa using hη.abs).congr fun n => ?_
    split <;> simp
  have h := (Cooling.standard hc).rate.mul hu
  rw [mul_one] at h
  exact ⟨hc, h.congr fun n => by rw [deflect, mul_right_comm]⟩

theorem deflect_lower {H W : ℕ → ℝ} (c : ℝ) {n : ℕ} (he : η n ∈ Set.Icc (0 : ℝ) 1) :
    η n * H n ≤ |H n - deflect c η H W n * W n| := by
  rw [deflect, mul_right_comm]
  split
  next h =>
    refine le_trans ?_ (le_abs_self _)
    nlinarith [mul_le_mul_of_nonneg_right h.le (sub_nonneg.mpr he.2)]
  next h =>
    refine le_trans ?_ (neg_le_abs _)
    nlinarith [mul_le_mul_of_nonneg_right (le_of_not_gt h) (add_nonneg one_pos.le he.1)]

/-- Every first-order logarithmic schedule still sweeps the whole
axis after scaling by log n. -/
theorem Cooling.sweep {S D : ℕ → ℝ} {C : ℝ} (hb : Cooling b c)
    (hw : Walk.Crossings S D C) (hs : ∃ A, ∀ᶠ n in atTop, |S (n + 1) - S n| ≤ A) :
    Line.Sweep (fun n => b n * S n) := by
  intro z
  obtain ⟨φ, hφ, hz⟩ := (standard hb.pos).visit (standard_tracks hb.pos) hw hs (toLex (z, 0)) 0
  have hu := Profile.log_top.comp hφ.tendsto_atTop
  have ht := ((hz 0).div_atTop hu).add_const z
  simp only [Line.center, ofLex_toLex, zero_mul, add_zero, zero_add] at ht
  have hh := ht.mul ((hb.rate.comp hφ.tendsto_atTop).div_const c)
  rw [div_self hb.pos.ne', mul_one] at hh
  refine ⟨φ, hφ, hh.congr' ?_⟩
  filter_upwards [hu.eventually_gt_atTop 0] with k hk
  simp only [Function.comp_def] at hk ⊢
  have := hb.pos
  field_simp
  ring

theorem deflect_gap {H W Y : ℕ → ℝ} (hη : Tendsto η atTop (𝓝 0))
    (hd : Tendsto (fun n => η n * log n) atTop atTop)
    {L r : ℝ} (hp : 0 < L) (hH : Tendsto (fun n => H n / log n) atTop (𝓝 L))
    (hr : Tendsto (fun n => Y n - (H n - deflect c η H W n * W n)) atTop (𝓝 r)) :
    Tendsto (fun n => |Y n|) atTop atTop := by
  obtain ⟨K, hk⟩ := hr.abs.isBoundedUnder_le.eventually_le
  have hu := hd.atTop_mul_pos hp hH
  refine tendsto_atTop_mono' atTop ?_ (tendsto_atTop_add_const_right _ (-K) hu)
  filter_upwards [hk, Profile.log_top.eventually_gt_atTop 0, hη.eventually_lt_const one_pos,
    hd.eventually_gt_atTop 0] with n hn hl he he'
  have hp : 0 < η n := pos_of_mul_pos_left he' hl.le
  rw [mul_assoc, mul_div_cancel₀ _ hl.ne']
  have h := deflect_lower (H := H) (W := W) c (η := η) ⟨hp.le, he.le⟩
  have ht := abs_sub (Y n) (Y n - (H n - deflect c η H W n * W n))
  rw [sub_sub_cancel] at ht
  linarith

end Basin

namespace Line

omit [Fintype I] [Nonempty I] in
theorem Sharp.sweep {F : ℕ → I → ℝ} {s : I → Profile} {a u : I → ℝ} {S : ℕ → ℝ}
    (h : Sharp F s a S u) (hs : Sweep S) {i j : I}
    (hi : Lowest s i) (hl : (s j).linear = (s i).linear) (ha : a i ≠ a j) :
    Sweep (fun n => F n j - F n i) := by
  intro z
  let L := (s j).logCoeff - (s i).logCoeff
  obtain ⟨φ, hφ, ht⟩ := hs ((L - z) / (a j - a i))
  have hh := (((h.error i j hi hl).div_atTop Profile.log_top).add
    (score_ratio hl)).comp hφ.tendsto_atTop
  have hu := hh.sub (ht.const_mul (a j - a i))
  rw [zero_add, mul_div_cancel₀ _ (sub_ne_zero.mpr ha.symm)] at hu
  change Tendsto _ _ (𝓝 (L - (L - z))) at hu
  rw [sub_sub_cancel] at hu
  refine ⟨φ, hφ, hu.congr fun k => ?_⟩
  simp only [Function.comp_def, difference]
  ring

end Line

namespace Basin

variable {b η : ℕ → ℝ} {c : ℝ}

/-- A bounded second-order correction need not converge. In every
window there is still at least one recurrent displacement. -/
theorem Cooling.returns {S D : ℕ → ℝ} {C : ℝ} (hb : Cooling b c)
    (hw : Walk.Crossings S D C) (hs : ∃ A, ∀ᶠ n in atTop, |S (n + 1) - S n| ≤ A)
    (hd : ∃ K : ℝ, ∀ᶠ n in atTop, |(b n * log n - c) * log n| ≤ K) (w : Line.Window) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ z : ℝ,
      Tendsto (fun k => b (φ k) * S (φ k) - Line.center w (φ k)) atTop (𝓝 z) := by
  obtain ⟨φ, hφ, hz⟩ := (standard hb.pos).visit (standard_tracks hb.pos) hw hs w 0
  obtain ⟨K, hk⟩ := hd
  let d (k) := (b (φ k) * log (φ k) - c) * log (φ k)
  have he : ∀ᶠ k in atTop, d k ∈ Set.Icc (-K) K :=
    (hφ.tendsto_atTop.eventually hk).mono fun _ hn => abs_le.mp hn
  obtain ⟨r, _, ψ, hψ, hr⟩ := isCompact_Icc.tendsto_subseq' he.frequently
  have ht := (hφ.comp hψ).tendsto_atTop
  have hu := (((hb.rate.comp ht).mul ((hz 0).comp hψ.tendsto_atTop)).add
    (hr.mul ((center_ratio w).comp ht))).div_const c
  refine ⟨_, hφ.comp hψ, _, hu.congr' ?_⟩
  filter_upwards [(Profile.log_top.comp ht).eventually_gt_atTop 0] with k hk
  simp only [Function.comp_def, d, add_zero] at hk ⊢
  have := hb.pos
  field_simp
  ring

variable [Finite X] [Nonempty X] [MeasurableSingletonClass X]
  [IsProbabilityMeasure q] [IsProbabilityMeasure P]

/-- Even if the second-order correction oscillates, as long as it
stays bounded all of the same *supports* recur. -/
theorem OnLine.stable_supports (h : OnLine D a f) (hiid : IsIIDSample q Xs P) :
    ∀ᵐ ω ∂P, ∀ b c, Cooling b c →
      (∃ K : ℝ, ∀ᶠ n in atTop, |(b n * log n - c) * log n| ≤ K) →
      ∀ (v : I → ℝ) (U : I → Prop),
        (∃ p, (∃ φ, Line.Limit (path D Xs ω b v) φ p) ∧ ∀ i, 0 < p i ↔ U i) ↔
        ∃ w, ∀ i, Optimal (Line.adjust (logProfile D) a w) i ↔ U i := by
  let := Fintype.ofFinite X
  obtain ⟨C, hc⟩ := Walk.crossings hiid h.centered h.variance
  filter_upwards [hc, h.sharp hiid] with ω hw ht b c hb hd v U
  have hh := (ht b c hb v).competition
  have hg := hh.support_iff (fun w => by
    obtain ⟨φ, hφ, _, hz⟩ := hb.returns hw (Walk.bounded_steps f Xs ω) hd w
    exact ⟨φ, hφ, ⟨0, Eventually.of_forall fun _ => le_rfl⟩,
      hz.abs.isBoundedUnder_le.eventually_le⟩) U
  refine Iff.trans ?_ hg
  exact ⟨fun ⟨p, ⟨φ, hp⟩, he⟩ => ⟨p, ⟨φ, hp, 0, Eventually.of_forall fun _ => le_rfl⟩, he⟩,
    fun ⟨p, ⟨φ, hp, _⟩, he⟩ => ⟨p, ⟨φ, hp⟩, he⟩⟩

/-- The posterior log odds are in favor of i when positive. -/
def logOdds (F : ℕ → I → ℝ) (i j : I) (n : ℕ) :=
  log (posterior (F n) i / posterior (F n) j)

/-- The scale in `stable_supports` is sharp. A vanishing relative
change η with η log n diverging can force the absolute log odds to
diverge yet switch signs almost surely on infinitely many successive
dates. No fixed prior adjustment can restore a finite limiting odds
ratio bounded away from zero. All the schedules use just the prefix. -/
theorem OnLine.reversals (h : OnLine D a f) (hiid : IsIIDSample q Xs P) {i j : I}
    (hi : ∀ k, (D i).loss ≤ (D k).loss) (hl : (D j).loss = (D i).loss)
    (ha : a i ≠ a j) (hp : (D i).lam < (D j).lam) :
    ∀ᵐ ω ∂P, ∀ c : ℝ, 0 < c → ∀ η : ℕ → ℝ, Tendsto η atTop (𝓝 0) →
      Tendsto (fun n => η n * log n) atTop atTop →
      let H := fun n => (logProfile D j).score n - (logProfile D i).score n
      let W := fun n => (a j - a i) * Walk.sum f Xs n ω
      let b := deflect c η H W
      Cooling b c ∧ ∀ v : I → ℝ,
        let x := logOdds (path D Xs ω b v) i j
        Line.Sweep x ∧ Tendsto (fun n => |x n|) atTop atTop ∧ Line.Jumps x := by
  let := Fintype.ofFinite X
  obtain ⟨C, hc⟩ := Walk.crossings hiid h.centered h.variance
  filter_upwards [hc, h.sharp hiid] with ω hw ht c hc η hη hd
  let H := fun n => (logProfile D j).score n - (logProfile D i).score n
  let W := fun n => (a j - a i) * Walk.sum f Xs n ω
  let b := deflect c η H W
  have hb := deflect_cooling hc hη H W
  refine ⟨hb, fun v => ?_⟩
  have hh := ht b c hb v
  let F := path D Xs ω b v
  have hs : Line.Sweep (fun n => F n j - F n i) :=
    hh.sweep (hb.sweep hw (Walk.bounded_steps _ _ _)) hi hl ha
  have he : Tendsto (fun n => |F n j - F n i|) atTop atTop := by
    refine deflect_gap (r := logOffset D c v j - logOffset D c v i)
      (H := H) (W := W) (c := c) (Y := fun n => F n j - F n i)
      hη hd (sub_pos.mpr hp) (Line.score_ratio (s := logProfile D i) (t := logProfile D j) hl) ?_
    refine (hh.error i j hi hl).congr fun n => ?_
    simp only [F, W, H, b, Line.difference]
    ring
  have heq : logOdds F i j = fun n => F n j - F n i := funext fun _ => log_odds _ _ _
  rw [← heq] at hs
  have hu : Tendsto (fun n => |logOdds F i j n|) atTop atTop := by rw [heq]; exact he
  exact ⟨hs, hu, hs.jumps hu⟩

/-- Eventually almost certain every day, with near-complete
one-day reversals in both directions arbitrarily late. -/
def Abrupt (F : ℕ → Bool → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    (∀ᶠ n in atTop, ∃ i, 1 - ε < posterior (F n) i) ∧
    ∀ i : Bool, ∃ᶠ n in atTop, 1 - ε < posterior (F n) i ∧
      1 - ε < posterior (F (n + 1)) (!i)

theorem abrupt_of_jumps {F : ℕ → Bool → ℝ}
    (he : Tendsto (fun n => |logOdds F false true n|) atTop atTop)
    (hj : Line.Jumps (logOdds F false true)) : Abrupt F := by
  intro ε hε
  let A := -log ε
  have h (n) : (A < logOdds F false true n → 1 - ε < posterior (F n) false) ∧
      (logOdds F false true n < -A → 1 - ε < posterior (F n) true) := by
    have ht := (posterior (F n)).sum_eq_one
    rw [Fintype.sum_bool] at ht
    simp only [logOdds, log_odds, A, neg_neg]
    constructor
    · intro he
      have hl := (posterior_le_odds (F n) true false).trans_lt
        ((lt_log_iff_exp_lt hε).mp (by linarith))
      linarith
    intro he
    have hl := (posterior_le_odds (F n) false true).trans_lt ((lt_log_iff_exp_lt hε).mp he)
    linarith
  refine ⟨?_, fun i => ?_⟩
  · filter_upwards [he.eventually_gt_atTop A] with n hn
    rcases lt_abs.mp hn with h'|h'
    · exact ⟨false, (h n).1 h'⟩
    exact ⟨true, (h n).2 (lt_neg.mp h')⟩
  cases i
  · exact (hj A).2.mono fun n hn => ⟨(h n).1 hn.1, (h (n+1)).2 hn.2⟩
  exact (hj A).1.mono fun n hn => ⟨(h n).2 hn.1, (h (n+1)).1 hn.2⟩

/-- No affine-line hypothesis is needed for a pair. Ordinary WBIC
temperatures realize *every* probability vector for arbitrarily long
stretches. An asymptotically equivalent, prefix-dependent schedule
can instead produce repeated, abrupt posterior reversals. -/
theorem binary (D : Bool → Basin q) (hiid : IsIIDSample q Xs P)
    (hl : (D true).loss = (D false).loss)
    (hd : ¬ (D false).reference =ᵐ[q] (D true).reference)
    (hp : (D false).lam < (D true).lam) :
    ∀ᵐ ω ∂P, ∀ c : ℝ, 0 < c →
      (∀ v : Bool → ℝ, Line.ClusterLaw (path D Xs ω (fun n => c / log n) v)
        (fun p => (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1)) ∧
      ∀ η : ℕ → ℝ, Tendsto η atTop (𝓝 0) → Tendsto (fun n => η n * log n) atTop atTop →
        let H := fun n => (logProfile D true).score n - (logProfile D false).score n
        let W := fun n => Walk.sum ((D true).contrast (D false)) Xs n ω
        let b := deflect c η H W
        Cooling b c ∧ ∀ v : Bool → ℝ, Abrupt (path D Xs ω b v) := by
  let a : Bool → ℝ := fun i => if i then 1 else 0
  have h : OnLine D a ((D true).contrast (D false)) := by
    refine ⟨?_, contrast_variance _ _ Integrable.of_finite Integrable.of_finite
      (Walk.finite_lp _ _) hl (fun e => hd e.symm), ?_⟩
    · rw [contrast_mean _ _ Integrable.of_finite Integrable.of_finite, hl, sub_self]
    intro i j _ _
    refine Eventually.of_forall fun x => ?_
    cases i <;> cases j <;> simp [a, contrast]
  have hx (i : Bool) : Line.Exposed (logProfile D) a i := by
    let z := (D true).lam - (D false).lam
    refine ⟨toLex (if i then z + 1 else z - 1, 0), fun j hj => .inr ⟨?_, .inl ?_⟩⟩
    · cases i <;> cases j <;> simp [Line.adjust, logProfile, hl]
    cases i <;> cases j <;>
      first | exact (hj rfl).elim | simp [a, z, logProfile, Line.adjust]; linarith
  have ha (u : Bool → ℝ) : Line.Mixture (logProfile D) a u =
      (fun p => (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1) := by
    funext p
    apply propext
    rw [Line.mixture_iff_adjacent hx]
    refine ⟨fun hp => ⟨hp.1, hp.2.1⟩, fun hp => ⟨hp.1, hp.2, fun i j _ _ k => ?_⟩⟩
    cases i <;> cases j <;> cases k <;> norm_num [a]
  have hlo (i : Bool) : (D false).loss ≤ (D i).loss := by cases i <;> simp [hl]
  have hr := h.reversals hiid hlo hl (by simp [a]) hp
  filter_upwards [h.invLog_clusters hiid, hr] with ω hw ht c hc
  refine ⟨fun v => by rw [← ha (logOffset D c v)]; exact hw c hc v, fun η hη hh => ?_⟩
  have hu := ht c hc η hη hh
  simp only [a, ite_true, Bool.false_eq_true, ite_false, sub_zero, one_mul] at hu
  exact ⟨hu.1, fun v => abrupt_of_jumps (hu.2 v).2.1 (hu.2 v).2.2⟩

end Basin

end Rati.SLT.Phase

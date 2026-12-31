/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.Critical
import RatiSLT.Phase.Synchrony

/-!
# What can readers of a common training stream learn?

An unknown state specifies the singular model family used to fit a
public iid sequence. Each reader gets a panel of noisy posterior draws.
We compute the most informative learnable fact on **one** probability-one
event, without countability of the state space, readers or models.

At effective sizes up to order √n, common reports depend on the leading
strata alone. Above √n log n, along a line of competing references, two
strata must be optimal for a common tilt. Cooling to the square-root
scale can therefore create observables. The panel size can oscillate
in any fixed positive finite range.
-/

noncomputable section
namespace Rati.SLT.Phase

open Filter MeasureTheory ProbabilityTheory Set Real Topology SingularLearningTheory
open Rati.Learning Rati.Condensation Rati.Condensation.CommonRecovery

variable {I J X Ω : Type*} [MeasurableSpace X] [Fintype X] [Nonempty X]
  [MeasurableSingletonClass X] {q : Measure X} [IsProbabilityMeasure q]
  {Xs : ℕ → Ω → X} {ω : Ω} {b : ℕ → ℝ} {r d c : ℝ}

namespace Frequencies.Typical

/-- Every nondegenerate centered projection of the count process
visits every level. The direction can even be chosen after seeing
the stream. -/
theorem projected (hw : Typical q Xs ω) {f : X → ℝ}
    (hc : ∫ x, f x ∂q = 0) (hv : 0 < Var[f; q]) (u : ℝ) :
    Sustained (fun n => Walk.scaled f Xs n ω) u := by
  have hp : ∃ y, q {y} ≠ 0 ∧ f y ≠ 0 := by
    by_contra! h
    have he : f =ᵐ[q] 0 := ae_iff_of_countable.mpr h
    exact hv.ne' ((variance_congr he).trans (variance_zero q))
  obtain ⟨y,hy,hf⟩ := hp
  let z (x : X) := centered q x y
  have he (g : X → ℝ) : pairing z g = g y - ∫ x, g x ∂q := by
    rw [pairing,show ∑ x, z x * g x = _ from centered_sum q g y]
    ring
  have hz : z ∈ tangent q := by
    rw [tangent_iff]
    exact fun g hg => (he g).trans (sub_eq_zero.mpr (ae_iff_of_countable.mp hg _ hy))
  have h := (hw.visits _ (tangent_smul hz (u / f y))).map (pairing_continuous f).continuousAt
  simpa only [pairing_smul, he, hc, sub_zero, div_mul_cancel₀ _ hf, sample_eq, mul_zero,
    Walk.scaled, Walk.sum] using h

/-- Every two-term penalty window recurs, on the same event for all
sufficiently smooth schedules and all one-dimensional projections. -/
theorem windows (hw : Typical q Xs ω) {f : X → ℝ}
    (hc : ∫ x, f x ∂q = 0) (hv : 0 < Var[f; q]) (hb : Walk.FineScale b) :
    Line.Visits (fun n => b n * Walk.sum f Xs n ω) := by
  have hl : ∃ᶠ n in atTop, Walk.sum f Xs n ω < -√n := by
    have hs := (hw.projected hc hv (-2)).cluster.frequently (p := fun x => x < -1)
      (gt_mem_nhds (by norm_num))
    refine (hs.and_eventually (eventually_gt_atTop 0)).mono fun n hn => ?_
    have hp : 0 < √(n:ℝ) := sqrt_pos.mpr (by exact_mod_cast hn.2)
    have hh := (inv_mul_lt_iff₀ hp).mp hn.1
    simpa using hh
  have hu : ∃ᶠ n : ℕ in atTop, √n < Walk.sum f Xs n ω := by
    have hs := (hw.projected hc hv 2).cluster.frequently (p := fun x => 1 < x)
      (lt_mem_nhds (by norm_num))
    refine (hs.and_eventually (eventually_gt_atTop 0)).mono fun n hn => ?_
    have hp : 0 < √(n:ℝ) := sqrt_pos.mpr (by exact_mod_cast hn.2)
    have hh := (lt_inv_mul_iff₀ hp).mp hn.1
    simpa using hh
  intro w
  have hd : Tendsto (fun n => Line.center w (n+1) - Line.center w n) atTop (𝓝 0) := by
    have hh := (Walk.Target.log_steps.1.const_mul (ofLex w).1).add
      (Walk.Target.log_steps.2.const_mul (ofLex w).2)
    rw [mul_zero, mul_zero, add_zero] at hh
    exact hh.congr fun n => by unfold Line.center; ring
  obtain ⟨φ, hφ, he⟩ := hb.visit_of_swings hl hu (Walk.bounded_steps f Xs ω)
    (Basin.center_ratio w) hd
  exact ⟨φ,hφ,(he 0).abs.isBoundedUnder_le.eventually_le⟩

omit [MeasurableSingletonClass X] in
/-- A single sequence of returns to zero works for every power and
every adaptive prefactor on the small side of the transition. -/
theorem neutral (hw : Typical q Xs ω) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ b r, PowerCalendar b r → r ≤ 1 / 2 →
      Tendsto (fun n => shift q Xs ω b (φ n)) atTop (𝓝 0) := by
  obtain ⟨φ,hφ,hv⟩ := (hw.visits 0 (directions q).zero_mem).cluster.tendsto_subseq
  refine ⟨φ,hφ,fun b r hb hr => ?_⟩
  obtain ⟨K,_,he⟩ := hb.sqrt_bound hr
  have ht := hv.norm.const_mul K
  rw [norm_zero,mul_zero] at ht
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [hφ.tendsto_atTop.eventually he] with n hn
  rw [shift,norm_smul,norm_eq_abs]
  exact mul_le_mul_of_nonneg_right hn (norm_nonneg _)

end Frequencies.Typical

open Frequencies

namespace Basin

variable [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

/-- Posterior law for a public training seed. -/
def draws (D : I → Basin q) (Xs : ℕ → Ω → X) (ω : Ω)
    (b : ℕ → ℝ) (v : I → ℝ) (n : ℕ) : ProbDist I ℝ := posterior (path D Xs ω b v n)

theorem neutral_limit (D : I → Basin q) (hw : Typical q Xs ω)
    (hb : PowerCalendar b r) (hr : r ≤ 1 / 2) (v : I → ℝ) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) (hv : Tendsto (fun n => shift q Xs ω b (φ n)) atTop (𝓝 0)) :
    Tendsto (fun n => trajectory D Xs ω b v (φ n)) atTop (𝓝 (criticalMass D v 0)) := by
  have hh := ((criticalMass_continuous D v).tendsto _).comp hv
  simpa only [Function.comp_def,sub_add_cancel,zero_add] using
    ((tracks_critical D hw hb hr v).comp hφ.tendsto_atTop).add hh

/-- Different states can have different schedules below and up
to the transition. The critical fluctuations do not obstruct
simultaneous survival, even with adaptive choices. -/
theorem concurrent_sqrt (D : I → Basin q) (E : J → Basin q) (hw : Typical q Xs ω)
    (hb : PowerCalendar b r) (hr : r ≤ 1 / 2)
    {b' : ℕ → ℝ} {r' : ℝ} (hb' : PowerCalendar b' r') (hr' : r' ≤ 1 / 2)
    (v : I → ℝ) (u : J → ℝ) (i : I) (j : J) :
    Synchrony.Concurrent (draws D Xs ω b v) (draws E Xs ω b' u) i j ↔
      i ∈ champions D ∧ j ∈ champions E := by
  constructor
  · intro h
    constructor
    · by_contra hn
      apply h
      exact squeeze_zero
        (fun _ => mul_nonneg ((posterior _).nonneg _) ((posterior _).nonneg _))
        (fun _ => mul_le_of_le_one_right ((posterior _).nonneg _) ((posterior _).le_one _))
        ((sqrt_vanishes_iff D hw hb hr v i).mpr hn)
    · by_contra hn
      apply h
      exact squeeze_zero
        (fun _ => mul_nonneg ((posterior _).nonneg _) ((posterior _).nonneg _))
        (fun _ => mul_le_of_le_one_left ((posterior _).nonneg _) ((posterior _).le_one _))
        ((sqrt_vanishes_iff E hw hb' hr' u j).mpr hn)
  rintro ⟨hi,hj⟩ hz
  obtain ⟨φ,hφ,hv⟩ := hw.neutral
  have hD := neutral_limit D hw hb hr v hφ (hv _ _ hb hr)
  have hE := neutral_limit E hw hb' hr' u hφ (hv _ _ hb' hr')
  have hc := (tendsto_pi_nhds.mp hD i).mul (tendsto_pi_nhds.mp hE j)
  have hp : 0 < criticalMass D v 0 i * criticalMass E u 0 j := mul_pos (Gibbs.pos hi _)
    (Gibbs.pos hj _)
  exact hp.ne' (tendsto_nhds_unique hc (hz.comp hφ.tendsto_atTop))

/-- At large effective sample sizes, separate recurrence of two
sources no longer suffices. The empirical tilt must be common. -/
theorem concurrent_line {D : I → Basin q} {E : J → Basin q} {a : I → ℝ} {a' : J → ℝ}
    {f : X → ℝ} (hD : OnLine D a f) (hE : OnLine E a' f) (hw : Typical q Xs ω)
    (hb : Effective b r d c) (hs : Walk.FineScale b)
    (v : I → ℝ) (u : J → ℝ) (i : I) (j : J) :
    Synchrony.Concurrent (draws D Xs ω b v) (draws E Xs ω b u) i j ↔
      ∃ w, Optimal (Line.adjust (fixedProfile D) a w) i ∧
        Optimal (Line.adjust (fixedProfile E) a' w) j := by
  have hF := hD.sharp_of_tame hb hw.toTame (fun k => hw.temper (D k) hb) v
  have hG := hE.sharp_of_tame hb hw.toTame (fun k => hw.temper (E k) hb) u
  have he := Line.concurrent_iff hF.competition hG.competition hb.diverges
    (path_scale hb hw.toTame (fun k => hw.temper (D k) hb) v)
    (path_scale hb hw.toTame (fun k => hw.temper (E k) hb) u)
    (hw.windows hD.centered hD.variance hs) i j
  rw [(scaleWindow_surjective hb.power d).exists] at he
  simpa only [optimal_scaleWindow hb.power] using! he

namespace Readers

variable {R Θ A : Type} {Y : R → Type} [∀ k, Fintype (Y k)]
  (S : Finset R) (D : R → Θ → I → Basin q) (K : ∀ k, Θ → Channel I (Y k) ℝ)
  (v : R → Θ → I → ℝ) (N : R → ℕ → ℕ) (a : R → Θ → I → ℝ)

/-- Report panel for each reader. The dependence of K on the state
allows a common sensor to be applied after a latent state-dependent
readout. Constant K in this argument means a sensor of the index. -/
def experiment (Xs : ℕ → Ω → X) (ω : Ω) (b : R → ℕ → ℝ) :=
  Synchrony.panel (fun k x => draws (D k x) Xs ω (b k) (v k x)) K N

/-- Edges on the small side of the transition, including equality. -/
def leading (k : R) (x y : Θ) : Prop :=
  ∃ i j z, 0 < K k x i z ∧ 0 < K k y j z ∧
    i ∈ champions (D k x) ∧ j ∈ champions (D k y)

/-- Above the transition, the window is shared between the two
hypotheses but may differ from edge to edge. -/
def tilted (k : R) (x y : Θ) : Prop :=
  ∃ i j z, 0 < K k x i z ∧ 0 < K k y j z ∧ ∃ w,
    Optimal (Line.adjust (fixedProfile (D k x)) (a k x) w) i ∧
    Optimal (Line.adjust (fixedProfile (D k y)) (a k y) w) j

omit [Fintype X] [Nonempty X] [MeasurableSingletonClass X] [IsProbabilityMeasure q]
  [Fintype I] [Nonempty I] in
theorem leading_tilted (k : R) (x y : Θ) :
    leading D K k x y → tilted D K a k x y := by
  rintro ⟨i,j,z,hi,hj,hx,hy⟩
  have he (s : Θ) : Line.adjust (fixedProfile (D k s)) (a k s) (toLex (0,0)) =
      profiles (D k s) 1 := by
    funext u
    simp [Line.adjust, fixedProfile, profiles, profile, Profile.basin]
  exact ⟨i,j,z,hi,hj,toLex (0,0), by rw [he]; exact hx, by rw [he]; exact hy⟩

variable {S N} {b₁ b₂ : R → ℕ → ℝ} {f : R → X → ℝ}

/-- Any world type, including a continuum of different fitted models.
No synchronization of the clocks of different readers is needed. -/
theorem small (hw : Typical q Xs ω)
    (hN : ∀ k ∈ S, ∃ M, ∀ᶠ n in atTop, 0 < N k n ∧ N k n ≤ M)
    (h : ∀ k ∈ S, ∃ r, PowerCalendar (b₁ k) r ∧ r ≤ 1 / 2) :
    learnablePart S (experiment D K v N Xs ω b₁) = components S (leading D K) := by
  rw [experiment, Synchrony.common _ _ _ _ hN]
  refine CommonRecovery.congr S fun k hk x y => ?_
  obtain ⟨r,hb,hr⟩ := h k hk
  simp only [Synchrony.link,leading,concurrent_sqrt _ _ hw hb hr hb hr]

/-- The shared-window graph is independent of the prior shifts and
of the polynomial and logarithmic exponents of each smooth clock. -/
theorem large (hw : Typical q Xs ω)
    (hN : ∀ k ∈ S, ∃ M, ∀ᶠ n in atTop, 0 < N k n ∧ N k n ≤ M)
    (hl : ∀ k ∈ S, ∀ x, OnLine (D k x) (a k x) (f k))
    (h : ∀ k ∈ S, (∃ r d c, Effective (b₂ k) r d c) ∧ Walk.FineScale (b₂ k)) :
    learnablePart S (experiment D K v N Xs ω b₂) = components S (tilted D K a) := by
  rw [experiment, Synchrony.common _ _ _ _ hN]
  refine CommonRecovery.congr S fun k hk x y => ?_
  obtain ⟨⟨r,d,c,hb⟩,hs⟩ := h k hk
  simp only [Synchrony.link,tilted,concurrent_line (hl k hk x) (hl k hk y) hw hb hs]

omit [Fintype X] [Nonempty X] [MeasurableSingletonClass X] [IsProbabilityMeasure q]
  [Fintype I] [Nonempty I] in
/-- All observables shared in the large regime are preserved on
cooling. Equality of partitions is decided by the *components*
of the leading graph, so extra edges alone need not change it. -/
theorem unchanged_iff :
    components S (tilted D K a) = components S (leading D K) ↔
      ∀ k ∈ S, ∀ x y, tilted D K a k x y →
        components S (leading D K) x = components S (leading D K) y := by
  constructor
  · intro he k hk x y hxy
    rw [← he]
    exact linked S hk hxy
  intro h
  have h₁ := (factors S _ _).mpr h
  have h₂ : Function.FactorsThrough (components S (tilted D K a))
      (components S (leading D K)) :=
    (factors S _ _).mpr fun k hk x y hxy => linked S hk (leading_tilted D K a k x y hxy)
  funext x
  ext y
  change Linked (view (tilted D K a)) S x y ↔ Linked (view (leading D K)) S x y
  rw [← part_eq_iff, ← part_eq_iff]
  exact ⟨fun e => h₁ e,fun e => h₂ e⟩

variable [Fintype Θ] [Nonempty Θ] [Fintype A] [Nonempty A] [DecidableEq A]

/-- Exact transition in worst-state decoding error. The prior weights
and the bounded panel sizes may differ between the regimes. -/
theorem emergence_iff (hw : Typical q Xs ω)
    (hN : ∀ k ∈ S, ∃ M, ∀ᶠ n in atTop, 0 < N k n ∧ N k n ≤ M)
    {N' : R → ℕ → ℕ} (hN' : ∀ k ∈ S, ∃ M, ∀ᶠ n in atTop, 0 < N' k n ∧ N' k n ≤ M)
    (hl : ∀ k ∈ S, ∀ x, OnLine (D k x) (a k x) (f k))
    (h₁ : ∀ k ∈ S, ∃ r, PowerCalendar (b₁ k) r ∧ r ≤ 1 / 2)
    (h₂ : ∀ k ∈ S, (∃ r d c, Effective (b₂ k) r d c) ∧ Walk.FineScale (b₂ k))
    (v' : R → Θ → I → ℝ) (g : Θ → A) :
    (¬ Learns S (experiment D K v N Xs ω b₂) g) ∧ Learns S (experiment D K v' N' Xs ω b₁) g ↔
      (∃ k ∈ S, ∃ x y, tilted D K a k x y ∧ g x ≠ g y) ∧
      ∀ k ∈ S, ∀ x y, leading D K k x y → g x = g y := by
  rw [learns_iff, learns_iff, small D K v' hw hN' h₁, large D K v a hw hN hl h₂,
    factors, factors]
  push Not
  rfl

end Readers
end Basin
end Rati.SLT.Phase

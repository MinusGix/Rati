/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.PathThreshold
import RatiSLT.Analytic.Recurrence
import RatiSLT.Phase.Windows

/-!
# The full posterior cluster set at critical temperatures

For collinear optimal references the two schedules give a closed strip
and a closed segment of accessible tilts respectively. Every finite
displacement at each boundary is visited, by strict overshoots of the
iterated-logarithm envelope and vanishing steps. This determines even
the terminal mixture weights, including nonvertex limits and arbitrary
prior odds. The data alphabet can be infinite.

All conclusions use the empirical free energies. Competing dimensions,
multiplicities, densities and local parameter spaces can differ.
-/

noncomputable section

namespace Rati.SLT.Phase.Stream.LIL

open MeasureTheory ProbabilityTheory Filter Topology Real Set Function SingularLearningTheory

/-- Path inputs for a centered scalar total. They are independent
of the basin parameters, temperatures and log weights. -/
structure ScalarPath (T : ℕ → ℝ) (σ : ℝ) : Prop where
  trace : CompactTrace (fun n => T n / radius n) (Icc (-σ) σ)
  sharp : Extremes (fun n => T n / radius n) σ
  slow : ∀ b, Moderate b → Slow (fun n => b n * T n)

theorem scalar_path {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    {q : Measure X} [IsProbabilityMeasure q] {P : Measure Ω} {Xs : ℕ → Ω → X}
    {f : X → ℝ} (hiid : IsIIDSample q Xs P) (hf : Score q f) (h₃ : MemLp f 3 q) :
    ∀ᵐ ω ∂P, ScalarPath (fun n => total f n (fun i => Xs i ω)) √(cross q f f) := by
  let g : Unit → X → ℝ := fun _ => f
  have hg (_ : Unit) : Score q f := hf
  have he : Icc (-√(cross q f f)) √(cross q f f) =
      (fun y : Unit → ℝ => y ()) '' ellipsoid q g := by
    ext r
    have hp := project (q := q) (F := g) (r := r) hg (fun _ => 1)
    have hc : combination g (fun _ => 1) = f := by ext; simp [combination, g]
    simpa only [mem_Icc, mem_image, ← abs_le, hc, Fintype.sum_unique, one_mul] using hp.symm
  filter_upwards [iid_trace (F := g) hiid hg, iid_extremes hiid hf h₃] with ω hω he'
  refine ⟨?_,he'.1,he'.2⟩
  rw [he]
  exact hω.image fun _ _ _ _ ht => tendsto_pi_nhds.mp ht ()

theorem ScalarPath.rescale {T b U : ℕ → ℝ} {σ c : ℝ}
    (H : ScalarPath T σ) (hc : 0 < c)
    (hu : Tendsto (fun n => b n * radius n / U n) atTop (𝓝 c)) :
    CompactTrace (fun n => b n * T n / U n) (Icc (-(c*σ)) (c*σ)) := by
  have he : Icc (-(c*σ)) (c*σ) = (fun x => c*x) '' Icc (-σ) σ := by
    ext y
    constructor
    · rintro ⟨hl,hr⟩
      exact ⟨y/c,⟨(le_div_iff₀ hc).mpr (by linarith),
        (div_le_iff₀ hc).mpr (by linarith)⟩,mul_div_cancel₀ _ hc.ne'⟩
    rintro ⟨x,hx,rfl⟩
    rw [← mul_neg]
    exact ⟨mul_le_mul_of_nonneg_left hx.1 hc.le,mul_le_mul_of_nonneg_left hx.2 hc.le⟩
  rw [he]
  refine H.trace.image fun y _ φ hφ ht => ?_
  refine ((hu.comp hφ.tendsto_atTop).mul ht).congr' ?_
  filter_upwards [hφ.tendsto_atTop.eventually (eventually_gt_atTop 0),
    hφ.tendsto_atTop.eventually (time_top.eventually_gt_atTop 0)] with n hn ht
  simp only [comp_apply,div_mul_div_comm]
  rw [mul_right_comm, mul_div_mul_right _ _ (radius_pos hn ht).ne']

end Rati.SLT.Phase.Stream.LIL

namespace Rati.SLT.Phase.Stream.LIL.Penalty

open MeasureTheory ProbabilityTheory Filter Topology Real Set Function SingularLearningTheory

variable (k : Penalty) {c σ : ℝ} {T : ℕ → ℝ}

/-- Tilts in the log effective sample size and its logarithm. -/
def windows (c σ : ℝ) : Set Line.Window :=
  match k with
  | .rlct => Line.strip (2*c*σ)
  | .multiplicity => Line.segment (c*σ)

def secondary (c : ℝ) (n : ℕ) := log (k.logSize c n)

def signal (c : ℝ) (T : ℕ → ℝ) (n : ℕ) := k.temperature c n * T n

variable (hc : 0 < c)
include hc

theorem scales : Line.Scales (k.logSize c) (k.secondary c) :=
  ⟨k.logSize_top hc, tendsto_log_atTop.comp (k.logSize_top hc),
    Profile.log_div.comp (k.logSize_top hc)⟩

theorem covers (H : ScalarPath T σ) :
    Line.Covers (k.logSize c) (k.secondary c) (k.signal c T) (k.windows c σ) := by
  cases k with
  | rlct =>
    apply (rlct.scales hc).strip_cover
    have ht := (rlct.logSize_ratio hc).inv₀ (by norm_num)
    norm_num at ht
    refine H.rescale (b := rlct.temperature c) (mul_pos two_pos hc) ?_
    refine (ht.mul_const c).congr' ?_
    filter_upwards [rlct.exact_size c] with n hn
    rw [hn, size]
    ring
  | multiplicity =>
    apply (multiplicity.scales hc).segment_cover
    have ht := (((multiplicity.logLog_limit hc).div_atTop time_top).add_const 1).inv₀
      (by norm_num)
    norm_num at ht
    refine H.rescale (b := multiplicity.temperature c) hc ?_
    have he := ht.const_mul c
    rw [mul_one] at he
    refine he.congr' ?_
    filter_upwards [multiplicity.exact_size c, time_top.eventually_gt_atTop 0] with n hn hp
    rw [hn, sub_div, div_self hp.ne', sub_add_cancel, inv_div, size, secondary]
    ring

/-- At every accessible tilt, the offset sweeps the entire real line.
The equality cases use overshoots on a scale smaller than the LIL. -/
theorem visits (H : ScalarPath T σ) (hσ : 0 < σ) {w : Line.Window} (hw : w ∈ k.windows c σ)
    (t : ℝ) : MapClusterPt t atTop
      (Line.displacement (k.logSize c) (k.secondary c) (k.signal c T) w) := by
  let x := (ofLex w).1
  let y := (ofLex w).2
  let g := fun n => x * k.logSize c n + y * k.secondary c n
  have hx : k = .multiplicity → x = 0 := by
    rintro rfl
    exact hw.1
  have hg := k.linear_drift hc (tendsto_const_nhds (x := (0 : ℝ))) (g := g) x y
    (Eventually.of_forall fun n => (add_zero _).symm) hx
  have hf : Follows (k.temperature c) g (fun n => T n / radius n)
      (fun n => g n - k.signal c T n) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0, time_top.eventually_gt_atTop 0] with n hn ht
    rw [mul_assoc, mul_div_cancel₀ _ (radius_pos hn ht).ne', signal, sub_self]
  have hu := H.sharp.both (k.moderate hc) hg hf hσ
  have he : ∀ A : ℝ, (∃ᶠ n in atTop, g n - k.signal c T n < -A) ∧
      (∃ᶠ n in atTop, A < g n - k.signal c T n) := by
    apply hu
    cases k with
    | rlct =>
      change |x/2/c| ≤ σ
      change |x| ≤ 2*c*σ at hw
      rw [abs_div,abs_div,abs_of_pos hc,abs_of_pos (show 0 < (2:ℝ) from two_pos),
        div_le_iff₀ hc,div_le_iff₀ two_pos]
      linarith
    | multiplicity =>
      change |y/c| ≤ σ
      rw [abs_div,abs_of_pos hc,div_le_iff₀ hc,mul_comm]
      exact hw.2
  have hs := (H.slow _ (k.moderate hc)).sub hg.slow
  apply hs.recurrent
  unfold signal at he
  intro A
  exact ⟨(he A).2.mono fun _ h => by linarith, (he A).1.mono fun _ h => by linarith⟩

theorem scan (H : ScalarPath T σ) (hσ : 0 < σ) :
    Line.Scan (k.logSize c) (k.secondary c) (k.signal c T) (k.windows c σ) :=
  ⟨k.scales hc,k.covers hc H,fun _ hw => k.visits hc H hσ hw⟩

end Rati.SLT.Phase.Stream.LIL.Penalty

namespace Rati.SLT.Phase.Basin

open MeasureTheory ProbabilityTheory Filter Topology Real Set Function SingularLearningTheory
open Rati.SLT.Phase.Stream.LIL

variable {I X Ω : Type*} [MeasurableSpace X] {q : Measure X} [IsProbabilityMeasure q]
  {D : I → Basin q} {a : I → ℝ} {f : X → ℝ} {Xs : ℕ → Ω → X} {ω : Ω}

/-- Sign convention of the local free energy, including log prior charges. -/
def offset (D : I → Basin q) (w : I → ℝ) (i : I) := w i - log (D i).amplitude

/-- A statement about a sample path prior to choosing a schedule. -/
structure TiltPath (D : I → Basin q) (a : I → ℝ) (f : X → ℝ)
    (Xs : ℕ → Ω → X) (ω : Ω) : Prop where
  fluctuation : ScalarPath (fun n => Walk.sum f Xs n ω) √Var[f; q]
  positive : 0 < √Var[f; q]
  expansion : ∀ (k : Penalty) (c : ℝ), 0 < c → ∀ (w : ℕ → I → ℝ) (w₀ : I → ℝ),
    Tendsto w atTop (𝓝 w₀) →
    Line.Expansion (chargedEnergy D Xs ω (k.temperature c) w) (fixedProfile D)
      a (offset D w₀) (k.logSize c) (k.secondary c)
      (k.signal c (fun n => Walk.sum f Xs n ω))

/-- Third moments are needed only for the common direction. The
higher-loss basins can have arbitrary integrable log references. -/
theorem OnLine.tilt_path [Finite I] [MeasurableSpace Ω] {P : Measure Ω}
    (h : OnLine D a f) (hiid : IsIIDSample q Xs P)
    (hint : ∀ i, Integrable (D i).reference q) (hf : Measurable f) (h₃ : MemLp f 3 q) :
    ∀ᵐ ω ∂P, TiltPath D a f Xs ω := by
  have hs : Score q f := ⟨hf,h₃.mono_exponent (by norm_num), h.centered⟩
  filter_upwards [h.fit hiid, ae_all_iff.mpr fun i => (D i).tempering_path hiid,
    ae_all_iff.mpr fun i => (D i).fit_ae_tendsto hiid (hint i), scalar_path hiid hs h₃]
    with ω he ha hl hω
  refine ⟨by rw [hs.variance]; exact hω, sqrt_pos.mpr h.variance, ?_⟩
  intro k c hc w w₀ hw
  let b := k.temperature c
  let t (x : ℕ × Ω) := b x.1
  let l := Filter.map (fun n : ℕ => (n, ω)) atTop
  have hb : Moderate b := k.moderate hc
  have ht (i) : (D i).Tempering Xs l t := ha i t hb.cool hb.effective
  let F := chargedEnergy D Xs ω b w
  have hv (i) := tendsto_pi_nhds.mp hw i
  have hscale (i) : Tendsto (fun n => F n i / (n * b n)) atTop (𝓝 (D i).loss) := by
    have h₁ := tendsto_map'_iff.mp ((ht i).energy_scale (tendsto_map' (hl i)))
    simpa only [add_zero, add_div, F, chargedEnergy, t] using!
      h₁.add ((hv i).div_atTop hb.effective)
  have hu (i) : Tendsto (fun n => F n i - (D i).approximation (b n) (n*b n) Xs (n,ω))
      atTop (𝓝 (offset D w₀ i)) := by
    have h₁ := tendsto_map'_iff.mp (ht i).energy_limit
    have h₂ := (hv i).add h₁
    rw [← sub_eq_add_neg] at h₂
    refine h₂.congr fun n => ?_
    simp only [t, F, chargedEnergy, comp_apply]
    ring
  constructor
  · intro i j _ hij
    have hj : 0 < (D j).loss - (D i).loss := sub_pos.mpr hij
    refine (((hscale j).sub (hscale i)).pos_mul_atTop hj hb.effective).congr' ?_
    filter_upwards [hb.effective.eventually_gt_atTop 0] with n hn
    rw [← sub_div, div_mul_cancel₀ _ hn.ne']
  intro i j hi hij
  refine ((hu j).sub (hu i)).congr' ?_
  filter_upwards [hb.effective.eventually_gt_atTop 1] with n hn
  have hh := he i j hi hij n
  simp only [F, approximation, (D i).log_scale hn, (D j).log_scale hn,
    profile, Profile.basin, Profile.realScore, one_mul, fixedProfile, Line.gap,
    Penalty.signal, Penalty.secondary, Penalty.logSize]
  change 1 < n * k.temperature c n at hn
  unfold b
  linear_combination k.temperature c n * hh

end Rati.SLT.Phase.Basin

namespace Rati.SLT.Phase

open Filter Topology Function Set Stream.LIL

variable {I : Type*} [Fintype I] [Nonempty I] {F : ℕ → I → ℝ}
  {s : I → Profile} {a u : I → ℝ} {U V Y : ℕ → ℝ} {W : Set Line.Window}

/-- Every fixed forward shift has the same subsequential limit
for a sequence with vanishing increments. -/
theorem Stream.LIL.Slow.shift {g : ℕ → ℝ} {x : ℝ} {φ : ℕ → ℕ}
    (h : Slow g) (hφ : Tendsto φ atTop atTop) (ht : Tendsto (g ∘ φ) atTop (𝓝 x))
    (r : ℕ) : Tendsto (fun n => g (φ n + r)) atTop (𝓝 x) := by
  induction r with
  | zero => exact ht
  | succ r ih =>
    have hu := (h.comp ((tendsto_add_atTop_nat r).comp hφ)).add ih
    simpa only [comp_apply, sub_add_cancel, Nat.add_assoc, zero_add] using hu

theorem Line.Expansion.slow (H : Line.Expansion F s a u U V Y)
    (hU : Slow U) (hV : Slow V) (hY : Slow Y) :
    ∀ j, Slow (fun n => posterior (F n) j) := by
  obtain ⟨i,h⟩ := Line.active_nonempty s a 0
  have hi := Line.Sharp.lowest h
  refine Basin.slow_posterior F i (S := {j | Line.Lowest s j}) hi ?_ ?_
  · intro j hj _
    have hg := Slow.of_limit (H.error i j hi (le_antisymm (hj i) (hi j)))
    refine (hg.add (((hU.scale ((s j).logCoeff - (s i).logCoeff)).add
      (hV.scale ((s i).logLogCoeff - (s j).logLogCoeff))).sub (hY.scale (a j - a i)))).congr ?_
    exact Eventually.of_forall fun n => sub_add_cancel _ _
  intro j hj
  exact H.higher i j hi (lt_of_not_ge fun he => hj (fun l => he.trans (hi l)))

/-- Long runs at every attainable mixture follow from slow changes of
the clocks and the fluctuation, even if some basins never compete. -/
theorem Line.Expansion.clusters (H : Line.Expansion F s a u U V Y) (h : Line.Scan U V Y W)
    (hU : Slow U) (hV : Slow V) (hY : Slow Y) :
    Line.ClusterLaw F (fun p => p ∈ Line.Layers W s a u) := by
  refine ⟨fun hp => H.necessary h hp, ?_⟩
  intro p hp
  obtain ⟨φ,hφ,ht⟩ := (H.limits h).reach p hp
  exact ⟨φ,hφ,fun r => ⟨fun _ _ hn => Nat.add_lt_add_right (hφ hn) r, fun i =>
    (H.slow hU hV hY i).shift hφ.tendsto_atTop (tendsto_pi_nhds.mp ht i) r⟩⟩

end Rati.SLT.Phase

namespace Rati.SLT.Phase.Basin

open MeasureTheory ProbabilityTheory Filter Topology Real Set Function SingularLearningTheory
open Rati.SLT.Phase.Stream.LIL

variable {I X Ω : Type*} [MeasurableSpace X] {q : Measure X} [IsProbabilityMeasure q]
  {D : I → Basin q} {a : I → ℝ} {f : X → ℝ} {Xs : ℕ → Ω → X} {ω : Ω}
  [Fintype I] [Nonempty I] {w : ℕ → I → ℝ} {w₀ : I → ℝ}
  (H : TiltPath D a f Xs ω) (k : Penalty) {c : ℝ} (hc : 0 < c)
  (hw : Tendsto w atTop (𝓝 w₀))

include H hc hw in
/-- On a single event of probability one, all critical schedules and
convergent prior charges admit exactly these recurrent mixtures.
Apply `Line.ClusterLaw.itinerary` to prescribe successive run lengths. -/
theorem TiltPath.clusters :
    Line.ClusterLaw (chargedEnergy D Xs ω (k.temperature c) w)
      (fun p => p ∈ Line.Layers (k.windows c √Var[f; q]) (fixedProfile D) a (offset D w₀)) :=
  (H.expansion k c hc w w₀ hw).clusters (k.scan hc H.fluctuation H.positive)
    (k.logSize_slow hc) ((k.logSize_slow hc).logarithm (k.logSize_top hc))
    (H.fluctuation.slow _ (k.moderate hc))

section Readers

open Rati.Learning Rati.Condensation Rati.Condensation.CommonRecovery

variable {R Θ : Type} [Nonempty Θ] {Z : R → Type} [∀ r, Fintype (Z r)]
  {X' : R → Type*} [∀ r, MeasurableSpace (X' r)]
  {q' : ∀ r, Measure (X' r)} [∀ r, IsProbabilityMeasure (q' r)]
  {F : ∀ r, Θ → I → Basin (q' r)} {A : R → Θ → I → ℝ}
  {x : ∀ r, ℕ → Ω → X' r} {g : ∀ r, X' r → ℝ}
  {v : R → Θ → ℕ → I → ℝ} {v₀ : R → Θ → I → ℝ}
  {l : R → Penalty} {d : R → ℝ}

/-- Each reader can have its own data law, schedule, prior and sensors.
Their streams may be dependent. The histories under comparison for
one reader share its scalar direction and training stream. -/
theorem tilt_readers (T : Finset R) (K : ∀ r, Θ → Channel I (Z r) ℝ)
    (N : R → ℕ → ℕ)
    (h : ∀ r ∈ T, ∀ y, TiltPath (F r y) (A r y) (g r) (x r) ω)
    (hd : ∀ r ∈ T, 0 < d r)
    (hv : ∀ r ∈ T, ∀ y, Tendsto (v r y) atTop (𝓝 (v₀ r y)))
    (hb : ∀ r ∈ T, ∃ M, ∀ᶠ n in atTop, 0 < N r n ∧ N r n ≤ M) :
    learnablePart T (Synchrony.panel
      (fun r y n => posterior (chargedEnergy (F r y) (x r) ω ((l r).temperature (d r))
        (v r y) n)) K N) =
      components T (Line.sharedAt K (fun r y => fixedProfile (F r y)) A
        (fun r => (l r).windows (d r) √Var[g r; q' r])) := by
  have hs (r) (hr : r ∈ T) := h r hr (Classical.arbitrary Θ)
  exact Line.common_windows T
    (fun r y => chargedEnergy (F r y) (x r) ω ((l r).temperature (d r)) (v r y))
    K N (fun r y => fixedProfile (F r y)) A
    (u := fun r y => offset (F r y) (v₀ r y))
    (fun r hr => (l r).scan (hd r hr) (hs r hr).fluctuation (hs r hr).positive)
    (fun r hr y => (h r hr y).expansion (l r) _ (hd r hr) _ _ (hv r hr y)) hb

end Readers

end Rati.SLT.Phase.Basin

/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Phase.Transition
import Rati.Condensation.LearnablePart

/-!
# Condensation from competing singularities

A reader receives a finite report drawn from a fixed channel conditional
on one posterior basin draw. Both the training data and the posterior
draw are random. Different readers and states can have different data
laws, free energies and observation channels.

We compute the learnable part exactly, without assuming that successive
reports are refining. A persistent link means the two states share a
possible report from their active basins. Positive report probabilities
may oscillate, and the active basins need not be singletons.
-/

noncomputable section

namespace Rati.SLT.Phase

open Filter MeasureTheory Topology Rati.Learning Rati.Condensation
open Rati.Condensation.CommonRecovery

variable {Ω I Y : Type*} [MeasurableSpace Ω]

/-- A statistical experiment in one state with a proved posterior support.
This also includes random winners at an incoherent loss tie. -/
structure Experiment (Ω I : Type*) [MeasurableSpace Ω] [Fintype I] [Nonempty I] where
  P : Measure Ω
  [prob : IsProbabilityMeasure P]
  energy : ℕ × Ω → I → ℝ
  measurable : ∀ n i, AEMeasurable (fun ω => energy (n, ω) i) P
  active : I → Prop
  law : SupportLaw P energy active

namespace Experiment

attribute [local instance] prob

variable [Fintype I] [Nonempty I] (E : Experiment Ω I)

theorem integrable (n : ℕ) (i : I) :
    Integrable (fun ω => posterior (E.energy (n, ω)) i) E.P := by
  have hm : AEMeasurable (fun ω => posterior (E.energy (n, ω)) i) E.P := by
    simp_rw [posterior_apply]
    exact (E.measurable n i).neg.exp.div
      (Finset.aemeasurable_fun_sum _ fun j _ => (E.measurable n j).neg.exp)
  refine Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (posterior_pos _ _)]
  exact (posterior _).le_one i

/-- Law of an actual posterior draw with the training sample averaged out. -/
def draw (n : ℕ) : ProbDist I ℝ where
  prob i := ∫ ω, posterior (E.energy (n, ω)) i ∂E.P
  nonneg _ := integral_nonneg fun _ => (posterior_pos _ _).le
  sum_eq_one := by
    rw [← integral_finsetSum _ (fun i _ => E.integrable n i)]
    simp [(posterior _).sum_eq_one]

/-- Each active index has strictly positive asymptotic lower mass,
regardless of the joint distribution of the tied remainders. -/
theorem draw_lower {i : I} (hi : E.active i) :
    ∃ c > (0 : ℝ), ∀ᶠ n in atTop, c ≤ E.draw n i := by
  obtain ⟨c, hc, δ, hδ, h⟩ := E.law.persists hi
  refine ⟨(1 - δ) * c, mul_pos (sub_pos.mpr hδ) hc, ?_⟩
  filter_upwards [h] with n hn
  let bad := {ω | posterior (E.energy (n, ω)) i < c}
  let s := toMeasurable E.P bad
  have hs : MeasurableSet s := measurableSet_toMeasurable ..
  have hb : E.P.real s ≤ δ := by
    rw [measureReal_def, measure_toMeasurable]
    exact hn
  have hbound := (integrable_const (μ := E.P) c).indicator hs
  have hu : (fun _ => c) ≤ fun ω => posterior (E.energy (n, ω)) i +
      s.indicator (fun _ => c) ω := by
    intro ω
    dsimp only
    by_cases hω : ω ∈ s
    · rw [Set.indicator_of_mem hω]
      exact le_add_of_nonneg_left (posterior_pos _ _).le
    · rw [Set.indicator_of_notMem hω, add_zero]
      exact le_of_not_gt fun h' => hω (subset_toMeasurable E.P bad h')
  have hm := integral_mono (integrable_const _) ((E.integrable n i).add hbound) hu
  simp only [Pi.add_apply] at hm
  rw [integral_add (E.integrable n i) hbound, integral_indicator_const c hs] at hm
  simp only [integral_const, probReal_univ, one_mul, smul_eq_mul] at hm
  change (1 - δ) * c ≤ ∫ ω, posterior (E.energy (n, ω)) i ∂E.P
  linarith [mul_le_mul_of_nonneg_right hb hc.le]

/-- Bounded posterior probabilities turn convergence in probability into
vanishing marginal mass. -/
theorem draw_zero {i : I} (hi : ¬ E.active i) :
    Tendsto (fun n => E.draw n i) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun _ hb => Eventually.of_forall fun n =>
    hb.trans_le ((E.draw n).nonneg i), fun ε hε => ?_⟩
  have h := (E.law.vanishes hi).eventually (gt_mem_nhds (half_pos hε))
  filter_upwards [eventually_inProbability.mp h (ε / 4) (by positivity)] with n hn
  let bad := {ω | ¬posterior (E.energy (n, ω)) i < ε / 2}
  let s := toMeasurable E.P bad
  have hs : MeasurableSet s := measurableSet_toMeasurable ..
  have hb : E.P.real s ≤ ε / 4 := by
    rw [measureReal_def, measure_toMeasurable]
    exact hn
  have hbound := (integrable_const (μ := E.P) (1 : ℝ)).indicator hs
  have hu : (fun ω => posterior (E.energy (n, ω)) i) ≤ fun ω =>
      ε / 2 + s.indicator (fun _ => (1 : ℝ)) ω := by
    intro ω
    dsimp only
    by_cases hω : ω ∈ s
    · rw [Set.indicator_of_mem hω]
      exact ((posterior _).le_one _).trans (le_add_of_nonneg_left (half_pos hε).le)
    · rw [Set.indicator_of_notMem hω, add_zero]
      exact le_of_lt (by_contra fun h' => hω (subset_toMeasurable E.P bad h'))
  have hm := integral_mono (E.integrable n i) ((integrable_const _).add hbound) hu
  simp only [Pi.add_apply] at hm
  rw [integral_add (integrable_const _) hbound, integral_indicator_const _ hs] at hm
  simp only [integral_const, probReal_univ, one_mul, smul_eq_mul, mul_one] at hm
  change (∫ ω, posterior (E.energy (n, ω)) i ∂E.P) < ε
  linarith

variable [Fintype Y] (K : Channel I Y ℝ)

/-- Report law after passing the draw through a possibly noisy sensor. -/
def report (n : ℕ) : ProbDist Y ℝ := (E.draw n).bind K

/-- A report has some source in the active set. -/
def Possible (y : Y) : Prop := ∃ i, E.active i ∧ 0 < K i y

theorem report_lower {y : Y} (h : E.Possible K y) :
    ∃ c > (0 : ℝ), ∀ᶠ n in atTop, c ≤ E.report K n y := by
  obtain ⟨i, hi, hy⟩ := h
  obtain ⟨c, hc, he⟩ := E.draw_lower hi
  refine ⟨c * K i y, mul_pos hc hy, ?_⟩
  filter_upwards [he] with n hn
  exact (mul_le_mul_of_nonneg_right hn hy.le).trans (Finset.single_le_sum
    (f := fun j => E.draw n j * K j y)
    (fun j _ => mul_nonneg ((E.draw n).nonneg j) ((K j).nonneg y)) (Finset.mem_univ i))

theorem report_zero {y : Y} (h : ¬ E.Possible K y) :
    Tendsto (fun n => E.report K n y) atTop (𝓝 0) := by
  have ht (i : I) : Tendsto (fun n => E.draw n i * K i y) atTop (𝓝 0) := by
    by_cases hi : E.active i
    · have hz : K i y = 0 := le_antisymm
        (not_lt.mp fun hp => h ⟨i, hi, hp⟩) ((K i).nonneg y)
      simp [hz]
    · simpa using (E.draw_zero hi).mul_const (K i y)
  simpa only [report, ProbDist.bind_apply, Finset.sum_const_zero] using
    tendsto_finsetSum Finset.univ (fun i _ => ht i)

end Experiment

section Overlap

variable [Fintype I] [Nonempty I] [Fintype Y]
  (E D : Experiment Ω I) (K H : Channel I Y ℝ)

/-- Each common optimal report yields a uniform eventual lower bound on
the overlap of the two sampling distributions. -/
theorem report_overlap_lower (h : ∃ y, E.Possible K y ∧ D.Possible H y) :
    ∃ c > (0 : ℝ), ∀ᶠ n in atTop, c ≤ 1 - tvDist (E.report K n) (D.report H n) := by
  obtain ⟨y, hy, hy'⟩ := h
  obtain ⟨a, ha, hu⟩ := E.report_lower K hy
  obtain ⟨b, hb, hv⟩ := D.report_lower H hy'
  refine ⟨min a b, lt_min ha hb, ?_⟩
  filter_upwards [hu, hv] with n hn hn'
  rw [← sum_min_eq_one_sub_tvDist]
  exact (min_le_min hn hn').trans (Finset.single_le_sum
    (f := fun z => min (E.report K n z) (D.report H n z))
    (fun z _ => le_min ((E.report K n).nonneg z) ((D.report H n).nonneg z))
    (Finset.mem_univ y))

/-- Persistent overlap is either bounded below by a positive constant
or tends to zero. This excludes the intermediate case of a positive
limsup with zero liminf, without requiring convergence of the rows. -/
theorem report_separation_iff :
    Tendsto (fun n => tvDist (E.report K n) (D.report H n)) atTop (𝓝 1) ↔
      ¬ ∃ y, E.Possible K y ∧ D.Possible H y := by
  constructor
  · intro h he
    obtain ⟨c, hc, hu⟩ := report_overlap_lower E D K H he
    obtain ⟨n, hn, hn'⟩ := (hu.and (h.eventually (lt_mem_nhds (sub_lt_self 1 hc)))).exists
    linarith
  · intro h
    have hmin (y : Y) : Tendsto (fun n => min (E.report K n y) (D.report H n y))
        atTop (𝓝 0) := by
      have h0 (n : ℕ) : 0 ≤ min (E.report K n y) (D.report H n y) :=
        le_min ((E.report K n).nonneg y) ((D.report H n).nonneg y)
      by_cases he : E.Possible K y
      · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (D.report_zero H fun hd => h ⟨y, he, hd⟩) h0 fun n => min_le_right _ _
      · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (E.report_zero K he) h0 fun n => min_le_left _ _
    have ht := tendsto_finsetSum Finset.univ fun y _ => hmin y
    simpa only [sum_min_eq_one_sub_tvDist, Finset.sum_const_zero, sub_sub_cancel, sub_zero]
      using (tendsto_const_nhds (x := (1 : ℝ))).sub ht

end Overlap

section Readers

variable {R Θ A : Type} {Y : R → Type} [∀ r, Fintype (Y r)]
  [Fintype I] [Nonempty I] (S : Finset R) (E : R → Θ → Experiment Ω I)
  (K : ∀ r, Channel I (Y r) ℝ)

/-- State-to-report experiment for each reader and sample size. -/
def reader (r : R) (n : ℕ) : Channel Θ (Y r) ℝ :=
  ⟨fun x => (E r x).report (K r) n⟩

/-- A reader could get the same report from both active basins. -/
def shared (r : R) (x y : Θ) : Prop :=
  ∃ z, (E r x).Possible (K r) z ∧ (E r y).Possible (K r) z

theorem persistent_iff_shared (r : R) (x y : Θ) :
    persistent (reader E K) r x y ↔ shared E K r x y := by
  unfold persistent shared
  change (¬ Tendsto (fun n => tvDist ((E r x).report (K r) n) ((E r y).report (K r) n))
    atTop (𝓝 1)) ↔ _
  rw [report_separation_iff, not_not]

/-- The most informative fact shared by posterior readers is the
component of the graph joining states through possible reports.
This applies to arbitrary state spaces. -/
theorem learnablePart_eq_components :
    learnablePart S (reader E K) = components S (shared E K) :=
  CommonRecovery.congr S fun r _ x y => persistent_iff_shared E K r x y

/-- For finite state spaces the graph at each small positive overlap
cutoff eventually gives exactly the learnable part. No monotonicity in
sample size or Blackwell refinement hypothesis is needed. -/
theorem posterior_stabilizes [Finite Θ] :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ᶠ n in atTop,
      partAt S (fun r => reader E K r n) t = learnablePart S (reader E K) := by
  have h (r : R) (x y : Θ) : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ᶠ n in atTop,
      overlap (fun a => reader E K a n) t r x y ↔ shared E K r x y := by
    by_cases hxy : shared E K r x y
    · obtain ⟨c, hc, hu⟩ := report_overlap_lower (E r x) (E r y) (K r) (K r) hxy
      filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hc)] with t ht
      exact hu.mono fun n hn => iff_of_true (lt_of_lt_of_le ht hn) hxy
    · have ht := (report_separation_iff (E r x) (E r y) (K r) (K r)).mpr hxy
      filter_upwards [self_mem_nhdsWithin] with t (ht' : 0 < t)
      filter_upwards [ht.eventually (lt_mem_nhds (sub_lt_self 1 ht'))] with n hn
      exact iff_of_false (not_lt.mpr (sub_le_comm.mp hn.le)) hxy
  have hall : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ᶠ n in atTop, ∀ (r : ↥S) x y,
      overlap (fun a => reader E K a n) t r x y ↔ shared E K r x y := by
    simp_rw [eventually_all]
    exact fun r => h r
  rw [learnablePart_eq_components]
  exact hall.mono fun _ ht => ht.mono fun _ hn => CommonRecovery.congr S fun r hr => hn ⟨r, hr⟩

/-- For a deterministic report and a unique optimal basin per state the
answer reduces to the common part of the reported winners. -/
theorem learnablePart_eq_part [∀ r, DecidableEq (Y r)]
    (o : ∀ r, I → Y r) (b : R → Θ → I)
    (hb : ∀ r ∈ S, ∀ x i, (E r x).active i ↔ i = b r x) :
    learnablePart S (reader E (fun r => Channel.ofDet (o r))) =
      part (fun r x => o r (b r x)) S := by
  rw [learnablePart_eq_components]
  apply of_views
  intro r hr x y
  have hp (w : Θ) (z : Y r) : (E r w).Possible (Channel.ofDet (o r)) z ↔
      o r (b r w) = z := by
    simp [Experiment.Possible, hb r hr, Channel.ofDet, ProbDist.dirac_apply]
    split <;> simp_all [eq_comm]
  simp only [shared, hp]
  exact ⟨fun ⟨_, h, h'⟩ => h.trans h'.symm, fun he => ⟨_, he, rfl⟩⟩

variable [Fintype Θ] [Nonempty Θ] [Fintype A] [Nonempty A] [DecidableEq A]

/-- A finite label has vanishing worst-state decoding error for every
reader iff no pair it distinguishes shares an optimal report. -/
theorem learns_iff_separated (f : Θ → A) :
    Learns S (reader E K) f ↔
      ∀ r ∈ S, ∀ x y, shared E K r x y → f x = f y := by
  rw [learns_iff, learnablePart_eq_components, factors]

/-- An exact test for a new observable across two regimes of the same
sensors. It suffices to break the old ambiguities across label classes.
Ambiguity *inside* a class is immaterial. -/
theorem emergence_iff (D : R → Θ → Experiment Ω I) (f : Θ → A) :
    (¬ Learns S (reader E K) f) ∧ Learns S (reader D K) f ↔
      (∃ r ∈ S, ∃ x y, shared E K r x y ∧ f x ≠ f y) ∧
      (∀ r ∈ S, ∀ x y, f x ≠ f y → ¬ shared D K r x y) := by
  rw [learns_iff_separated, learns_iff_separated]
  push Not
  exact and_congr_right fun _ => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun _ => forall_congr' fun _ => not_imp_not.symm

/-- A reader sharing one optimal report across two different labels
blocks common learning. If in the new phase every reader can read the
label from every surviving report, common learning follows. -/
theorem emergence (D : R → Θ → Experiment Ω I) (f : Θ → A)
    {r : R} (hr : r ∈ S) {x y : Θ} (hne : f x ≠ f y) {i j : I} {z : Y r}
    (hx : (E r x).active i) (hy : (E r y).active j)
    (hz : 0 < K r i z) (hz' : 0 < K r j z)
    (decode : ∀ r, Y r → A)
    (hd : ∀ r ∈ S, ∀ x i, (D r x).active i →
      ∀ z, 0 < K r i z → decode r z = f x) :
    (¬ Learns S (reader E K) f) ∧ Learns S (reader D K) f := by
  apply (emergence_iff S E K D f).mpr
  refine ⟨⟨r, hr, x, y, ⟨z, ⟨i, hx, hz⟩, ⟨j, hy, hz'⟩⟩, hne⟩, ?_⟩
  rintro a ha u v huv ⟨w, ⟨p, hp, hwp⟩, ⟨q, hq, hwq⟩⟩
  exact huv ((hd a ha u p hp w hwp).symm.trans (hd a ha v q hq w hwq))

end Readers

/-! ## A class of transitions with exactly computable observations

Each state names a target. All other basins pay the same surcharge,
which can depend on the target. It is enough that the surcharge be
nonnegative eventually. A fixed positive loss difference, a critical
`log n / n` difference, and multiplicity corrections are all allowed.

At a tie the target and the original winner can both retain posterior
mass. An optimal report is then ambiguous. We compute the common part
without assigning the tie to either basin probabilistically.
-/

/-- A family of baseline scores with one strict winner, and one cost
profile for each possible target. -/
structure Competition (I : Type*) where
  base : I
  score : I → Profile
  cost : I → Profile
  first : ∀ k, k ≠ base → (score base).Ahead (score k)
  nonneg : ∀ k, ∀ᶠ n in atTop, 0 ≤ (cost k).score n

namespace Competition

variable (C : Competition I) [DecidableEq I] {β : ℝ}

/-- Charge all competitors except the target. -/
def offset (z k : I) : Profile := if k = z then ⟨0, 0, 0⟩ else C.cost z

def adjusted (β : ℝ) (z k : I) := (C.score k).shift β (C.offset z k)

/-- The target strictly beats the original winner after the surcharge. -/
def switches (β : ℝ) (z : I) : Prop :=
  (C.score z).Ahead ((C.score C.base).shift β (C.cost z))

/-- The effective observation for common learning. This is an index
of the ambiguity class, even if the posterior itself fails to converge. -/
def observation (β : ℝ) (z : I) : I := by
  classical
  exact if C.switches β z then z else C.base

theorem schedule_nonneg (z : I) :
    ∀ᶠ n in atTop, ∀ k, 0 ≤ schedule (C.offset z) n k := by
  filter_upwards [C.nonneg z] with n hn k
  apply div_nonneg _ (Nat.cast_nonneg n)
  by_cases h : k = z
  · simp [offset, h, Profile.score]
  · simpa only [offset, ite_eq_right h] using hn

private theorem score_shift (s v : Profile) (β : ℝ) (n : ℕ) :
    (s.shift β v).score n = s.score n + β * v.score n := by
  simp only [Profile.shift, Profile.score]
  ring

omit [DecidableEq I] in
theorem switches_mono {γ : ℝ} (hβ : β ≤ γ) {z : I} (hs : C.switches β z) :
    C.switches γ z := by
  apply (Profile.gap_iff _ _).mp
  refine tendsto_atTop_mono' _ ?_ (Profile.Ahead.gap hs)
  filter_upwards [C.nonneg z] with n hn
  rw [score_shift, score_shift]
  linarith [mul_le_mul_of_nonneg_right hβ hn]

theorem target (β : ℝ) (z : I) : C.adjusted β z z = C.score z := by
  simp [adjusted, offset, Profile.shift]

theorem other (β : ℝ) {z k : I} (hk : k ≠ z) :
    C.adjusted β z k = (C.score k).shift β (C.cost z) := by
  simp [adjusted, offset, hk]

private theorem first_other (hβ : 0 < β) {z k : I} (hk : k ≠ C.base) (hk' : k ≠ z) :
    (C.adjusted β z C.base).Ahead (C.adjusted β z k) := by
  rw [other C β hk', ← Profile.gap_iff]
  refine tendsto_atTop_mono' _ ?_ (C.first k hk).gap
  filter_upwards [C.nonneg z] with n hn
  rw [score_shift]
  by_cases he : C.base = z
  · rw [← he, target]
    subst z
    linarith [mul_nonneg hβ.le hn]
  · rw [C.other β he, score_shift]
    linarith

/-- No third basin survives, including at the boundary. -/
theorem optimal_cases (hβ : 0 < β) {z k : I} (hk : Optimal (C.adjusted β z) k) :
    k = C.base ∨ k = z :=
  or_iff_not_imp_left.mpr fun h => by_contra fun h' => hk _ (C.first_other hβ h h')

/-- The default survives at the switch equality. -/
theorem base_optimal (hβ : 0 < β) {z : I} (h : ¬ C.switches β z) :
    Optimal (C.adjusted β z) C.base := by
  intro k hk
  by_cases he : k = C.base
  · subst k
    exact Profile.not_ahead_self _ hk
  by_cases hz : k = z
  · subst k
    rw [target, C.other β (Ne.symm he)] at hk
    exact h hk
  obtain ⟨n, hn, hn'⟩ := ((C.first_other hβ he hz).gap.eventually_gt_atTop 0 |>.and
    (hk.gap.eventually_gt_atTop 0)).exists
  exact lt_asymm (sub_pos.mp hn) (sub_pos.mp hn')

theorem optimal_after (hβ : 0 < β) {z k : I} (h : C.switches β z)
    (hk : Optimal (C.adjusted β z) k) : k = z := by
  rcases C.optimal_cases hβ hk with rfl | rfl
  · by_contra he
    apply hk z
    rw [target, C.other β he]
    exact h
  · rfl

theorem observation_optimal [Finite I] (hβ : 0 < β) (z : I) :
    Optimal (C.adjusted β z) (C.observation β z) := by
  unfold observation
  split
  next h =>
    let : Nonempty I := ⟨z⟩
    obtain ⟨k, hk⟩ := exists_optimal (C.adjusted β z)
    exact C.optimal_after hβ h hk ▸ hk
  next h => exact C.base_optimal hβ h

theorem observation_of_base (hβ : 0 < β) {z : I} (h : Optimal (C.adjusted β z) C.base) :
    C.observation β z = C.base := by
  unfold observation
  split
  next hs => exact (C.optimal_after hβ hs h).symm
  next => rfl

/-- Two targets are confusable precisely when they give the same
effective observation, including ties with the original winner. -/
theorem shared_optimum_iff [Finite I] (hβ : 0 < β) (z w : I) :
    (∃ k, Optimal (C.adjusted β z) k ∧ Optimal (C.adjusted β w) k) ↔
      C.observation β z = C.observation β w := by
  constructor
  · rintro ⟨k, hk, hk'⟩
    by_cases he : k = C.base
    · subst k
      exact (C.observation_of_base hβ hk).trans (C.observation_of_base hβ hk').symm
    rw [← (C.optimal_cases hβ hk).resolve_left he, ← (C.optimal_cases hβ hk').resolve_left he]
  · intro h
    exact ⟨_, C.observation_optimal hβ z, h.symm ▸ C.observation_optimal hβ w⟩

omit [DecidableEq I] in
theorem observation_eq_base {z : I} (hz : z ≠ C.base) :
    C.observation β z = C.base ↔ ¬ C.switches β z := by
  unfold observation
  split <;> simp_all

omit [DecidableEq I] in
theorem observation_refines (D : Competition I) {γ : ℝ} (hb : C.base = D.base)
    (h : ∀ z, z ≠ C.base → C.switches β z → D.switches γ z)
    {z w : I} (he : D.observation γ z = D.observation γ w) :
    C.observation β z = C.observation β w := by
  have key (v : I) (hv : D.observation γ v = D.base) : C.observation β v = C.base := by
    by_cases hv' : v = C.base
    · simp [observation, hv']
    exact (C.observation_eq_base hv').mpr fun hs =>
      (D.observation_eq_base (hb ▸ hv')).mp hv (h v hv' hs)
  by_cases hz : D.observation γ z = D.base
  · exact (key z hz).trans (key w (he.symm.trans hz)).symm
  have eq (v : I) (hv : D.observation γ v ≠ D.base) : D.observation γ v = v := by
    unfold observation at hv ⊢
    split <;> simp_all
  rw [(eq z hz).symm, he, eq w (he ▸ hz)]

section Readers

variable {J Θ R A : Type} [Fintype J] [Nonempty J] [DecidableEq J]
  (S : Finset R) (E : R → Θ → Experiment Ω J) (D : R → Competition J)
  (z : R → Θ → J)

/-- Each reader sees the basin index of one posterior draw. -/
def reports (r : R) (n : ℕ) : Channel Θ J ℝ :=
  reader (Y := fun _ => J) E (fun _ => Channel.id) r n

private theorem possible_id (e : Experiment Ω J) (k : J) :
    e.Possible Channel.id k ↔ e.active k := by
  have he (j : J) : 0 < Channel.id (R := ℝ) j k ↔ k = j := by
    rw [Channel.id, Channel.ofDet_apply, id_eq]
    split <;> simp_all
  simp only [Experiment.Possible, he, exists_eq_right']

theorem shared_iff (hβ : 0 < β)
    (h : ∀ r ∈ S, ∀ x, (E r x).active = Optimal ((D r).adjusted β (z r x)))
    (r : R) (hr : r ∈ S) (x y : Θ) :
    shared (Y := fun _ => J) E (fun _ => Channel.id) r x y ↔
      (D r).observation β (z r x) = (D r).observation β (z r y) := by
  simp only [shared, possible_id, h r hr]
  exact (D r).shared_optimum_iff hβ _ _

/-- The entire shared observable, also for infinite state spaces.
Targets can differ between readers, so paths connecting states may
use more than one reader. -/
theorem learnablePart_eq (hβ : 0 < β)
    (h : ∀ r ∈ S, ∀ x, (E r x).active = Optimal ((D r).adjusted β (z r x))) :
    learnablePart S (reports E) = part (fun r x => (D r).observation β (z r x)) S := by
  unfold reports
  rw [learnablePart_eq_components]
  exact of_views _ _ _ (shared_iff S E D z hβ h)

omit [Nonempty J] [Fintype J] [DecidableEq J] in
/-- A target survives as a distinct shared label exactly when every
reader has switched to it. All remaining labels are merged with the
common baseline. -/
def commonObservation (β : ℝ) (b k : J) : J := by
  classical
  exact if ∀ r ∈ S, (D r).switches β k then k else b

/-- **The whole jump in common information.** With a common attained
baseline and a common target label, each unswitched label is linked to
the baseline by at least one reader. Different links can use different
readers. The resulting components are precisely the fibers of the
displayed common observation, even on an infinite state space. -/
theorem common_part (hβ : 0 < β) (f : Θ → J) (hS : S.Nonempty) {b : J}
    (hb : ∀ r ∈ S, (D r).base = b) (hf : ∃ w, f w = b)
    (h : ∀ r ∈ S, ∀ x, (E r x).active = Optimal ((D r).adjusted β (f x))) :
    learnablePart S (reports E) = fun x =>
      {y | commonObservation S D β b (f x) = commonObservation S D β b (f y)} := by
  classical
  rw [learnablePart_eq S E D (fun _ => f) hβ h]
  let o (r : R) (x : Θ) := (D r).observation β (f x)
  let g := commonObservation S D β b
  have hm (r : R) (hr : r ∈ S) (x : Θ) : g (o r x) = g (f x) := by
    by_cases he : (D r).switches β (f x)
    · simp [o, observation, he]
    have h' : ¬ ∀ r ∈ S, (D r).switches β (f x) := fun hh => he (hh r hr)
    simp [g, o, observation, commonObservation, he, h', hb r hr]
  have link (x w : Θ) (hw : f w = g (f x)) : part o S x = part o S w := by
    by_cases hs : ∀ r ∈ S, (D r).switches β (f x)
    · obtain ⟨r, hr⟩ := hS
      have he : f w = f x := by simpa only [g, commonObservation, ite_eq_left hs] using hw
      exact visible o S hr (by simp [o, he])
    · have he : f w = b := by simpa [g, commonObservation, hs] using hw
      push Not at hs
      obtain ⟨r, hr, hr'⟩ := hs
      exact visible o S hr (by simp [o, observation, he, hb r hr, hr'])
  funext x
  ext y
  change Linked o S x y ↔ g (f x) = g (f y)
  constructor
  · exact constant_on_paths o S (f := fun x => g (f x)) fun r hr x y he =>
      (hm r hr x).symm.trans ((congrArg g he).trans (hm r hr y))
  · intro he
    have hw : ∃ w, f w = g (f x) := by
      unfold g commonObservation
      split
      · exact ⟨x, rfl⟩
      · exact hf
    obtain ⟨w, hw⟩ := hw
    exact (part_eq_iff o S x y).mp ((link x w hw).trans (link y w (hw.trans he)).symm)

variable [Fintype Θ] [Nonempty Θ]

/-- Exact learning criterion for *any* finite question. -/
theorem learns_label_iff [Fintype A] [Nonempty A] [DecidableEq A] (hβ : 0 < β)
    (h : ∀ r ∈ S, ∀ x, (E r x).active = Optimal ((D r).adjusted β (z r x))) (f : Θ → A) :
    Learns S (reports E) f ↔ ∀ r ∈ S, ∀ x y,
      (D r).observation β (z r x) = (D r).observation β (z r y) → f x = f y := by
  unfold reports
  rw [learns_iff_separated]
  exact forall_congr' fun r => forall_congr' fun hr => forall_congr' fun x =>
    forall_congr' fun y => imp_congr_left (shared_iff S E D z hβ h r hr x y)

/-- Every finite recoverable observable persists when each reader
keeps its default and all its previous strict switches. No comparison
between the finite-sample channels is assumed. -/
theorem learns_mono [Fintype A] [Nonempty A] [DecidableEq A] {γ : ℝ}
    (E' : R → Θ → Experiment Ω J) (D' : R → Competition J) (hβ : 0 < β) (hγ : 0 < γ)
    (h : ∀ r ∈ S, ∀ x, (E r x).active = Optimal ((D r).adjusted β (z r x)))
    (h' : ∀ r ∈ S, ∀ x, (E' r x).active = Optimal ((D' r).adjusted γ (z r x)))
    (hb : ∀ r ∈ S, (D r).base = (D' r).base)
    (hs : ∀ r ∈ S, ∀ i, i ≠ (D r).base → (D r).switches β i → (D' r).switches γ i)
    {f : Θ → A} (hf : Learns S (reports E) f) : Learns S (reports E') f := by
  rw [learns_label_iff S E D z hβ h] at hf
  rw [learns_label_iff S E' D' z hγ h']
  exact fun r hr x y he => hf r hr x y
    ((D r).observation_refines (D' r) (hb r hr) (hs r hr) he)

/-- When every reader targets the same label, and each baseline is
attained, the label emerges exactly when every other attained target
strictly beats the corresponding baseline. -/
theorem learns_target_iff (hβ : 0 < β) (f : Θ → J)
    (h : ∀ r ∈ S, ∀ x, (E r x).active = Optimal ((D r).adjusted β (f x)))
    (hb : ∀ r ∈ S, ∃ x, f x = (D r).base) :
    Learns S (reports E) f ↔
      ∀ r ∈ S, ∀ x, f x ≠ (D r).base → (D r).switches β (f x) := by
  rw [learns_label_iff S E D (fun _ => f) hβ h]
  constructor
  · intro hl r hr x hx
    obtain ⟨y, hy⟩ := hb r hr
    by_contra hs
    apply hx
    refine (hl r hr x y ?_).trans hy
    rw [((D r).observation_eq_base hx).mpr hs, hy]
    simp [observation]
  · intro hs r hr x y he
    have hu (w) : (D r).observation β (f w) = f w := by
      unfold observation
      split
      · rfl
      next hw => exact by_contra fun hne => hw (hs r hr w (Ne.symm hne))
    exact (hu x).symm.trans (he.trans (hu y))

end Readers

end Competition

end Rati.SLT.Phase

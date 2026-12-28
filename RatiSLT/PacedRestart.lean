/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PacedTrial
import RatiSLT.OffsetSupport

/-! # Local path support in a second predictable clock

With probability one, changing between clocks with eventually
comparable increments preserves support after recurrent triggers.
The two clocks can both depend on all earlier observations.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning MeasureTheory Filter Set BinaryEvidence Trials Tube Real
open scoped Topology

variable {Ω : Type*} {X : ℕ → Ω → Bool} {H : ProbePlan} {ω : Ω}
  {n i j k : ℕ} {C B : ℝ} {E : Events}
variable {K L ε a : ℝ} {f : ℝ → ℝ} {G J : ProbePlan}
variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem Follows.ae_paced (hx : Follows P H 0 X) (G : ProbePlan) (E : Events)
    (hc : 0 ≤ C) (hf : Curve K f) (hl : 0 ≤ L) (ha : 1 ≤ a) :
    ∀ᵐ ω ∂P, ∃ᶠ j in atTop, ∀ n, 0 < H.pacedTrial G E C f K L a j n (history X n ω) := by
  refine potential_recurrence (D := H.law 0) hx (H.coherent 0) H.fairTree
    (H.paced_separate G E C f K hl a) (L := fun _ => exp (penalty (K * L) * a ^ 2 *
      (C + 1)) + 1) ?_ (fun _ => le_add_of_nonneg_left (exp_pos _).le)
      (by rw [summable_const_iff]; exact ne_of_gt (by positivity))
  filter_upwards with j
  refine ⟨H.paced_potential G E C hf hl ha j, fun b => ?_, fun n b =>
    (H.paced_bound G E hc f K L a j b).trans_lt (lt_add_one _)⟩
  simp [pacedTrial, pacedValue, info, residual, strength, score, hf.zero, bump_zero]

theorem Follows.ae_paced_restart (hx : Follows P H 0 X) (G : ProbePlan) (E : Events)
    (hc : 0 ≤ C) (hf : Curve K f) (hl : 0 ≤ L) (ha : 1 ≤ a) :
    ∀ᵐ ω ∂P, H.Growing X ω → H.smallSteps X ω → (∃ᶠ n in atTop, triggered E X ω n) →
      (∀ᶠ n in atTop, G.pick n (history X n ω) ^ 2 ≤ L * H.pick n (history X n ω) ^ 2) →
      ∃ᶠ i in atTop, triggered E X ω i ∧ ∀ n ≥ i, H.timePath X n ω ≤ H.timePath X i ω + C →
        |H.scorePath 0 X n ω - H.scorePath 0 X i ω -
          f (G.timePath X n ω - G.timePath X i ω)| < 1 / a := by
  filter_upwards [hx.ae_paced G E hc hf hl ha] with ω hh ht hd hr hg
  unfold smallSteps at hd
  have hu := hd.const_mul ((2 * (K * L) + 4) * a)
  rw [mul_zero] at hu
  obtain ⟨k, hk⟩ := eventually_atTop.mp (((hd.eventually (ge_mem_nhds zero_lt_one)).and
    (hu.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))).and hg)
  have hs := (H.scheduled E C X ω).frequent ht hr hh
  refine (hs.and_eventually (eventually_ge_atTop k)).mono fun i hi => ?_
  obtain ⟨⟨j, hs', hj⟩, hik⟩ := hi
  exact ⟨hs'.1, fun _ hn hn' => paced_path hc hl (zero_lt_one.trans_le ha) hs'
    (fun m hm => (hk m (hik.trans hm)).1) (fun m hm => (hk m (hik.trans hm)).2) hj hn hn'⟩

theorem Follows.ae_paced_trace (hx : Follows P H 0 X) (G : ProbePlan) (E : Events)
    (hf : Curve K f) (ha : 1 ≤ a) (C : ℝ) :
    ∀ᵐ ω ∂P, H.Growing X ω → H.smallSteps X ω → (∃ᶠ n in atTop, triggered E X ω n) →
      ClockBound (fun n => G.timePath X n ω) (fun n => H.timePath X n ω) →
      ClockBound (fun n => H.timePath X n ω) (fun n => G.timePath X n ω) →
      Trace (fun n => H.scorePath 0 X n ω) (fun n => G.timePath X n ω)
        (triggered E X ω) C f (1 / a) := by
  have he := ae_all_iff.mpr fun m : ℕ => ae_all_iff.mpr fun l : ℕ =>
    hx.ae_paced_restart G E (Nat.cast_nonneg m) hf (Nat.cast_nonneg l) ha
  filter_upwards [he] with ω hh ht hs hr hu hv
  obtain ⟨l, hl⟩ := hu.nat (H.time_mono X ω)
  obtain ⟨m, hm⟩ := hv.windows C
  simp only [time_succ, add_sub_cancel_left] at hl
  refine ((hh m l ht hs hr hl).and_eventually hm).mono fun i hi =>
    ⟨hi.1.1, fun n hn he => hi.1.2 n hn (hi.2 n hn he)⟩

theorem Follows.ae_paced_tracks (hx : Follows P H 0 X) (G : ProbePlan) (E : Events) :
    ∀ᵐ ω ∂P, H.Growing X ω → H.smallSteps X ω → (∃ᶠ n in atTop, triggered E X ω n) →
      ClockBound (fun n => G.timePath X n ω) (fun n => H.timePath X n ω) →
      ClockBound (fun n => H.timePath X n ω) (fun n => G.timePath X n ω) →
      Tracks (fun n => H.scorePath 0 X n ω) (fun n => G.timePath X n ω) (triggered E X ω) := by
  obtain ⟨A, _, hc, ha⟩ := Tube.tests
  have hall := ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ae_all_iff.mpr fun m : ℕ =>
    ae_all_iff.mpr fun k : ℕ => hx.ae_paced_trace G E ((hc i j).stretch m)
      (le_add_of_nonneg_left (Nat.cast_nonneg (α := ℝ) k)) (m + 1 : ℝ)
  filter_upwards [hall] with ω hh ht hd hr hu hv
  exact tracks_of_tests (G.time_mono X ω) ha fun i j m k => hh i j m k ht hd hr hu hv

theorem Follows.ae_paced_support (hx : Follows P H 0 X) (G : ProbePlan) (D : Weight) :
    ∀ᵐ ω ∂P,
      let d := fun i => D i (history X i ω)
      let Y := fun i => H.scorePath 0 X i ω - d i
      let T := fun i => H.timePath X i ω
      let U := fun i => G.timePath X i ω
      H.Growing X ω → H.smallSteps X ω → ClockBound U T → ClockBound T U →
      SlowDrift d T → (∀ b : ℝ, ∀ ε > (0 : ℝ), ∃ᶠ i in atTop, |Y i - b| < ε) →
      LocalSupport Y U := by
  let E (q : ℚ) (m : ℕ) : Events := fun n b =>
    |H.residual 0 n b - D n b - q| < 1 / (m + 1 : ℝ)
  have he := ae_all_iff.mpr fun q => ae_all_iff.mpr fun m => hx.ae_paced_tracks G (E q m)
  filter_upwards [he] with ω hh
  dsimp only
  intro ht hs hu hv hd hr
  exact support_of_tracks (hd.change hv) fun q m => hh q m ht hs (hr q _ (by positivity)) hu hv

theorem Follows.ae_paced_offset (hx : Follows P H 0 X) (hb : H.Bounded) (G : ProbePlan)
    (a : ℝ) :
    ∀ᵐ ω ∂P, H.Growing X ω → H.smallSteps X ω →
      ClockBound (fun n => G.timePath X n ω) (fun n => H.timePath X n ω) →
      ClockBound (fun n => H.timePath X n ω) (fun n => G.timePath X n ω) →
      LocalSupport (H.offset X ω a) (fun i => G.timePath X i ω) := by
  filter_upwards [hx.ae_supported hb, hx.ae_paced_support G
    (fun n b => a * √(H.clock n b))] with ω hh he ht hs hu hv
  exact he ht hs hu hv (slow_root (hh ht).clock a) (fun b _ hp => (hh ht).offset_returns hs a b hp)

end Rati.SLT.DiscountProbe.ProbePlan

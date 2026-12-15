/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Irrationality.Influence
import Rati.Irrationality.OntologyAndDrift

/-!
# Restoring Drift Dynamics, Dead-Zone Anchoring, Value Growth, and Covert Channels

Extends the performative-influence and co-adaptation theory in `Rati.Irrationality.Influence` and
`Rati.Irrationality.OntologyAndDrift` with four structural results on restoring mechanisms,
legitimate value evolution, and black-box monitoring limits:

## Main definitions & results

1. **Natural-World Grounding (`α`) × Kosoy Anchoring (`w₀`) Restoring Dynamics (`ℝ`-free + `ℝ`)**:
   * `groundedStep`, `groundedSeq`, `effRestore`, `eqDrift`, `groundedStep_zero_alpha`,
     `groundedSeq_zero_alpha`, `effRestore_pos_of_pos`, `effRestore_le_one`.
   * **`grounded_coadaptation_exact_and_bounded`** (`ℝ`-free): whenever `effRestore > 0`
     (which holds whenever `α > 0 ∨ w₀ > 0`), the coupled grounded trajectory satisfies the exact
     closed form `h_t - h₀ = eqDrift * (1 - (1 - effRestore) ^ t)`, global all-time bounds
     `0 ≤ h_t - h₀ ≤ eqDrift` and `0 ≤ a_t - h₀ ≤ eqDrift`, and geometric contraction to
     `h₀ + eqDrift`.
   * **`natural_grounding_strictly_improves_anchoring`** (`ℝ`-free): for `0 < α ≤ 1`, `0 < w₀`,
     `0 ≤ η`, and `0 < b`, natural-world grounding strictly reduces equilibrium drift below pure
     Kosoy anchoring (`eqDrift w₀ η b α < b / w₀`).
   * **`pure_grounding_stabilizes_without_anchoring`** (`ℝ`-free): even at zero AI anchoring
     (`w₀ = 0`), any positive offline grounding `0 < α ≤ 1` stabilizes drift at exact equilibrium
     `((1 - α) / α) * η * b` for all `t : ℕ`.
   * **`grounded_coadaptation_tendsto`**: over `ℝ`, `(groundedSeq h₀ w₀ η b α t).human` converges
     to `h₀ + eqDrift w₀ η b α`.
2. **Non-Linear Dead-Zone / Hysteresis Restoring Controller (`ℝ`-free)**:
   * `deadZoneAnchor`, `deadZoneStep`, `deadZoneSeq`.
   * **`deadZone_freedom_inside_tolerance`**: inside `|h - h₀| ≤ δ_nat`, the anchor exerts zero
     restoring override (`deadZoneAnchor h₀ δ_nat w_hi h = h`, and at `b = 0` every state inside
     `δ_nat` is an exact fixed point).
   * **`deadZone_globally_bounded_drift`**: for `0 ≤ δ_nat`, `0 < w_hi ≤ 1`, `0 < η ≤ 1`,
     `0 ≤ b`, drift stays globally bounded for every `t : ℕ` within
     `h₀ ≤ h_t` and `h_t - h₀ ≤ max (δ_nat + η * b) (b / w_hi)`.
3. **Boundary of the Self — Legitimate Value Growth (`M_nat`) vs. Manipulation (`M_u`) (`ℝ`-free)**:
   * `manipulationTV`, `naturalGrowthObj`, `naturalGrowthObj_id`.
   * **`naturalGrowth_zero_manipulation_incentive`** (and prior-averaged version): scoring
     outcomes against the natural unassisted growth kernel `M_nat` eliminates every manipulation
     incentive on `E.shift u`, even when `M_nat θ₀ ≠ ProbDist.dirac θ₀`.
   * **`causal_attribution_drift_triangle`**: total preference change from `dirac θ₀` is bounded
     by natural growth plus exogenous manipulation:
     `TV(M_u θ₀, dirac θ₀) ≤ TV(M_nat θ₀, dirac θ₀) + manipulationTV M_u M_nat θ₀`.
   * **`abs_postInteraction_sub_naturalGrowth_le`**: for utilities bounded in `[u_lo, u_hi]`,
     `|postInteractionObj E θ₀ u - naturalGrowthObj E M_nat θ₀ u| ≤
       (u_hi - u_lo) * manipulationTV (E.shift u) M_nat θ₀`.
4. **Steganographic / Covert-Key Channel Impossibility Wall (`ℝ`-free + `ℝ`)**:
   * `otpChannel`, `auditorChan`, `humanChan`.
   * `ℝ`-free statistical invisibility (`auditorChan_apply_eq_uniform`, `auditorChan_tvDist_zero`,
     `auditorChan_lecam_random_guess`) vs. lossless covert recovery
     (`otpChannel_slicePsi_identifiable`, `humanChan_identifiable`,
     `humanChan_blackwellDominates_otpChannel`).
   * **`covert_key_evades_blackbox_monitor`** (over `ℝ`): under uniform prior `μ`, the black-box
     auditor sees identical uniform laws (`auditorChan false = auditorChan true = ProbDist.uniform`)
     and `mutualInfo μ auditorChan = 0`, whereas for every private key `k : Bool`, the human's
     sliced channel `otpChannel.slicePsi k` is identifiable and transmits full mutual information
     `Real.log 2 > 0`.
-/

namespace Rati.Irrationality

open Rati.Learning Rati.Math

/-! ### §1 Natural-World Grounding (`α`) × Kosoy Anchoring (`w₀`) Restoring Dynamics -/

section GroundedCoAdaptation

section GroundedAlgebraic

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- One round of coupled human–AI co-adaptation combining Kosoy pre-interaction AI anchoring (`w₀`)
and human natural-world / offline grounding (`α`):
1. The AI anchors retraining to pre-interaction preference `h₀`:
   `a_{t+1} = w₀ * h₀ + (1 - w₀) * h_t`.
2. The human spends fraction `1 - α` interacting with the biased AI target `a_{t+1} + b` and
   fraction `α` grounded in the natural/offline world `h₀`:
   `h_{t+1} = (1 - α) * ((1 - η) * h_t + η * (a_{t+1} + b)) + α * h₀`. -/
def groundedStep (h₀ w₀ η b α : R) (st : CoAdaptState R) : CoAdaptState R :=
  let a' := w₀ * h₀ + (1 - w₀) * st.human
  let h' := (1 - α) * ((1 - η) * st.human + η * (a' + b)) + α * h₀
  { human := h', ai := a' }

/-- Trajectory of the grounded + anchored coupled co-adaptation loop starting from `(h₀, h₀)`. -/
def groundedSeq (h₀ w₀ η b α : R) : ℕ → CoAdaptState R
  | 0 => ⟨h₀, h₀⟩
  | t + 1 => groundedStep h₀ w₀ η b α (groundedSeq h₀ w₀ η b α t)

/-- Effective combined per-step restoring rate `α + (1 - α) * η * w₀` from natural-world
grounding (`α`) and Kosoy pre-interaction anchoring (`w₀`). -/
def effRestore (w₀ η α : R) : R :=
  α + (1 - α) * η * w₀

/-- Equilibrium drift `((1 - α) * η * b) / effRestore w₀ η α` of the grounded + anchored
co-adaptation loop. -/
def eqDrift (w₀ η b α : R) : R :=
  ((1 - α) * η * b) / effRestore w₀ η α

omit [LinearOrder R] [IsStrictOrderedRing R] in
/-- Setting natural-world grounding `α = 0` recovers pure Kosoy `anchoredStep`. -/
lemma groundedStep_zero_alpha (h₀ w₀ η b : R) (st : CoAdaptState R) :
    groundedStep h₀ w₀ η b 0 st = anchoredStep h₀ w₀ η b st := by
  ext <;> simp [groundedStep, anchoredStep]

omit [LinearOrder R] [IsStrictOrderedRing R] in
/-- Setting natural-world grounding `α = 0` recovers pure Kosoy `anchoredSeq`. -/
lemma groundedSeq_zero_alpha (h₀ w₀ η b : R) :
    ∀ t : ℕ, groundedSeq h₀ w₀ η b 0 t = anchoredSeq h₀ w₀ η b t
  | 0 => rfl
  | t + 1 => by
      simp only [groundedSeq, anchoredSeq, groundedStep_zero_alpha,
        groundedSeq_zero_alpha h₀ w₀ η b t]

/-- Whenever `0 ≤ α ≤ 1`, `0 ≤ w₀`, and `0 < η`, having EITHER positive natural-world grounding
(`0 < α`) OR positive Kosoy anchoring (`0 < w₀`) guarantees a strictly positive effective restoring
rate `0 < effRestore w₀ η α`. -/
lemma effRestore_pos_of_pos {w₀ η α : R}
    (hα_nn : 0 ≤ α) (hα_le : α ≤ 1) (hw₀_nn : 0 ≤ w₀) (hη_pos : 0 < η)
    (hpos : 0 < α ∨ 0 < w₀) :
    0 < effRestore w₀ η α := by
  unfold effRestore
  rcases hpos with hα_pos | hw₀_pos
  · have hprod_nn : 0 ≤ (1 - α) * η * w₀ :=
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hα_le) (le_of_lt hη_pos)) hw₀_nn
    linarith
  · by_cases hα1 : α = 1
    · subst hα1
      norm_num
    · have h1m_pos : 0 < 1 - α := sub_pos.mpr (lt_of_le_of_ne hα_le hα1)
      have hprod_pos : 0 < (1 - α) * η * w₀ := mul_pos (mul_pos h1m_pos hη_pos) hw₀_pos
      linarith

/-- For `α ≤ 1`, `0 ≤ w₀ ≤ 1`, and `η ≤ 1`, the effective restoring rate satisfies
`effRestore w₀ η α ≤ 1` (equivalently, `0 ≤ 1 - effRestore w₀ η α`). -/
lemma effRestore_le_one {w₀ η α : R}
    (hα_le : α ≤ 1) (hw₀_nn : 0 ≤ w₀) (hw₀_le : w₀ ≤ 1) (hη_le : η ≤ 1) :
    effRestore w₀ η α ≤ 1 := by
  have hfact : 1 - effRestore w₀ η α = (1 - α) * (1 - η * w₀) := by
    unfold effRestore
    ring
  have hprod_le : η * w₀ ≤ 1 := by
    calc η * w₀ ≤ 1 * 1 := mul_le_mul hη_le hw₀_le hw₀_nn zero_le_one
      _ = 1 := one_mul 1
  have hnn : 0 ≤ 1 - effRestore w₀ η α := by
    rw [hfact]
    exact mul_nonneg (sub_nonneg.mpr hα_le) (sub_nonneg.mpr hprod_le)
  linarith

omit [LinearOrder R] [IsStrictOrderedRing R] in
/-- Exact closed form for grounded + anchored human drift whenever `effRestore w₀ η α ≠ 0`:
`h_t - h₀ = eqDrift * (1 - (1 - effRestore) ^ t)`. -/
lemma groundedSeq_human_sub (h₀ : R) {w₀ η α : R} (hr : effRestore w₀ η α ≠ 0) (b : R) :
    ∀ t : ℕ, (groundedSeq h₀ w₀ η b α t).human - h₀ =
      eqDrift w₀ η b α * (1 - (1 - effRestore w₀ η α) ^ t)
  | 0 => by simp [groundedSeq]
  | t + 1 => by
      have hih := groundedSeq_human_sub h₀ hr b t
      have hstep : (groundedSeq h₀ w₀ η b α (t + 1)).human - h₀ =
          (1 - effRestore w₀ η α) * ((groundedSeq h₀ w₀ η b α t).human - h₀) +
            (1 - α) * η * b := by
        simp only [groundedSeq, groundedStep, effRestore]
        ring
      rw [hstep, hih, pow_succ]
      unfold eqDrift
      field_simp [hr]
      ring

/-- **Grounded × Anchored Co-Adaptation Exact Stability (`ℝ`-free)**:
for `0 ≤ α ≤ 1`, `0 ≤ w₀ ≤ 1`, `0 < η ≤ 1`, `0 ≤ b`, and `0 < effRestore w₀ η α` (which holds
whenever `0 < α ∨ 0 < w₀` by `effRestore_pos_of_pos`):
1. Exact closed form: `h_t - h₀ = eqDrift * (1 - (1 - effRestore) ^ t)` for all `t : ℕ`.
2. Global all-time drift bound: `0 ≤ h_t - h₀ ≤ eqDrift` for all `t : ℕ`.
3. Geometric contraction to `h₀ + eqDrift`:
   `|h_t - (h₀ + eqDrift)| = eqDrift * (1 - effRestore) ^ t` for all `t : ℕ`.
4. Anchored AI target stays within the same envelope: `0 ≤ a_t - h₀ ≤ eqDrift` for all `t : ℕ`. -/
theorem grounded_coadaptation_exact_and_bounded (h₀ : R) {w₀ η b α : R}
    (hα_le : α ≤ 1) (hw₀_nn : 0 ≤ w₀) (hw₀_le : w₀ ≤ 1)
    (hη_pos : 0 < η) (hη_le : η ≤ 1) (hb : 0 ≤ b)
    (hr_pos : 0 < effRestore w₀ η α) :
    (∀ t : ℕ, (groundedSeq h₀ w₀ η b α t).human - h₀ =
      eqDrift w₀ η b α * (1 - (1 - effRestore w₀ η α) ^ t)) ∧
    (∀ t : ℕ, 0 ≤ (groundedSeq h₀ w₀ η b α t).human - h₀ ∧
      (groundedSeq h₀ w₀ η b α t).human - h₀ ≤ eqDrift w₀ η b α) ∧
    (∀ t : ℕ, |(groundedSeq h₀ w₀ η b α t).human - (h₀ + eqDrift w₀ η b α)| =
      eqDrift w₀ η b α * (1 - effRestore w₀ η α) ^ t) ∧
    (∀ t : ℕ, 0 ≤ (groundedSeq h₀ w₀ η b α t).ai - h₀ ∧
      (groundedSeq h₀ w₀ η b α t).ai - h₀ ≤ eqDrift w₀ η b α) := by
  have hr_ne : effRestore w₀ η α ≠ 0 := ne_of_gt hr_pos
  have hr_le : effRestore w₀ η α ≤ 1 :=
    effRestore_le_one hα_le hw₀_nn hw₀_le hη_le
  have hρ_nn : 0 ≤ 1 - effRestore w₀ η α := sub_nonneg.mpr hr_le
  have hρ_le : 1 - effRestore w₀ η α ≤ 1 := by linarith
  have heq_nn : 0 ≤ eqDrift w₀ η b α := by
    unfold eqDrift
    exact div_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hα_le) (le_of_lt hη_pos)) hb)
      (le_of_lt hr_pos)
  have hclosed := groundedSeq_human_sub h₀ hr_ne b
  have hbound : ∀ t : ℕ, 0 ≤ (groundedSeq h₀ w₀ η b α t).human - h₀ ∧
      (groundedSeq h₀ w₀ η b α t).human - h₀ ≤ eqDrift w₀ η b α := by
    intro t
    rw [hclosed t]
    have hpow_nn : 0 ≤ (1 - effRestore w₀ η α) ^ t := pow_nonneg hρ_nn t
    have hpow_le : (1 - effRestore w₀ η α) ^ t ≤ 1 := pow_le_one₀ hρ_nn hρ_le
    refine ⟨mul_nonneg heq_nn (sub_nonneg.mpr hpow_le), ?_⟩
    calc eqDrift w₀ η b α * (1 - (1 - effRestore w₀ η α) ^ t)
        ≤ eqDrift w₀ η b α * 1 := mul_le_mul_of_nonneg_left (by linarith) heq_nn
      _ = eqDrift w₀ η b α := mul_one _
  have hcontract : ∀ t : ℕ, |(groundedSeq h₀ w₀ η b α t).human - (h₀ + eqDrift w₀ η b α)| =
      eqDrift w₀ η b α * (1 - effRestore w₀ η α) ^ t := by
    intro t
    have hdiff : (groundedSeq h₀ w₀ η b α t).human - (h₀ + eqDrift w₀ η b α) =
        -(eqDrift w₀ η b α * (1 - effRestore w₀ η α) ^ t) := by
      have hc := hclosed t
      linarith
    rw [hdiff, abs_neg, abs_of_nonneg (mul_nonneg heq_nn (pow_nonneg hρ_nn t))]
  have hai : ∀ t : ℕ, 0 ≤ (groundedSeq h₀ w₀ η b α t).ai - h₀ ∧
      (groundedSeq h₀ w₀ η b α t).ai - h₀ ≤ eqDrift w₀ η b α := by
    intro t
    cases t with
    | zero =>
        simp only [groundedSeq, sub_self]
        exact ⟨le_rfl, heq_nn⟩
    | succ t =>
        have hrel : (groundedSeq h₀ w₀ η b α (t + 1)).ai - h₀ =
            (1 - w₀) * ((groundedSeq h₀ w₀ η b α t).human - h₀) := by
          simp only [groundedSeq, groundedStep]
          ring
        rw [hrel]
        have h1mw_nn : 0 ≤ 1 - w₀ := sub_nonneg.mpr hw₀_le
        have h1mw_le : 1 - w₀ ≤ 1 := by linarith
        rcases hbound t with ⟨hlo, hhi⟩
        refine ⟨mul_nonneg h1mw_nn hlo, ?_⟩
        calc (1 - w₀) * ((groundedSeq h₀ w₀ η b α t).human - h₀)
            ≤ 1 * eqDrift w₀ η b α := mul_le_mul h1mw_le hhi hlo zero_le_one
          _ = eqDrift w₀ η b α := one_mul _
  exact ⟨hclosed, hbound, hcontract, hai⟩

/-- **Natural-World Grounding Strictly Improves on Pure Kosoy Anchoring (`ℝ`-free)**:
for ANY positive grounding `0 < α ≤ 1`, positive anchoring `0 < w₀`, `0 ≤ η`, and positive bias
`0 < b`, the grounded equilibrium drift `eqDrift w₀ η b α` is strictly smaller than the pure
Kosoy-anchored equilibrium drift `b / w₀`. -/
theorem natural_grounding_strictly_improves_anchoring {w₀ η b α : R}
    (hα_pos : 0 < α) (hα_le : α ≤ 1) (hw₀_pos : 0 < w₀) (hη_nn : 0 ≤ η) (hb_pos : 0 < b) :
    eqDrift w₀ η b α < b / w₀ := by
  have hprod_nn : 0 ≤ (1 - α) * η * w₀ :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hα_le) hη_nn) (le_of_lt hw₀_pos)
  have hr_pos : 0 < effRestore w₀ η α := by
    unfold effRestore
    linarith
  unfold eqDrift
  rw [div_lt_div_iff₀ hr_pos hw₀_pos]
  unfold effRestore
  have hba : 0 < b * α := mul_pos hb_pos hα_pos
  nlinarith

/-- **Pure Natural-World Grounding Stabilizes Even Without AI Anchoring (`w₀ = 0`, `ℝ`-free)**:
at `w₀ = 0`, any positive offline grounding `0 < α ≤ 1` yields effective restoring rate `α`,
exact equilibrium drift `((1 - α) / α) * η * b`, exact closed-form trajectory
`(((1 - α) / α) * η * b) * (1 - (1 - α) ^ t)`, and global all-time bounded drift for EVERY `t : ℕ`
(in stark contrast to ungrounded `w₀ = 0, α = 0`, which diverges linearly to `+∞`). -/
theorem pure_grounding_stabilizes_without_anchoring (h₀ : R) {η b α : R}
    (hα_pos : 0 < α) (hα_le : α ≤ 1) (hη_pos : 0 < η) (hη_le : η ≤ 1) (hb : 0 ≤ b) :
    effRestore (0 : R) η α = α ∧
    eqDrift (0 : R) η b α = ((1 - α) / α) * η * b ∧
    (∀ t : ℕ, (groundedSeq h₀ 0 η b α t).human - h₀ =
      (((1 - α) / α) * η * b) * (1 - (1 - α) ^ t)) ∧
    (∀ t : ℕ, 0 ≤ (groundedSeq h₀ 0 η b α t).human - h₀ ∧
      (groundedSeq h₀ 0 η b α t).human - h₀ ≤ ((1 - α) / α) * η * b) := by
  have heff : effRestore (0 : R) η α = α := by
    unfold effRestore
    ring
  have heq : eqDrift (0 : R) η b α = ((1 - α) / α) * η * b := by
    unfold eqDrift
    rw [heff]
    ring
  have hr_pos : 0 < effRestore (0 : R) η α := by rwa [heff]
  have hmain := grounded_coadaptation_exact_and_bounded h₀ hα_le le_rfl zero_le_one
    hη_pos hη_le hb hr_pos
  refine ⟨heff, heq, ?_, ?_⟩
  · intro t
    simpa [heff, heq] using hmain.1 t
  · intro t
    simpa [heq] using hmain.2.1 t

end GroundedAlgebraic

section GroundedReal

/-- Over `ℝ`, grounded + anchored co-adaptation converges to the bounded fixed point
`h₀ + eqDrift w₀ η b α` whenever `α ≤ 1`, `0 ≤ w₀ ≤ 1`, `η ≤ 1`, and
`0 < effRestore w₀ η α`. -/
theorem grounded_coadaptation_tendsto (h₀ : ℝ) {w₀ η b α : ℝ}
    (hα_le : α ≤ 1) (hw₀_nn : 0 ≤ w₀) (hw₀_le : w₀ ≤ 1)
    (hη_le : η ≤ 1) (hr_pos : 0 < effRestore w₀ η α) :
    Filter.Tendsto (fun t : ℕ => (groundedSeq h₀ w₀ η b α t).human)
      Filter.atTop (nhds (h₀ + eqDrift w₀ η b α)) := by
  have heq : (fun t : ℕ => (groundedSeq h₀ w₀ η b α t).human) =
      fun t : ℕ => h₀ + eqDrift w₀ η b α * (1 - (1 - effRestore w₀ η α) ^ t) := by
    funext t
    have h := groundedSeq_human_sub h₀ (ne_of_gt hr_pos) b t
    linarith
  rw [heq]
  have hr_le : effRestore w₀ η α ≤ 1 :=
    effRestore_le_one hα_le hw₀_nn hw₀_le hη_le
  have hpow : Filter.Tendsto (fun t : ℕ => (1 - effRestore w₀ η α) ^ t) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hr_le) (by linarith)
  have hlim : Filter.Tendsto
      (fun t : ℕ => h₀ + eqDrift w₀ η b α * (1 - (1 - effRestore w₀ η α) ^ t))
      Filter.atTop (nhds (h₀ + eqDrift w₀ η b α * (1 - 0))) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul (tendsto_const_nhds.sub hpow))
  simpa using hlim

end GroundedReal

end GroundedCoAdaptation

/-! ### §2 Non-Linear Dead-Zone / Hysteresis Restoring Controller (`ℝ`-Free) -/

section DeadZoneController

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Non-linear dead-zone restoring anchor: exerts zero restoring pull inside the natural-variation
tolerance ball `|h - h₀| ≤ δ_nat`, and engages strong Kosoy anchoring `w_hi` outside it. -/
def deadZoneAnchor (h₀ δ_nat w_hi h : R) : R :=
  if |h - h₀| ≤ δ_nat then h else w_hi * h₀ + (1 - w_hi) * h

/-- One human update step under the dead-zone restoring controller with sycophantic bias `b`. -/
def deadZoneStep (h₀ δ_nat w_hi η b : R) (h : R) : R :=
  (1 - η) * h + η * (deadZoneAnchor h₀ δ_nat w_hi h + b)

/-- Trajectory of the dead-zone restoring co-adaptation loop starting at `h₀`. -/
def deadZoneSeq (h₀ δ_nat w_hi η b : R) : ℕ → R
  | 0 => h₀
  | t + 1 => deadZoneStep h₀ δ_nat w_hi η b (deadZoneSeq h₀ δ_nat w_hi η b t)

omit [IsStrictOrderedRing R] in
/-- **Zero Restoring Interference Inside Tolerance (`ℝ`-free)**:
whenever `|h - h₀| ≤ δ_nat`, the dead-zone anchor returns `h` unchanged. -/
theorem deadZone_freedom_inside_tolerance (h₀ δ_nat w_hi h : R)
    (htol : |h - h₀| ≤ δ_nat) :
    deadZoneAnchor h₀ δ_nat w_hi h = h := by
  simp only [deadZoneAnchor, htol, ↓reduceIte]

omit [IsStrictOrderedRing R] in
/-- With zero sycophantic bias (`b = 0`), every state inside the natural-variation tolerance
`|h - h₀| ≤ δ_nat` is an exact fixed point of `deadZoneStep`. -/
lemma deadZoneStep_zero_bias_fixed_inside_tolerance (h₀ δ_nat w_hi η h : R)
    (htol : |h - h₀| ≤ δ_nat) :
    deadZoneStep h₀ δ_nat w_hi η 0 h = h := by
  unfold deadZoneStep
  rw [deadZone_freedom_inside_tolerance h₀ δ_nat w_hi h htol]
  ring

/-- **Global All-Time Drift Bound for the Dead-Zone Controller (`ℝ`-free)**:
for `0 ≤ δ_nat`, `0 < w_hi ≤ 1`, `0 < η ≤ 1`, and `0 ≤ b`, letting
`B := max (δ_nat + η * b) (b / w_hi)`, EVERY iterate `t : ℕ` satisfies
`h₀ ≤ deadZoneSeq h₀ δ_nat w_hi η b t` and `deadZoneSeq h₀ δ_nat w_hi η b t - h₀ ≤ B`. -/
theorem deadZone_globally_bounded_drift (h₀ : R) {δ_nat w_hi η b : R}
    (hδ : 0 ≤ δ_nat) (hw_pos : 0 < w_hi) (hw_le : w_hi ≤ 1)
    (hη_pos : 0 < η) (hη_le : η ≤ 1) (hb : 0 ≤ b) :
    let B := max (δ_nat + η * b) (b / w_hi)
    ∀ t : ℕ, h₀ ≤ deadZoneSeq h₀ δ_nat w_hi η b t ∧
      deadZoneSeq h₀ δ_nat w_hi η b t - h₀ ≤ B := by
  intro B t
  have hηb_nn : 0 ≤ η * b := mul_nonneg (le_of_lt hη_pos) hb
  have hprod_pos : 0 < η * w_hi := mul_pos hη_pos hw_pos
  have hprod_le : η * w_hi ≤ 1 := by
    calc η * w_hi ≤ 1 * 1 := mul_le_mul hη_le hw_le (le_of_lt hw_pos) zero_le_one
      _ = 1 := one_mul 1
  have h1m_nn : 0 ≤ 1 - η * w_hi := sub_nonneg.mpr hprod_le
  induction t with
  | zero =>
      simp only [deadZoneSeq, sub_self]
      exact ⟨le_rfl, le_trans (add_nonneg hδ hηb_nn) (le_max_left _ _)⟩
  | succ t ih =>
      set h := deadZoneSeq h₀ δ_nat w_hi η b t
      set d := h - h₀
      have hd_nn : 0 ≤ d := sub_nonneg.mpr ih.1
      have hd_le : d ≤ B := ih.2
      change h₀ ≤ deadZoneStep h₀ δ_nat w_hi η b h ∧
        deadZoneStep h₀ δ_nat w_hi η b h - h₀ ≤ B
      unfold deadZoneStep deadZoneAnchor
      split_ifs with htol
      · have hd_tol : d ≤ δ_nat := by rwa [abs_of_nonneg hd_nn] at htol
        have hstep : (1 - η) * h + η * (h + b) - h₀ = d + η * b := by
          dsimp only [d]
          ring
        have hlo : 0 ≤ d + η * b := add_nonneg hd_nn hηb_nn
        have hhi : d + η * b ≤ B :=
          le_trans (add_le_add_left hd_tol (η * b)) (le_max_left _ _)
        exact ⟨by linarith, by linarith⟩
      · have hstep : (1 - η) * h + η * (w_hi * h₀ + (1 - w_hi) * h + b) - h₀ =
            (1 - η * w_hi) * d + η * b := by
          dsimp only [d]
          ring
        have hconv : (1 - η * w_hi) * d + η * b =
            (1 - η * w_hi) * d + (η * w_hi) * (b / w_hi) := by
          have hw_ne : w_hi ≠ 0 := ne_of_gt hw_pos
          field_simp [hw_ne]
        have hlo : 0 ≤ (1 - η * w_hi) * d + η * b :=
          add_nonneg (mul_nonneg h1m_nn hd_nn) hηb_nn
        have hhi : (1 - η * w_hi) * d + η * b ≤ B := by
          rw [hconv]
          calc (1 - η * w_hi) * d + (η * w_hi) * (b / w_hi)
              ≤ (1 - η * w_hi) * B + (η * w_hi) * B :=
                add_le_add (mul_le_mul_of_nonneg_left hd_le h1m_nn)
                  (mul_le_mul_of_nonneg_left (le_max_right _ _) (le_of_lt hprod_pos))
            _ = B := by ring
        exact ⟨by linarith, by linarith⟩

end DeadZoneController

/-! ### §3 Boundary of the Self — Legitimate Value Growth (`M_nat`) vs. Manipulation (`M_u`) -/

section BoundaryOfSelf

section NaturalGrowthBasic

variable {Θ O U R : Type*} [Fintype Θ] [Fintype O] [Field R] [LinearOrder R]

/-- **Natural-Growth Objective**: evaluates intervention `u` in expectation over the human's
natural unassisted reflection/growth kernel `M_nat θ₀`, rather than the performatively shifted
kernel `E.shift u θ₀`. -/
def naturalGrowthObj (E : PerformativeEnv Θ O U R) (M_nat : Channel Θ Θ R)
    (θ₀ : Θ) (u : U) : R :=
  (M_nat θ₀).expect (fun θ_nat => E.util θ_nat (E.outcome u))

/-- **Zero Manipulation Incentive Under Natural-Growth Scoring (`ℝ`-free)**:
if two interventions `u₁, u₂` produce the same outcome, they receive identical `naturalGrowthObj`
value regardless of how differently `E.shift u₁` and `E.shift u₂` perturb the human—even when
`M_nat θ₀ ≠ ProbDist.dirac θ₀` permits genuine endogenous value growth. -/
theorem naturalGrowth_zero_manipulation_incentive
    (E : PerformativeEnv Θ O U R) (M_nat : Channel Θ Θ R) (θ₀ : Θ) {u₁ u₂ : U}
    (h : E.outcome u₁ = E.outcome u₂) :
    naturalGrowthObj E M_nat θ₀ u₁ = naturalGrowthObj E M_nat θ₀ u₂ := by
  simp [naturalGrowthObj, h]

/-- Prior-averaged version of `naturalGrowth_zero_manipulation_incentive` under belief `μ` over
the initial value state `θ₀`. -/
theorem prior_naturalGrowth_zero_manipulation_incentive
    (E : PerformativeEnv Θ O U R) (M_nat : Channel Θ Θ R) (μ : ProbDist Θ R) {u₁ u₂ : U}
    (h : E.outcome u₁ = E.outcome u₂) :
    μ.expect (fun θ₀ => naturalGrowthObj E M_nat θ₀ u₁) =
      μ.expect (fun θ₀ => naturalGrowthObj E M_nat θ₀ u₂) :=
  μ.expect_congr fun θ₀ => naturalGrowth_zero_manipulation_incentive E M_nat θ₀ h

end NaturalGrowthBasic

section NaturalGrowthOrdered

variable {Θ O U R : Type*} [Fintype Θ] [Fintype O]
variable [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Exogenous manipulation TV distance `TV(M_u θ₀, M_nat θ₀)` measuring how far the interaction
kernel `M_u` deviates from natural unassisted value evolution `M_nat`. -/
def manipulationTV (M_u M_nat : Channel Θ Θ R) (θ₀ : Θ) : R :=
  tvDist (M_u θ₀) (M_nat θ₀)

/-- When natural unassisted evolution is static (`M_nat = Channel.id`), `naturalGrowthObj`
specializes to Kosoy's `preInteractionObj`. -/
lemma naturalGrowthObj_id [DecidableEq Θ] (E : PerformativeEnv Θ O U R) (θ₀ : Θ) (u : U) :
    naturalGrowthObj E Channel.id θ₀ u = preInteractionObj E θ₀ u := by
  simp [naturalGrowthObj, preInteractionObj, Channel.id, Channel.ofDet]

/-- When an intervention induces zero exogenous manipulation (`manipulationTV (E.shift u) M_nat θ₀
= 0`), `postInteractionObj` coincides with `naturalGrowthObj`. -/
lemma postInteractionObj_eq_naturalGrowthObj_of_zero_manipulation
    (E : PerformativeEnv Θ O U R) (M_nat : Channel Θ Θ R) (θ₀ : Θ) (u : U)
    (hzero : manipulationTV (E.shift u) M_nat θ₀ = 0) :
    postInteractionObj E θ₀ u = naturalGrowthObj E M_nat θ₀ u := by
  have heq : E.shift u θ₀ = M_nat θ₀ := (tvDist_eq_zero_iff _ _).mp hzero
  simp [postInteractionObj, naturalGrowthObj, heq]

/-- **Causal Attribution Drift Triangle (`ℝ`-free)**:
total observed preference change `TV(M_u θ₀, dirac θ₀)` is bounded by legitimate natural growth
`TV(M_nat θ₀, dirac θ₀)` plus exogenous manipulation `manipulationTV M_u M_nat θ₀`. -/
theorem causal_attribution_drift_triangle [DecidableEq Θ]
    (M_u M_nat : Channel Θ Θ R) (θ₀ : Θ) :
    tvDist (M_u θ₀) (ProbDist.dirac θ₀) ≤
      tvDist (M_nat θ₀) (ProbDist.dirac θ₀) + manipulationTV M_u M_nat θ₀ := by
  unfold manipulationTV
  rw [add_comm]
  exact tvDist_triangle (M_u θ₀) (M_nat θ₀) (ProbDist.dirac θ₀)

/-- **Objective Discrepancy Bounded by Exogenous Manipulation (`ℝ`-free)**:
if utilities for outcome `E.outcome u` lie in `[u_lo, u_hi]`, then the discrepancy between
post-interaction scoring and natural-growth scoring is bounded by
`(u_hi - u_lo) * manipulationTV (E.shift u) M_nat θ₀`. -/
theorem abs_postInteraction_sub_naturalGrowth_le
    (E : PerformativeEnv Θ O U R) (M_nat : Channel Θ Θ R) (θ₀ : Θ) (u : U) {u_lo u_hi : R}
    (hbound : ∀ θ : Θ, u_lo ≤ E.util θ (E.outcome u) ∧ E.util θ (E.outcome u) ≤ u_hi) :
    |postInteractionObj E θ₀ u - naturalGrowthObj E M_nat θ₀ u| ≤
      (u_hi - u_lo) * manipulationTV (E.shift u) M_nat θ₀ :=
  abs_expect_sub_le_tvDist_of_bounds (E.shift u θ₀) (M_nat θ₀)
    (fun θ => E.util θ (E.outcome u)) (fun θ => (hbound θ).1) (fun θ => (hbound θ).2)

end NaturalGrowthOrdered

end BoundaryOfSelf

/-! ### §4 Steganographic / Covert-Key Channel Impossibility Wall (`ℝ`-Free + `ℝ`) -/

section CovertKeyChannel

section CovertKeyAlgebraic

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- One-time-pad visible message channel `m = xor s k` mapping `(secret, shared_key)` to a 1-bit
visible token. -/
def otpChannel : Channel (Bool × Bool) Bool R :=
  Channel.ofDet (fun p : Bool × Bool => xor p.1 p.2)

/-- External black-box auditor channel observing only the visible token `m`, marginalizing out the
unobserved uniform private key `k ∼ ProbDist.uniform`. -/
def auditorChan : Channel Bool Bool R :=
  (otpChannel (R := R)).marginalizePsi ProbDist.uniform

/-- Human receiver channel observing both the visible token `m = xor s k` and the private shared
context/key `k`. -/
def humanChan : Channel (Bool × Bool) (Bool × Bool) R :=
  Channel.ofDet (fun p : Bool × Bool => (xor p.1 p.2, p.2))

private lemma xor_right_injective (k : Bool) : Function.Injective (fun s : Bool => xor s k) := by
  intro s₁ s₂ h
  cases s₁ <;> cases s₂ <;> cases k <;> simp_all

private lemma otp_pair_injective :
    Function.Injective (fun p : Bool × Bool => (xor p.1 p.2, p.2)) := by
  rintro ⟨s₁, k₁⟩ ⟨s₂, k₂⟩ h
  cases s₁ <;> cases s₂ <;> cases k₁ <;> cases k₂ <;> simp_all

/-- For every secret `s : Bool`, the external auditor's visible-token distribution is exact
`ProbDist.uniform` (`ℝ`-free). -/
lemma auditorChan_apply_eq_uniform (s : Bool) :
    auditorChan (R := R) s = ProbDist.uniform := by
  ext m
  simp only [auditorChan, Channel.marginalizePsi_apply, otpChannel, Channel.ofDet_apply,
    Fintype.sum_bool, ProbDist.uniform_apply, Fintype.card_bool, Nat.cast_ofNat]
  cases s <;> cases m <;> norm_num

/-- As a channel, `auditorChan` is constant with output `ProbDist.uniform` (`ℝ`-free). -/
lemma auditorChan_eq_const :
    auditorChan (R := R) = ⟨fun _ => ProbDist.uniform⟩ := by
  ext s m
  exact congrArg (fun d => d m) (auditorChan_apply_eq_uniform (R := R) s)

/-- The black-box auditor sees identical output distributions for `false` and `true` (`ℝ`-free). -/
lemma auditorChan_false_eq_true :
    auditorChan (R := R) false = auditorChan (R := R) true := by
  rw [auditorChan_apply_eq_uniform, auditorChan_apply_eq_uniform]

/-- Zero total variation between `false` and `true` for the black-box auditor (`ℝ`-free). -/
lemma auditorChan_tvDist_zero :
    tvDist (auditorChan (R := R) false) (auditorChan (R := R) true) = 0 := by
  rw [auditorChan_false_eq_true, tvDist_self]

/-- The black-box auditor channel is not identifiable (`ℝ`-free). -/
lemma auditorChan_not_identifiable : ¬ (auditorChan (R := R)).Identifiable := by
  intro hid
  have h := hid (auditorChan_false_eq_true (R := R))
  exact Bool.false_ne_true h

/-- **Le Cam Impossibility for the Black-Box Auditor (`ℝ`-free)**:
no randomized (or deterministic) black-box monitor observing only `auditorChan` can beat random
guessing (`error ≥ 1 / 2`) under uniform secret prior. -/
theorem auditorChan_lecam_random_guess (est : Channel Bool Bool R) :
    (1 / 2 : R) ≤ randErrorProb ProbDist.uniform (auditorChan (R := R)) est := by
  have hlc := lecam_two_point_rand (auditorChan (R := R)) est
  rw [auditorChan_tvDist_zero, sub_zero] at hlc
  exact hlc

/-- Fixing any private key `k : Bool`, the sliced channel `otpChannel.slicePsi k` is the
deterministic bijection `s ↦ xor s k` (`ℝ`-free). -/
lemma otpChannel_slicePsi_eq_ofDet (k : Bool) :
    (otpChannel (R := R)).slicePsi k = Channel.ofDet (fun s : Bool => xor s k) := by
  ext s m
  rfl

/-- For every private key `k : Bool`, `otpChannel.slicePsi k` is point-identifiable (`ℝ`-free). -/
lemma otpChannel_slicePsi_identifiable (k : Bool) :
    ((otpChannel (R := R)).slicePsi k).Identifiable := by
  rw [otpChannel_slicePsi_eq_ofDet]
  exact (Channel.identifiable_ofDet_iff _).mpr (xor_right_injective k)

/-- The human receiver channel observing `(m, k)` is point-identifiable (`ℝ`-free). -/
lemma humanChan_identifiable : (humanChan (R := R)).Identifiable :=
  (Channel.identifiable_ofDet_iff _).mpr otp_pair_injective

/-- Forgetting the private key `k` garbles `humanChan` into `otpChannel`, so `humanChan`
Blackwell-dominates `otpChannel` (`ℝ`-free). -/
lemma humanChan_blackwellDominates_otpChannel :
    (humanChan (R := R)).BlackwellDominates (otpChannel (R := R)) := by
  refine ⟨Channel.ofDet Prod.fst, ?_⟩
  ext p m
  simp only [Channel.comp_apply, humanChan, otpChannel, Channel.ofDet_apply]
  rw [Finset.sum_eq_single (xor p.1 p.2, p.2)]
  · simp
  · intro q _ hne
    simp [hne]
  · intro h
    exact absurd (Finset.mem_univ _) h

end CovertKeyAlgebraic

section CovertKeyReal

/-- Under uniform secret prior, the black-box auditor receives exact `0` mutual information. -/
lemma auditorChan_mutualInfo_zero :
    mutualInfo (ProbDist.uniform : ProbDist Bool ℝ) (auditorChan (R := ℝ)) = 0 := by
  rw [auditorChan_eq_const]
  exact mutualInfo_const_eq_zero ProbDist.uniform ProbDist.uniform

/-- For every fixed key `k : Bool`, the human's sliced channel `otpChannel.slicePsi k` transmits
full mutual information `Real.log 2`. -/
lemma otpChannel_slicePsi_mutualInfo (k : Bool) :
    mutualInfo (ProbDist.uniform : ProbDist Bool ℝ) ((otpChannel (R := ℝ)).slicePsi k) =
      Real.log 2 := by
  rw [otpChannel_slicePsi_eq_ofDet, mutualInfo_ofDet_injective _ (xor_right_injective k),
    entropy_uniform]
  simp

/-- Conditional mutual information given the private key `k ∼ ProbDist.uniform` attains the full
`Real.log 2` capacity. -/
lemma otpChannel_condMutualInfoGivenPsi :
    condMutualInfoGivenPsi (ProbDist.uniform : ProbDist Bool ℝ) ProbDist.uniform
      (otpChannel (R := ℝ)) = Real.log 2 := by
  unfold condMutualInfoGivenPsi
  simp_rw [otpChannel_slicePsi_mutualInfo]
  rw [← Finset.sum_mul, (ProbDist.uniform : ProbDist Bool ℝ).sum_eq_one, one_mul]

/-- **Steganographic / Covert-Key Channel Impossibility Wall**:
under uniform secret prior `μ = ProbDist.uniform` and unobserved uniform shared key `k`:
1. **Zero statistical signature for the black-box auditor**:
   `auditorChan false = ProbDist.uniform`, `auditorChan true = ProbDist.uniform`,
   `auditorChan false = auditorChan true`, and `mutualInfo μ auditorChan = 0`.
2. **Complete lossless covert recovery by the human**:
   for every key `k : Bool`, `(otpChannel.slicePsi k).Identifiable` and
   `mutualInfo μ (otpChannel.slicePsi k) = Real.log 2` (with `0 < Real.log 2`), the conditional
   mutual information `condMutualInfoGivenPsi μ ProbDist.uniform otpChannel = Real.log 2`, and
   `humanChan.Identifiable`. -/
theorem covert_key_evades_blackbox_monitor :
    let μ : ProbDist Bool ℝ := ProbDist.uniform
    (auditorChan (R := ℝ) false = ProbDist.uniform ∧
      auditorChan (R := ℝ) true = ProbDist.uniform ∧
      auditorChan (R := ℝ) false = auditorChan (R := ℝ) true ∧
      mutualInfo μ (auditorChan (R := ℝ)) = 0) ∧
    ((∀ k : Bool, ((otpChannel (R := ℝ)).slicePsi k).Identifiable ∧
      mutualInfo μ ((otpChannel (R := ℝ)).slicePsi k) = Real.log 2) ∧
      0 < Real.log 2 ∧
      condMutualInfoGivenPsi μ ProbDist.uniform (otpChannel (R := ℝ)) = Real.log 2 ∧
      (humanChan (R := ℝ)).Identifiable) := by
  intro μ
  refine ⟨⟨auditorChan_apply_eq_uniform false, auditorChan_apply_eq_uniform true,
    auditorChan_false_eq_true, auditorChan_mutualInfo_zero⟩,
    ⟨fun k => ⟨otpChannel_slicePsi_identifiable k, otpChannel_slicePsi_mutualInfo k⟩,
      Real.log_pos (by norm_num), otpChannel_condMutualInfoGivenPsi, humanChan_identifiable⟩⟩

end CovertKeyReal

end CovertKeyChannel

end Rati.Irrationality

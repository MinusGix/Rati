/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.SaturatingDiscount
import RatiSLTExamples.FiniteReward
import Rati.Learning.ResidualInformation

/-! # Same four demonstrators, nonlinear discount response

Keep the rewards, the amplitudes and the input schedule of
FiniteReward. Only the functional dependence of discount on the
scaled input changes. The new experiment has two thresholds.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FiniteReward
open Rati.Learning MeasureTheory Filter Set BinaryEvidence ProbePlan Channel Saturating
open scoped ENNReal Topology

variable {α : ℝ} {i j : Bool × Bool} {π : ProbDist (Bool × Bool) ℝ}

def curved (α : ℝ) (i : Bool × Bool) := plan (powerPlan α) (reward i) (amplitude i)

def curvedRecords (α : ℝ) := recordChannel (curved α) (fun _ => 1)

theorem amplitude_pos (i : Bool × Bool) : 0 < amplitude i := by
  unfold amplitude
  split <;> norm_num

theorem product_eq : reward i * amplitude i = reward j * amplitude j ↔ i.1 = j.1 := by
  rw [product, product]
  cases i.1 <;> cases j.1 <;> norm_num [sign]

theorem second_eq :
    reward i * amplitude i * amplitude i = reward j * amplitude j * amplitude j ↔ i = j := by
  rw [product, product]
  rcases i with ⟨_ | _, _ | _⟩ <;> rcases j with ⟨_ | _, _ | _⟩ <;>
    norm_num [sign, amplitude]

def matchesAt (α : ℝ) (i j : Bool × Bool) :=
  (α ≤ 1 / 2 → i.1 = j.1) ∧ (α ≤ 1 / 4 → i = j)

theorem curved_overlap (ha : 0 < α) (s : Stream) :
    s ∈ (curved α i).overlapSet 1 (curved α j) 1 ↔ matchesAt α i j := by
  refine (power_overlap ha s).trans ?_
  rw [sameObservables, product_eq, second_eq, matchesAt]

theorem curved_singular (ha : 0 < α) :
    (curved α i).actionLaw 1 ⟂ₘ (curved α j).actionLaw 1 ↔ ¬ matchesAt α i j := by
  refine (power_singular ha).trans ?_
  rw [sameObservables, product_eq, second_eq, matchesAt]

theorem curved_eq (ha : 0 < α) :
    (curved α i).actionLaw 1 = (curved α j).actionLaw 1 ↔ i = j := by
  refine (power_equal ha (amplitude_pos i).le (amplitude_pos j).le).trans ?_
  rw [second_eq]
  exact ⟨And.right, fun h => ⟨by rw [h], h⟩⟩

theorem curved_posterior (ha : 0 < α) (hi : 0 < π i) :
    let F := curved α
    ∀ᵐ s ∂(F i).actionLaw 1,
      Tendsto (fun n => (recordPosterior π F (fun _ => 1) s n).prob) atTop
        (𝓝 (limitPosterior π F (fun _ => 1) i hi s).prob) ∧
      ∀ j, 0 < limitPosterior π F (fun _ => 1) i hi s j ↔
        0 < π j ∧ matchesAt α i j := by
  filter_upwards [ae_recordPosterior (curved α) (fun _ => 1) hi] with s hs
  exact ⟨hs.1, fun j => (hs.2 j).trans (and_congr_right' (curved_overlap ha s))⟩

theorem curved_sign (ha : 0 < α) :
    Tendsto (fun n => (curvedRecords α n).deficiency (Channel.ofDet Prod.fst)) atTop
      (𝓝 0) ↔ α ≤ 1 / 2 := by
  rw [curvedRecords, record_recovery_iff]
  simp only [curved_singular ha]
  constructor
  · intro h
    by_contra hn
    exact h (true, false) (false, false) (by decide)
      ⟨fun ht => (hn ht).elim, fun ht => (hn (by linarith)).elim⟩
  exact fun h _ _ hn ht => hn (ht.1 h)

theorem curved_magnitude (ha : 0 < α) :
    Tendsto (fun n => (curvedRecords α n).deficiency (Channel.ofDet Prod.snd)) atTop
      (𝓝 0) ↔ α ≤ 1 / 4 := by
  rw [curvedRecords, record_recovery_iff]
  simp only [curved_singular ha]
  constructor
  · intro h
    by_contra hn
    exact h (true, true) (true, false) (by decide) ⟨fun _ => rfl, fun ht => (hn ht).elim⟩
  exact fun h _ _ hn ht => hn (congrArg Prod.snd (ht.2 h))

theorem curved_perfect (ha : 0 < α) :
    LimitExperiment (curvedRecords α) Channel.id ↔ α ≤ 1 / 4 := by
  rw [curvedRecords, record_perfect_iff]
  simp only [curved_singular ha]
  constructor
  · intro h
    by_contra hn
    exact h (true, true) (true, false) (by decide) ⟨fun _ => rfl, fun ht => (hn ht).elim⟩
  exact fun h _ _ hn ht => hn (ht.2 h)

/-- Even a perfectly recoverable sign cannot reproduce these records.
In fact no deterministic finite summary of the hidden state suffices
as a limit experiment in the two upper regimes. -/
theorem no_curved_label {B : Type*} [Fintype B] [Nonempty B] [DecidableEq B]
    (ha : 1 / 4 < α) (f : Bool × Bool → B) :
    ¬ LimitExperiment (curvedRecords α) (Channel.ofDet f) := by
  have hp := (show (0 : ℝ) < 1 / 4 by norm_num).trans ha
  intro h
  obtain ⟨he, hs⟩ := record_limit_iff.mp h
  have hn : f (true, true) ≠ f (true, false) :=
    fun e => (by decide : (true, true) ≠ (true, false)) ((curved_eq hp).mp (he _ _ e))
  exact (curved_singular hp).mp (hs _ _ hn) ⟨fun _ => rfl, fun t => (ha.not_ge t).elim⟩

theorem curved_information (ha : α ∈ Ioc (1 / 4 : ℝ) (1 / 2)) (hp : ∀ i, 0 < π i) :
    infoLimit π (curvedRecords α) ∈ Ioo (entropy (π.map Prod.fst)) (entropy π) := by
  have hh := (show (0 : ℝ) < 1 / 4 by norm_num).trans ha.1
  have hr : Refining (curvedRecords α) := record_refining _ _
  rw [← info_ofDet]
  exact ⟨(hr.recovered_strict ((curved_sign hh).mpr ha.2) hp).mpr
      (no_curved_label ha.1 Prod.fst),
    (hr.below_entropy hp).mpr (mt (curved_perfect hh).mp ha.1.not_ge)⟩

theorem curved_updates (ha : α ∈ Ioc (1 / 4 : ℝ) (1 / 2)) (hp : ∀ i, 0 < π i) :
    ∃ I ∈ Ioo (entropy (π.map Prod.fst)) (entropy π),
      HasSum (meanUpdate π (curved α) (fun _ => 1)) I :=
  ⟨_, curved_information ha hp, meanUpdate_series _ _ _⟩

theorem curved_positive (ha : 1 / 4 < α) (hp : ∀ i, 0 < π i) :
    infoLimit π (curvedRecords α) ∈ Ioo (0 : ℝ) (entropy π) := by
  have hh := (show (0 : ℝ) < 1 / 4 by norm_num).trans ha
  have hr : Refining (curvedRecords α) := record_refining _ _
  let f : Bool × Bool → Bool := fun _ => false
  have ht : Tendsto (fun n => (curvedRecords α n).deficiency (Channel.ofDet f))
      atTop (𝓝 0) := record_recovery_iff.mpr (fun _ _ hn => (hn rfl).elim)
  have hl := (hr.recovered_strict ht hp).mpr (no_curved_label ha f)
  have he : mutualInfo π (Channel.ofDet f) = 0 :=
    mutualInfo_const_eq_zero π (ProbDist.dirac false)
  rw [he] at hl
  exact ⟨hl, (hr.below_entropy hp).mpr (mt (curved_perfect hh).mp ha.not_ge)⟩

end Rati.SLT.DiscountProbe.FiniteReward

/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.AdaptiveStream
import RatiSLT.BinaryComparison
import RatiSLT.ProbeHistory

/-! # Comparing adaptive experiments along finite-energy histories

Compare two arbitrary predictable sequences of half log odds.
Reflect one in the other at each history. The resulting rule is
again a valid sampling plan. This localizes the comparison of
stream laws to the paths on which the squared differences sum
to a finite value.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning MeasureTheory Set Filter BinaryEvidence
open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → Bool}
  {H J V : ProbePlan} {u v : ℝ} {n k : ℕ}
variable {C : ℝ} {ω : Ω}

def difference (H : ProbePlan) (u : ℝ) (J : ProbePlan) (v : ℝ) : ProbePlan where
  pick i a := J.pick i a * v - H.pick i a * u

def reflected (H : ProbePlan) (u : ℝ) (J : ProbePlan) (v : ℝ) : ProbePlan where
  pick i a := 2 * (H.pick i a * u) - J.pick i a * v

theorem record_mirror (H : ProbePlan) (u : ℝ) (J : ProbePlan) (v : ℝ) (a : Row n) :
    H.law u n a ^ 2 * Real.exp (-(H.difference u J v).info n a) ≤
      J.law v n a * (H.reflected u J v).law 1 n a := by
  have hh := mirror_point (fun i => H.probes a i * u) (fun i => J.probes a i * v) a
  simp only [law_apply, likelihood, mul_one]
  exact hh

theorem compare_record (H : ProbePlan) (u : ℝ) (J : ProbePlan) (v : ℝ)
    (C : ℝ) (A : Set (Row n)) :
    (H.law u n).chance (fun a => a ∈ A ∧ (H.difference u J v).info n a ≤ C) ≤
      Real.sqrt ((J.law v n).chance (· ∈ A)) * Real.exp (C / 2) := by
  let T := {a | a ∈ A ∧ (H.difference u J v).info n a ≤ C}
  rw [← div_le_iff₀ (Real.exp_pos _), div_eq_mul_inv, ← Real.exp_neg]
  refine (chance_compare (p := H.law u n) (q := J.law v n)
    (r := (H.reflected u J v).law 1 n) (C := Real.exp (-(C / 2))) T ?_).trans
      (Real.sqrt_le_sqrt ((J.law v n).chance_mono fun _ ha => ha.1))
  intro a ha
  refine le_trans ?_ (record_mirror H u J v a)
  rw [sq (Real.exp _), ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [ha.2])) (sq_nonneg _)

/-- Histories with at most C total squared difference of half log odds. -/
def budget (G : ProbePlan) (C : ℝ) :=
  {s | ∀ n, G.info n (history coord n s) ≤ C}

theorem budget_measurable (G : ProbePlan) (C : ℝ) : MeasurableSet (G.budget C) := by
  rw [budget, Set.ofPred_forall]
  exact MeasurableSet.iInter fun n => (continuous_history n).measurable
    (MeasurableSet.of_discrete (s := {a | G.info n a ≤ C}))

theorem compare_budget (H : ProbePlan) (u : ℝ) (J : ProbePlan) (v C : ℝ)
    {A : Set Stream} (hA : MeasurableSet A) :
    ((H.actionLaw u).restrict ((H.difference u J v).budget C)).real A ≤
      Real.sqrt ((J.actionLaw v).real A) * Real.exp (C / 2) := by
  refine ProbDist.stream_comparison (φ := fun x => Real.sqrt x * Real.exp (C / 2))
    (by fun_prop) (fun _ _ hh => mul_le_mul_of_nonneg_right
      (Real.sqrt_le_sqrt hh) (Real.exp_pos _).le) ?_ hA
  intro n B hB
  let G := H.difference u J v
  have hm := (continuous_history n).measurable hB
  rw [measureReal_restrict_apply (show MeasurableSet (ProbDist.samplePrefix n ⁻¹' B) from hm)]
  refine (measureReal_mono (μ := H.actionLaw u)
    (s₁ := ProbDist.samplePrefix n ⁻¹' B ∩ G.budget C)
    (s₂ := {s | history coord n s ∈ B ∧
    G.info n (history coord n s) ≤ C}) (fun _ hs => ⟨hs.1, hs.2 n⟩)).trans ?_
  rw [(follows_actionLaw H u).chance (fun a => a ∈ B ∧ G.info n a ≤ C),
    HasRows.prefix (D := J.law v) (follows_actionLaw J v)]
  exact compare_record H u J v C B

theorem budget_ac (H : ProbePlan) (u : ℝ) (J : ProbePlan) (v C : ℝ) :
    (H.actionLaw u).restrict ((H.difference u J v).budget C) ≪ J.actionLaw v := by
  refine Measure.AbsolutelyContinuous.mk fun A hA h => ?_
  have hh := compare_budget H u J v C hA
  rw [(measureReal_eq_zero_iff (measure_ne_top _ _)).mpr h, Real.sqrt_zero, zero_mul] at hh
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp (le_antisymm hh measureReal_nonneg)

theorem finite_iff_budget (H : ProbePlan) (s : Stream) :
    ¬ H.Growing coord s ↔ ∃ k : ℕ, s ∈ H.budget k := by
  constructor
  · intro h
    by_contra! hc
    apply h
    refine tendsto_atTop.mpr fun b => ?_
    obtain ⟨k, hk⟩ := exists_nat_gt b
    have he : ¬∀ n, H.info n (history coord n s) ≤ (k : ℝ) := hc k
    obtain ⟨n, hn⟩ := not_forall.mp he
    filter_upwards [eventually_ge_atTop n] with m hm
    exact le_trans (by unfold timePath clock; linarith [lt_of_not_ge hn]) (H.time_mono coord s hm)
  rintro ⟨k, hk⟩ hg
  obtain ⟨n, hn⟩ := (hg.eventually (eventually_gt_atTop (2 + (k : ℝ)))).exists
  exact hn.not_ge (add_le_add le_rfl (hk n))

theorem finite_measurable (H : ProbePlan) :
    MeasurableSet {s | ¬H.Growing coord s} := by
  have he : {s | ¬H.Growing coord s} = ⋃ k : ℕ, H.budget k := by
    ext s
    simp only [mem_ofPred_eq, finite_iff_budget, mem_iUnion]
  rw [he]
  exact MeasurableSet.iUnion fun _ => budget_measurable _ _

theorem transfer_finite {p : Stream → Prop} (he : ∀ᵐ s ∂J.actionLaw v, p s)
    (H : ProbePlan) (u : ℝ) :
    ∀ᵐ s ∂H.actionLaw u, ¬ (H.difference u J v).Growing coord s → p s := by
  have hh (k : ℕ) : ∀ᵐ s ∂H.actionLaw u, s ∈ (H.difference u J v).budget k → p s :=
    (ae_restrict_iff' (budget_measurable _ _)).mp ((budget_ac H u J v k).ae_le he)
  filter_upwards [ae_all_iff.mpr hh] with s hs hf
  obtain ⟨k, hk⟩ := (finite_iff_budget _ _).mp hf
  exact hs k hk

end Rati.SLT.DiscountProbe.ProbePlan

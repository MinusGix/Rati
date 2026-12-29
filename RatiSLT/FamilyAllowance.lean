/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.RelaxedRate

/-! # Simultaneous Bayes rates up to any diverging factor

For an arbitrary family it suffices, and is necessary, that
all confidence levels be comparable in pairs. A single rule
for each requested allowance works even for uncountably many
profiles. No uniformity in the starting horizons is required.
-/

noncomputable section
namespace Rati.SLT.LawFamily
open Rati.Learning Rati.Math MeasureTheory Set Filter Experiments
open scoped ENNReal Topology
open Real (exp exp_pos exp_neg exp_sub exp_add exp_le_exp)
open SingularLearningTheory

variable {W : Type*} [MeasurableSpace W] {x : W} {K : W → ℝ}
    {Y : ℕ → Type*} [∀ n, Fintype (Y n)] {P : ∀ n, LawFamily W (Y n)}
    {U R : ℕ → ℝ}
variable {d : ∀ n, Y n → ProbDist Bool ℝ}
open Asymptotics ConfidenceRadius
variable {T F : ℕ → ℝ}
variable [TopologicalSpace W] [OpensMeasurableSpace W] [CompactSpace W]
    [MeasurableSingletonClass W] {D : PricedChoice W}

variable {ι : Type*}
variable (h : ModerateTests P D.endpoint K T)
variable (B : ι → RiskProfile D K T) (j : ι)
include h

theorem ModerateTests.allowance_rule (hb : ∀ i, (B j).level =Θ[atTop] (B i).level)
    {E : ℕ → ℝ} (he : Tendsto E atTop atTop) :
    ∃ f : ∀ n, Y n → Bool, ∀ i,
      let d : ∀ n, Y n → ProbDist Bool ℝ := fun n y => ProbDist.dirac (f n y)
      (B i).risk P d =o[atTop] (fun n => E n * (B i).optimum P n) ∧
      ∀ c < (1 : ℝ), (B i).risk P d =o[atTop] (fun n => exp (-(c * (B i).level n))) := by
  have hu := (B j).moderate h.grows
  let H := fun n => min (E n) ((B j).level n)
  have hh : Tendsto H atTop atTop := smaller_allowance he hu.grows
  have hm := Moderate.expand h.grows hu hh (.of_forall fun _ => min_le_right _ _)
  obtain ⟨f, hf⟩ := h.shared_rule hm
  refine ⟨f, fun i => ?_⟩
  have h₁ := hf (B i) (expanded_dominates hu hh (hb i).2)
  have h₂ : (B i).atLevel (B j).level =O[atTop] (B i).optimum P :=
    (((B i).order_iff h.grows hu).mpr (hb i).1).trans_isTheta ((B i).own_rate h).symm
  have h₃ := h₁.trans_isLittleO
    (expanded_cost hu hh (B i).price (B i).power (B i).index)
  have hx := allowance_order (.of_forall fun _ => min_le_left _ _) hh
  have hy := (allowance_order (.of_forall fun _ => min_le_right _ _) hh).trans (hb i).1
  refine ⟨h₃.trans_isBigO (hx.mul h₂), fun c hc => ?_⟩
  exact (h₃.isBigO.trans (hy.mul h₂)).trans_isLittleO ((B i).level_over_miss h hc)

theorem ModerateTests.family_allowance_iff :
    (∀ E : ℕ → ℝ, Tendsto E atTop atTop → ∃ d : ∀ n, Y n → ProbDist Bool ℝ, ∀ i,
      (B i).risk P d =o[atTop] (fun n => E n * (B i).optimum P n)) ↔
      ∀ i, (B j).level =Θ[atTop] (B i).level := by
  constructor
  · intro hh i
    have hr (a b : ι) : (B a).level =O[atTop] (B b).level := by
      refine (B a).order_of_allowances h (B b) (fun E he => ?_)
      obtain ⟨d, hd⟩ := hh E he
      exact ⟨d, hd a, hd b⟩
    exact ⟨hr j i, hr i j⟩
  intro hb E he
  obtain ⟨f, hf⟩ := h.allowance_rule B j hb he
  exact ⟨fun n y => ProbDist.dirac (f n y), fun i => (hf i).1⟩

end Rati.SLT.LawFamily

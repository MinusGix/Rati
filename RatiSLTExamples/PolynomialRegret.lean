/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.PowerProfile

/-! # The highest relevant degree when all such orders are accessible

A single hidden coefficient difference forces constant-order
regret. Otherwise the largest order with such a difference gives
the exponent, even when this order is critical.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter LawFamily Experiments Panels
open scoped ENNReal Topology

variable {S : Schedule} {n : ℕ} {μ ν : Population} {g : Population → ℝ} {r : ℝ}
open Asymptotics Rati.Math
local instance : Nonempty Population := ⟨neutral⟩
variable {B : Type*} [Fintype B] [Nonempty B] {t : ℝ}
variable {d : ℕ} {v : B → Polynomial ℝ} {V : ℕ → B → Polynomial ℝ}
variable {τ : ℕ → ℕ → ℝ} {P : ℕ → Polynomial ℝ}
variable {α β : ℝ} {m k : ℕ}

omit [Fintype B] in
theorem finite_menu_degree [Finite B] (v : B → Polynomial ℝ) : ∃ d, MenuDegree v d := by
  let _ := Fintype.ofFinite B
  exact ⟨finMax (fun a => (v a).natDegree), menuDegree_of_bound fun a =>
    le_finMax (fun b => (v b).natDegree) a⟩

omit [Fintype B] in
theorem highest_relevant [Finite B] (hv : ∃ k, RelevantDegree v k) :
    ∃ k, RelevantDegree v k ∧ MenuDegree v k := by
  classical
  obtain ⟨d, hd⟩ := finite_menu_degree v
  let s := (Finset.range (d + 1)).filter (RelevantDegree v)
  have he (k) : k ∈ s ↔ RelevantDegree v k := by
    unfold s
    rw [Finset.mem_filter, Finset.mem_range]
    exact and_iff_right_of_imp fun h => Nat.lt_succ_of_le (menuDegree_iff.mp hd _ h)
  obtain ⟨k, hk⟩ := hv
  have hn : s.Nonempty := ⟨k, (he k).mpr hk⟩
  exact ⟨s.max' hn, (he _).mp (s.max'_mem hn), menuDegree_iff.mpr fun j hj =>
    s.le_max' j ((he j).mpr hj)⟩

theorem PowerPanels.fixed_menu (h : PowerPanels S α β) (hm : SameWidths S m)
    (hv : MenuDegree v d) :
    (fun n => S.regretRisk n (polynomialUtility v)) =Θ[atTop]
      fun n => weightedMenu (powerProfile m α β) d n v :=
  ((h.precise_through hm d).fixed_regret hv).trans
    (Schedule.weighted_menu_rate (powerProfile_nonneg _ _ _) (fun k _ _ => h.profile hm k)
      (fun _ => v))

theorem PowerPanels.hidden_degree (h : PowerPanels S α β) (hm : SameWidths S m)
    (hk : RelevantDegree v k) (hw : m < width k) :
    (fun n => S.regretRisk n (polynomialUtility v)) =Θ[atTop] fun _ => (1 : ℝ) := by
  obtain ⟨d, hd⟩ := finite_menu_degree v
  exact (h.precise_through hm d).hidden hd hk (hm.hidden hw)

theorem PowerPanels.highest_degree (h : PowerPanels S α β) (hm : SameWidths S m)
    (hk : RelevantDegree v k) (hd : MenuDegree v k)
    (hw : ∀ j, RelevantDegree v j → width j ≤ m) :
    (fun n => S.regretRisk n (polynomialUtility v)) =Θ[atTop]
      precisionRate (1 + β - 2 * α * k) := by
  have hl (j) (hj : RelevantDegree v j) (i) := (hm.iff j i).mpr (hw j hj)
  exact ((h.precise_through hm k).highest hd hk hl).trans (h.scale_rate (hl k hk))

theorem successive_polynomial_regret (ha : 0 < α) (m : ℕ)
    (hk : RelevantDegree v k) (hd : MenuDegree v k)
    (hw : ∀ j, RelevantDegree v j → width j ≤ m) :
    (fun n => (successivePowers m α).regretRisk n (polynomialUtility v)) =Θ[atTop]
      precisionRate (1 - 2 * α * k) := by
  simpa only [add_zero] using (successive_power_panels m ha).highest_degree
    (fun _ => rfl) hk hd hw

end Rati.SLT.DiscountProbe.FreshPanel

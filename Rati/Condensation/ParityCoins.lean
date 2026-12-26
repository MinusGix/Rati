/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityRational
import Rati.Condensation.MaskCoins

/-!
# A genuine unattained infimum for rational masks
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Refined
open Real Set TwoReader Masks Words Law Rati.Learning

open Priority
variable {E X S : Type} [Fintype E] {n : Noise} {μ : Law E}
  {x : Bool → E → X} {b : E → Bool × Bool} {s : E → S}
open Filter Topology

variable {U V : Type} [Fintype U] [Fintype V]

namespace Experiment
variable (e : Experiment n μ x b)
include e

theorem more (α : Law U) (β : Law V) :
    Experiment n (μ.prod (α.prod β)) (masked x) (b ∘ Prod.fst) := by
  refine ⟨(μ.prod_fst _).comp e.push,fun i _ _ h => e.reads i (congrArg Prod.fst h),?_⟩
  rw [info_masked]
  exact e.same

variable (rat : μ.Rational)
include rat

/-- Every finite rational refinement has a strict residual gap above
the crossing, even if the encoder has access to hidden real weights. -/
theorem rational_masks {α : Law U} {β : Law V} (a : α.Rational) (k : β.Rational) :
    (μ.prod (α.prod β)).bestExcess (masked x) = pinScore n ↔ n.p ≤ star.p := by
  have z := e.more α β
  rw [← z.value]
  exact z.rational_iff (rat.prod (a.prod k))

/-- The rational costs have the real optimum as their infimum,
but contain it exactly on the gate side of the transition. -/
theorem rational_minimum :
    IsGLB (Private.rationalCosts μ x) (pinScore n) ∧
    (pinScore n ∈ Private.rationalCosts μ x ↔ n.p ≤ star.p) := by
  refine ⟨e.value ▸ Private.rational_glb μ x,?_⟩
  constructor
  · rintro ⟨_,_,_,_,_,_,a,h,k⟩
    exact (e.rational_masks rat a h).mp k
  exact fun lo => ⟨_,_,inferInstance,inferInstance,_,_,Private.fairBit_rational,
    Private.fairBit_rational,
    (e.rational_masks rat Private.fairBit_rational Private.fairBit_rational).mpr lo⟩

/-- Any nontrivial pair of finite rational random sources suffices
in the limit. No finite draw count is final above the crossing. -/
theorem stream [Nontrivial U] [Nontrivial V] {α : Law U} {β : Law V}
    (a : α.Rational) (k : β.Rational) (hi : star.p < n.p) :
    let v := Private.draws μ x α β
    Antitone v ∧ Tendsto v atTop (𝓝 (pinScore n)) ∧
      ∀ i, pinScore n < v i ∧ ∃ j > i, v j < v i := by
  have lim := Private.draws_limit μ x α β
  rw [e.value] at lim
  refine ⟨Private.draws_antitone _ _ _ _,lim,fun i => ?_⟩
  have lt : pinScore n < Private.draws μ x α β i := by
    have z := e.more (α.iid i) (β.iid i)
    rw [← z.value]
    exact z.rational_strict (rat.prod ((a.iid i).prod (k.iid i))) hi
  exact ⟨lt,((eventually_gt_atTop i).and (lim.eventually (gt_mem_nhds lt))).exists⟩

end Experiment

end Rati.Condensation.NoisyParity.Refined

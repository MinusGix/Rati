/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityFlagSeed

/-!
# Classifying optimal slots at high noise

Combining shared-record rigidity with the exact private-slot accounting
gives an if-and-only-if for arbitrary decodable systems.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak
open Real Set Rati.Learning Cells

open Priority TwoReader
variable {n : Noise} {U V E : Type} [Fintype U] [Fintype V] [Fintype E]
    {μ : Law U} {ν : Law V} {ρ : Law E} {proj : E → World U V}
    {Y : Finset Bool → Type} {a : (B : Finset Bool) → E → Y B}
    (h : High n) (push : ρ.Push (law n μ ν) proj) (dec : Decodes (fun i => obs i ∘ proj) a)
include h push dec

/-- Full equality case. Each private slot may use any recoding that
decodes its own report together with the shared slot, and must be
determined by those two records. -/
theorem High.optimal_iff :
    worst ρ (fun i => obs i ∘ proj) a = pinScore n ↔
      PinnedShared n μ ν proj (a Finset.univ) ∧
      ∀ i, Function.FactorsThrough (a {i}) (fun w => (a Finset.univ w, obs i (proj w))) := by
  constructor
  · intro opt
    have shared := h.shared_of_le push ((TwoReader.lower ρ dec).trans_eq opt)
    refine ⟨shared,fun i => (private_cost ρ dec i).2.mp ?_⟩
    have top := opt.le
    rw [worst,max_le_iff,max_le_iff] at top
    refine (private_cost ρ dec i).1.antisymm ?_
    rw [(h.budgets push shared).2]
    cases i
    · exact top.1.1
    · exact top.1.2
  · rintro ⟨form,priv⟩
    have side (i : Bool) := (private_cost ρ dec i).2.mpr (priv i)
    rw [← (h.shared_iff push).mpr form, worst, objective, side, side, TwoReader.info]
    congr 1
    linarith only [accounting ρ a]

/-- Splitting copies of a single base world in any contributing slot
costs strictly more than the optimum. -/
theorem High.strict_of_random {B : Finset Bool} (hb : B.Nonempty)
    (random : ¬ Function.FactorsThrough (a B) proj) :
    pinScore n < worst ρ (fun i => obs i ∘ proj) a := by
  refine lt_of_le_of_ne (h.unrestricted push dec) fun eq => ?_
  obtain ⟨shared,priv⟩ := (h.optimal_iff push dec).mp eq.symm
  exact random (fixed_slot (x := obs) shared.deterministic priv hb)

/-- The information balance is necessary for every optimal shared record,
including when the two private alphabets are unrestricted. -/
theorem High.equal_information (opt : worst ρ (fun i => obs i ∘ proj) a = pinScore n) (i : Bool) :
    ρ.H (a Finset.univ) - ρ.given (a Finset.univ) (obs i ∘ proj) =
      TwoReader.info ρ (fun j => obs j ∘ proj) := by
  obtain ⟨e,b⟩ := h.budgets push ((h.optimal_iff push dec).mp opt).1
  rw [e,b,add_sub_cancel_right,info_reports push]
  rfl

end Rati.Condensation.NoisyParity.Masks.Weak

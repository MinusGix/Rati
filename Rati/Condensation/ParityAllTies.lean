/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityFlagReduction
import Rati.Condensation.ParitySquareGate
import Rati.Condensation.ParityFlagSeed

/-!
# All optimizers on both sides of the crossing

Below the crossing only the agreement gate remains. Above it the
two ordered flags are forced. Both possibilities occur at the crossing.
The input here concerns frequent labels on small tables. The theorem
`Masks.tiesOnFour` in ParitySolution discharges it at every noise.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks
open Real Set Priority TwoReader

open Weak
variable {E U V S : Type} [Fintype E] [Fintype U] [Fintype V]
    {n : Noise} {μ : Law U} {ν : Law V} {ρ : Law E} {proj : E → World U V} {s : E → S}

/-- Exact list of shared partitions, including both possibilities
at the change of optimum. -/
def OptimalShared (n : Noise) (μ : Law U) (ν : Law V) (proj : E → World U V) (s : E → S) :=
  (n.p ≤ star.p ∧ GateShared proj s) ∨ (star.p ≤ n.p ∧ PinnedShared n μ ν proj s)

omit [Fintype E] in
theorem OptimalShared.deterministic (form : OptimalShared n μ ν proj s) :
    Function.FactorsThrough s proj := by
  rcases form with ⟨_,g⟩|⟨_,p⟩
  · exact g.deterministic
  exact p.deterministic

variable (h : TiesOnFour n) (push : ρ.Push (law n μ ν) proj)
include push

/-- Both constructions exhaust the individual budgets. This direction
of the characterization has no numerical hypothesis. -/
theorem OptimalShared.costs (form : OptimalShared n μ ν proj s) :
    objective ρ (fun i => obs i ∘ proj) s = pinScore n ∧
      ∀ i, ρ.given s (obs i ∘ proj) = pinScore n := by
  rcases form with ⟨lo,g⟩|⟨hi,p⟩
  · rw [pinScore_before n lo]
    exact ⟨g.cost push,(g.budgets push).2⟩
  obtain ⟨e,b⟩ := p.budgets push (pinScore_pinned n hi)
  refine ⟨?_,b⟩
  rw [objective,info_reports push,b,b,e,max_self]
  unfold information
  exact max_eq_left (by linarith)

include h

theorem TiesOnFour.shared_of_le (cheap : objective ρ (fun i => obs i ∘ proj) s ≤ pinScore n) :
    OptimalShared n μ ν proj s := by
  by_cases freq : Frequent n ρ s
  · obtain ⟨_,_,x,e,lift,_,_,le⟩ := Axis.reveal push s
    have hi := (h.classify (le.trans cheap) (freq.same
      (Law.SameLaw.symm (lift.mass s)))).1
    exact Or.inr ⟨hi,pinned_of_matching push
      (fun _ _ eq bound => (h.classify bound (freq.same eq)).2) cheap⟩
  exact Or.inl (gate_of_infrequent push freq cheap)

theorem TiesOnFour.shared_iff :
    objective ρ (fun i => obs i ∘ proj) s = pinScore n ↔ OptimalShared n μ ν proj s :=
  ⟨fun eq => h.shared_of_le push eq.le,fun form => (form.costs push).1⟩

variable {Y : Finset Bool → Type} {a : (B : Finset Bool) → E → Y B}
    (dec : Decodes (fun i => obs i ∘ proj) a)
include dec

/-- Classification of arbitrary private slots, shared slot and extension.
The slot attached to the empty set has no cost. -/
theorem TiesOnFour.optimal_iff :
    worst ρ (fun i => obs i ∘ proj) a = optimum n ↔
      OptimalShared n μ ν proj (a Finset.univ) ∧
      ∀ i, Function.FactorsThrough (a {i}) (fun w => (a Finset.univ w, obs i (proj w))) := by
  rw [h.value]
  constructor
  · intro opt
    have form := h.shared_of_le push ((TwoReader.lower ρ dec).trans_eq opt)
    refine ⟨form,fun i => (private_cost ρ dec i).2.mp ?_⟩
    have top := opt.le
    rw [worst,max_le_iff,max_le_iff] at top
    refine (private_cost ρ dec i).1.antisymm ?_
    rw [(form.costs push).2]
    cases i
    · exact top.1.1
    exact top.1.2
  rintro ⟨form,priv⟩
  have side (i : Bool) := (private_cost ρ dec i).2.mpr (priv i)
  rw [← (form.costs push).1, worst, objective, side, side, TwoReader.info]
  congr 1
  linarith only [accounting ρ a]

/-- Splitting copies of a base point in any charged slot costs strictly
more than the optimum, including at the crossing. -/
theorem TiesOnFour.strict_of_random {B : Finset Bool} (hb : B.Nonempty)
    (random : ¬ Function.FactorsThrough (a B) proj) :
    optimum n < worst ρ (fun i => obs i ∘ proj) a := by
  refine lt_of_le_of_ne (optimum_le push dec) fun eq => ?_
  obtain ⟨shared,priv⟩ := (h.optimal_iff push dec).mp eq.symm
  exact random (fixed_slot (x := obs) shared.deterministic priv hb)

omit h in
/-- In the half-bit regime this statement is unconditional, even if
the independent private masks have arbitrary finite distributions. -/
theorem low_noise_optimal_iff (low : binEntropy n.p ≤ log 2 / 2) :
    worst ρ (fun i => obs i ∘ proj) a = binEntropy n.p / 2 ↔
      GateShared proj (a Finset.univ) ∧
      ∀ i, Function.FactorsThrough (a {i}) (fun w => (a Finset.univ w, obs i (proj w))) := by
  have tables : TiesOnFour n := TiesOnFour.of_low (n := n) low
  obtain ⟨μ',ν',s',d,c⟩ := pinScore_binary n
  have eq := le_antisymm (pinScore_budget n).2
    ((low_noise_lower (law n μ' ν').push_id d low).trans_eq c)
  rw [← eq,← tables.value,tables.optimal_iff push dec]
  constructor
  · rintro ⟨form,priv⟩
    have le := (form.costs push).1.le
    exact ⟨(gate_of_infrequent push (no_frequent_low push low le) le).2,priv⟩
  rintro ⟨gate,priv⟩
  exact ⟨tables.shared_of_le push ((gate.cost push).trans_le eq.ge),priv⟩

end Rati.Condensation.NoisyParity.Masks

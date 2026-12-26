/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityRefinedFlags

/-!
# The unrestricted pin and its equality cases without a mask hypothesis
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Refined
open Real Set TwoReader Masks Words Law Rati.Learning

open Priority
variable {E X S : Type} [Fintype E] {n : Noise} {μ : Law E}
  {x : Bool → E → X} {b : E → Bool × Bool} {s : E → S}

/-- A gate or an ordered pair of tests on the actual reports. -/
def Optimal (n : Noise) (μ : Law E) (x : Bool → E → X) (b : E → Bool × Bool) (s : E → S) :=
  (n.p ≤ star.p ∧ ∃ j, ∀ w v, s w = s v ↔ gate j (b w) = gate j (b v)) ∨
    (star.p ≤ n.p ∧ Flags n μ x b s)

theorem Optimal.fixed (h : Optimal n μ x b s) (e : Experiment n μ x b) :
    Function.FactorsThrough s (reports x) := by
  intro w v eq
  have a (i : Bool) : x i w = x i v := by
    cases i
    · exact congrArg Prod.fst eq
    exact congrArg Prod.snd eq
  rcases h with ⟨_,j,cell⟩|⟨_,i,u,t,⟨f,g,_⟩,cell⟩
  · have k : b w = b v := Prod.ext (e.reads false (a _)) (e.reads true (a _))
    exact (cell w v).mpr (congrArg (gate j) k)
  exact (cell w v).mpr (by simp [announce,f (a i),g (a (!i))])

namespace Experiment

variable (e : Experiment n μ x b)
include e

theorem objective_lower (s : E → S) : optimum n ≤ objective μ x s := by
  obtain ⟨_,_,_,_,_,ρ,proj,q,h⟩ := e.model
  rw [← h.cost e,← raw_worst]
  exact optimum_le h.push (raw_decodes _ _)

theorem optimal_iff_shared :
    objective μ x s = optimum n ↔ Optimal n μ x b s := by
  obtain ⟨_,_,_,_,_,ρ,proj,q,h⟩ := e.model
  rw [← h.cost e,optimum_eq_pinScore,TiesOnFour.shared_iff (tiesOnFour n) h.push,
    Optimal,OptimalShared,h.gate_iff,h.flags_iff]

theorem singleton (form : Optimal n μ x b s) (i : Bool) :
    μ.given s (x i) = optimum n := by
  obtain ⟨_,_,_,_,_,ρ,proj,q,h⟩ := e.model
  have k := e.optimal_iff_shared.mpr form
  rw [← h.cost e,optimum_eq_pinScore,TiesOnFour.shared_iff (tiesOnFour n) h.push] at k
  rw [← h.signal s i,optimum_eq_pinScore]
  exact (k.costs h.push).2 i

variable {Y : Finset Bool → Type} {a : (B : Finset Bool) → E → Y B}
  (dec : Decodes x a)
include dec

/-- The unrestricted independent-mask bound applies to arbitrary
reports retaining the bits at the original mutual information. -/
theorem lower : optimum n ≤ worst μ x a :=
  (e.objective_lower _).trans (TwoReader.lower μ dec)

/-- Classification including all private slots and any hidden
randomness in the experiment. Neither condition refers to masks. -/
theorem optimal_iff :
    worst μ x a = optimum n ↔
      Optimal n μ x b (a Finset.univ) ∧
      ∀ i, Function.FactorsThrough (a {i}) (fun w => (a Finset.univ w,x i w)) := by
  constructor
  · intro opt
    have shared := e.optimal_iff_shared.mp
      (le_antisymm ((TwoReader.lower μ dec).trans_eq opt) (e.objective_lower _))
    refine ⟨shared,fun i => (private_cost μ dec i).2.mp ?_⟩
    have top := opt.le
    rw [worst,max_le_iff,max_le_iff] at top
    refine (private_cost μ dec i).1.antisymm ?_
    rw [e.singleton shared]
    cases i
    · exact top.1.1
    exact top.1.2
  rintro ⟨form,priv⟩
  have side (i : Bool) := (private_cost μ dec i).2.mpr (priv i)
  rw [← e.optimal_iff_shared.mpr form,worst,objective,side,side,TwoReader.info]
  congr 1
  linarith only [accounting μ a]

theorem strict_of_random {B : Finset Bool} (charged : B.Nonempty)
    (varies : ¬ Function.FactorsThrough (a B) (reports x)) :
    optimum n < worst μ x a := by
  refine lt_of_le_of_ne (e.lower dec) fun eq => ?_
  obtain ⟨form,priv⟩ := (e.optimal_iff dec).mp eq.symm
  let get := fun (i : Bool) (w : X × X) => if i then w.2 else w.1
  apply varies
  refine fixed_slot (x := get) (a := a) (form.fixed e) ?_ charged
  intro i w v h
  cases i
  · exact priv false h
  exact priv true h

end Experiment

end Rati.Condensation.NoisyParity.Refined

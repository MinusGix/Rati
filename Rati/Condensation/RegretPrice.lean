/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.DisclosureFloor
import Rati.Condensation.FittingKernel

/-!
# One record before the importance of the bills is known

Compare a single budget vector to the best cost for each
weighting chosen in hindsight. The worst loss is attained
by one of the three coalitions. Exact simulation makes its
minimax value an ordinary two-reader rate.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Histogram
open Real Set Rati.Learning Law ProbDist Function

open Experiment

variable {E F G X D : Type} [Fintype E] [Fintype F] [Fintype G] [Fintype D]
    {x : Bool → E → X} {K : Channel E D ℝ} {P : ProbDist E ℝ}
    {ν : Law F} {ρ : Law G} {p : F → E} {u : G → F} {d : G → D}
    {r : Option Bool → ℝ} {t v : ℝ}

def floorPrice (x : Bool → E → X) (K : Channel E D ℝ) (t : ℝ) (P : ProbDist E ℝ)
    (i : Option Bool) := weightedRate x K t (dirac i) P

/-- A weighting is shared across the candidate and its comparator.
The comparator alone may depend on that weighting. -/
def RegretAtMost (x : Bool → E → X) (K : Channel E D ℝ) (t : ℝ) (P : ProbDist E ℝ)
    (r : Option Bool → ℝ) (v : ℝ) : Prop :=
  ∀ w : ProbDist (Option Bool) ℝ, w.expect r ≤ weightedRate x K t w P + v

def regretPrice (x : Bool → E → X) (K : Channel E D ℝ) (P : ProbDist E ℝ) :=
  rate (augmented x Prod.fst Prod.snd) (K.joint P)

theorem joint_mass (h : ρ.Push ν u) (e : ν.mass p = P.prob) (k : h.observe d = onStates K p) :
    ρ.mass (fun w => (p (u w),d w)) = (K.joint P).prob := by
  classical
  funext z
  let f := fun a : E × D => if a = z then (1:ℝ) else 0
  have l : ρ.mass (fun w => (u w,d w)) = ((h.observe d).joint ν.p).prob :=
    funext fun w => (h.observe_mass d w.1 w.2).symm
  have j := expect_mass _ _ l (f ∘ Prod.map p id)
  rw [← Fitting.joint_score,k] at j
  have a : ρ.p.expect (fun w => f (p (u w),d w)) = (K.joint P).expect f := by
    rw [← Fitting.joint_score,← expect_mass _ _ e]
    exact j
  have b : (∑ i, if (p (u i),d i) = z then ρ.p i else 0) = K.joint P z := by
    simpa [f,expect,mul_ite] using a
  rw [← b,Law.mass]
  exact Finset.sum_congr rfl fun i _ => by
    by_cases b : (p (u i),d i) = z <;> simp [b]

theorem regret_mass (x : Bool → E → X) (h : ρ.Push ν u) (e : ν.mass p = P.prob)
    (k : h.observe d = onStates K p) :
    regretPrice x K P = singleRate ρ (augmented (fun i => x i ∘ p) u d) :=
  rate_mass (augmented x Prod.fst Prod.snd) ρ (fun w => (p (u w),d w)) (joint_mass h e k)

variable [Nonempty D]

theorem least_rate (x : Bool → E → X) (K : Channel E D ℝ) (a : 0 ≤ t)
    (w : ProbDist (Option Bool) ℝ) (P : ProbDist E ℝ) :
    IsLeast (w.expect '' profiles x K t P) (weightedRate x K t w P) := by
  obtain ⟨A,_,τ,z,e⟩ := realize P
  rw [profiles_mass _ _ _ _ _ e,weighted_mass _ _ _ _ _ _ e]
  exact least_weighted _ _ _ a _

theorem floor_le_budget (a : 0 ≤ t) (b : r ∈ profiles x K t P) :
    floorPrice x K t P ≤ r :=
  fun i => ((least_rate x K a (dirac i) P).2 ⟨r,b,rfl⟩).trans_eq (expect_dirac _ _)

theorem regret_iff (a : 0 ≤ t) :
    RegretAtMost x K t P r v ↔ r ≤ floorPrice x K t P + fun _ => v := by
  constructor
  · intro h i
    exact (expect_dirac i r).symm.trans_le (h (dirac i))
  intro b w
  obtain ⟨s,l,c⟩ := (least_rate x K a w P).1
  refine (w.expect_mono (b.trans (add_le_add (floor_le_budget a l) le_rfl))).trans_eq ?_
  simp only [Pi.add_def,expect_add,expect_const,c]

theorem floor_mass (x : Bool → E → X) (h : ρ.Push ν u) (e : ν.mass p = P.prob)
    (k : h.observe d = onStates K p) :
    floorPrice x K 0 P = disclosure (fun i => x i ∘ p) h d := by
  funext i
  rw [floorPrice,weighted_mass _ _ _ _ _ _ e,← k]
  have b := least_weighted ν (fun i => x i ∘ p) (h.observe d) le_rfl (dirac i)
  have a : (dirac i (R := ℝ)).expect = fun r => r i := funext (expect_dirac _)
  rw [a] at b
  exact b.unique (disclosure_axis _ h d i)

end Rati.Condensation.TwoReader.Histogram

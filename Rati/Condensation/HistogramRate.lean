/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.HistogramSupport
import Rati.Condensation.BlockZero
import Rati.Condensation.ShuffleTests
import Rati.Condensation.SilenceCriterion
import Rati.Condensation.FiniteSample

/-!
# The two-reader rate on the closed probability simplex

This version of the rate accepts empirical laws, which may have zeros.
It is invariant under splitting or removing letters of zero mass.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Histogram
open Real Set Rati.Learning Law ProbDist Function

open Filter Topology

variable {E F X : Type} [Fintype E] [Fintype F]

def rate (x : Bool → E → X) (q : ProbDist E ℝ) : ℝ :=
  limUnder atTop (fun n : ℕ =>
    Seed.value (words n x) (fun w => ∏ i, q (w i)) / (n : ℝ))

theorem rate_mass (x : Bool → E → X) (ρ : Law F) (e : F → E)
    {q : ProbDist E ℝ} (h : ρ.mass e = q.prob) :
    rate x q = singleRate ρ (fun i => x i ∘ e) := by
  have k (n : ℕ) : Seed.value (words n x) (fun w => ∏ i, q (w i)) =
      blockValue ρ (fun i => x i ∘ e) n := by
    have eq : (ρ.iid n).mass (word n e) = (fun w => ∏ i, q (w i)) := by
      funext w
      rw [iid_mass,h]
    rw [← eq,Seed.value_map]
    rfl
  simp only [rate,k]
  exact (block_limit ρ (fun i => x i ∘ e)).limUnder_eq

theorem rate_positive (x : Bool → E → X) (μ : Law E) : rate x μ.p = singleRate μ x :=
  rate_mass x μ id (funext μ.push_id)

theorem realize (q : ProbDist E ℝ) :
    ∃ (F : Type) (_ : Fintype F) (ρ : Law F) (e : F ↪ E), ρ.mass e = q.prob := by
  apply Seed.support
  refine ⟨⟨q.nonneg,q.le_one⟩,Set.mem_iInter.mpr fun i => ?_⟩
  cases i
  change Weighted.mass q.prob (fun _ => ()) () = 1
  simpa [Weighted.mass] using q.sum_eq_one

theorem rate_bounds (x : Bool → E → X) (q : ProbDist E ℝ) :
    rate x q ∈ Icc 0 (log (Fintype.card E)) := by
  obtain ⟨F,_,ρ,e,h⟩ := realize q
  rw [rate_mass x ρ e h]
  let y := fun i => x i ∘ e
  refine ⟨singleRate_nonneg _ _,(singleRate_le_best _ _).trans ((best_le_info _ _).trans ?_)⟩
  have a : ρ.H (y true) ≤ ρ.H (reports y) := ρ.H_mono fun _ _ l => congrArg Prod.snd l
  have b : ρ.H (y false) ≤ ρ.H e := ρ.H_mono fun _ _ l => congrArg (x false) l
  change info ρ y ≤ _
  rw [info,joint_reports]
  linarith only [a,b,ρ.H_card e]

theorem rate_empirical (x : Bool → E → X) {n : ℕ} [NeZero n] (w : Fin n → E) :
    rate x (Law.empirical w) = singleRate (position n) (fun i => x i ∘ w) := by
  classical
  apply rate_mass
  funext b
  simp [Law.empirical,Law.mass,position,ProbDist.map_apply]

end Rati.Condensation.TwoReader.Histogram

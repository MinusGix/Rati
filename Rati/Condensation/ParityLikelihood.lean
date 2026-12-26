/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ForecastLikelihood
import Rati.Condensation.ParityRefinedTable

/-!
# Recognize noisy parity from likelihood ratios alone
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Refined
open Real Set TwoReader Masks Words Law Rati.Learning

open Priority
variable {E X S : Type} [Fintype E] {n : Noise} {μ : Law E}
  {x : Bool → E → X} {b : E → Bool × Bool} {s : E → S}

/-- The same two-valued matrix from either reader's side. -/
theorem orient_ratio (k :
    ∀ w v, μ.likelihood (x false) (x true) w v = 4 * cell n (b w).1 (b v).2)
    (i : Bool) (w v : E) :
    μ.likelihood (x i) (x (!i)) w v =
      4 * cell n (Words.read i (b w)) (Words.read (!i) (b v)) := by
  cases i
  · exact k w v
  rw [likelihood_swap,Bool.not_true,k]
  simp [cell,Words.read,eq_comm]

/-- The two density ratios straddle one by the same nonzero amount.
Normalizing even a single column forces the row bit to be fair. -/
private theorem halves (n : Noise) (u : E → Bool) (c : Bool)
    (eq : μ.p.expect (fun w => 4 * cell n (u w) c) = 1) (j : Bool) :
    μ.mass u j = 1/2 := by
  have h := μ.mass_sum u
  rw [ProbDist.expect,← μ.group_on u Finset.univ (fun _ => Finset.mem_univ _)
    (fun t => 4 * cell n t c),Fintype.sum_bool] at eq
  rw [Fintype.sum_bool] at h
  apply (mul_right_cancel₀ (show 1 - 2*n.p ≠ 0 from by linarith [n.small]))
  cases c <;> cases j <;> norm_num [cell] at eq <;>
    nlinarith only [eq,h,congrArg (· * n.p) h]

/-- No entropy measurements or fairness test are needed. The full
pattern of density ratios already forces both properties. -/
theorem experiment_iff_likelihood
    (reads : ∀ i, Function.FactorsThrough (Words.read i ∘ b) (x i)) :
    Experiment n μ x b ↔
      ∀ w v, μ.likelihood (x false) (x true) w v = 4 * cell n (b w).1 (b v).2 := by
  constructor
  · intro e w v
    have den := mul_pos (μ.mass_pos (x false) w) (μ.mass_pos (x true) v)
    exact (div_eq_iff den.ne').mpr ((e.density w v).trans (mul_comm _ _))
  intro k
  let z := fun i => Words.read i ∘ b
  have iden : info μ x = info μ z := by
    apply (info_eq_iff_rows μ reads).mpr
    intro i w v h
    funext a
    rw [orient_ratio k,orient_ratio k,show Words.read i (b w) = Words.read i (b v) from h]
  have same := (info_eq_iff_likelihood μ reads).mp iden
  have half (i j) : μ.mass (z i) j = 1/2 := by
    obtain ⟨v⟩ := μ.nonempty
    apply halves n (z i) (Words.read (!i) (b v)) _ j
    exact (congrArg μ.p.expect (funext fun w => (orient_ratio k i w v).symm)).trans
      (μ.likelihood_mean _ _ _)
  have push : μ.Push (square n) b := by
    rintro ⟨l,r⟩
    have on (i j) : ∃ w, z i w = j :=
      (μ.mass_pos_iff _ _).mp (by rw [half]; norm_num)
    obtain ⟨w,rfl⟩ := on false l
    obtain ⟨v,rfl⟩ := on true r
    have eq : μ.likelihood (z false) (z true) w v = 4 * cell n (z false w) (z true v) := by
      rw [← same]
      exact k w v
    rw [likelihood,half,half] at eq
    change μ.mass b (z false w,z true v) / _ = _ at eq
    change _ = cell n (z false w) (z true v)
    rw [div_eq_iff (by norm_num)] at eq
    exact eq.trans (by ring)
  exact ⟨push,reads,(iden.trans ((info_pull push Words.read).trans (square_info n))).le⟩

end Rati.Condensation.NoisyParity.Refined

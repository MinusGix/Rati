/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.OptimalComponent
import Rati.Condensation.ConditionalPeak
import Rati.Condensation.ReferenceEntropy

/-!
# The peak information at an optimal forecast

Equality between the peak and the mean would make each
label equiprobable across all states where it is possible.
Those states fill a component, so neither report would gain
any information about the other.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

variable {E F S X : Type} [Fintype E] [Fintype F] {ν : Law F} {μ : Law E}
    {p : F → E} {s : F → S} {u v : F} {t : ℝ}
    {x : Bool → E → X}
open Function
open Local Rati.Math

variable [Nonempty E]

theorem log_ratio (h : ν.Push μ p) (s : F → S) (v : F) :
    -log (ν.mass s (s v)) - -log (ν.posterior s p (p v) (s v)) ≤
      peak μ (ν.posterior p s (s v)) := by
  have a : ν.posterior s p (p v) (s v) / ν.mass s (s v) =
      ν.posterior p s (s v) (p v) / μ.p (p v) := by
    rw [posterior,posterior,h (p v),div_right_comm]
    have k : ν.mass (fun w => (s w,p w)) (s v,p v) = ν.mass (fun w => (p w,s w)) (p v,s v) :=
      mass_congr fun _ => by simp [and_comm]
    rw [k]
  rw [neg_sub_neg,← log_div (ν.posterior_pos _ _ _).ne' (ν.mass_pos _ _).ne',a]
  exact log_le_log (div_pos (ν.posterior_pos _ _ _) (μ.pos _))
    ((le_finMax (fun z => ν.posterior p s (s v) z / μ.p z) (p v)).trans (le_max_right _ _))

theorem peak_average (h : ν.Push μ p) (s : F → S) :
    μ.H id - ν.given p s ≤ ν.p.expect (fun v => peak μ (ν.posterior p s (s v))) := by
  have m := ν.p.expect_mono (log_ratio h s)
  rw [ProbDist.expect_sub,← ν.given_log] at m
  have a : ν.H p = μ.H id := h.H id
  change ν.H s - ν.given s p ≤ _ at m
  rw [← a]
  exact le_trans (by linarith only [ν.given_swap s p]) m

theorem optimal_peak (h : ν.Push μ p) (r : 0 < singleRate μ x)
    (o : price x h s = singleRate μ x) :
    μ.H id - ν.given p s < ν.p.expect (fun v => peak μ (ν.posterior p s (s v))) := by
  refine (peak_average h s).lt_of_ne fun g => ?_
  have a : ν.H p = μ.H id := h.H id
  have b : ν.H s - ν.given s p = ν.p.expect (fun v => peak μ (ν.posterior p s (s v))) := by
    linarith only [ν.given_swap s p,a,g]
  rw [ν.given_log] at b
  change ν.p.expect (fun v => -log (ν.mass s (s v))) - _ = _ at b
  rw [← ProbDist.expect_sub] at b
  have k := ν.expect_tight (log_ratio h s) b
  have u (w v : F) (c : s w = s v) :
      ν.posterior s p (p w) (s v) = ν.posterior s p (p v) (s v) := by
    have j := k w
    have l := ν.posterior_pos s p w
    rw [c] at j l
    have e : log (ν.posterior s p (p w) (s v)) = log (ν.posterior s p (p v) (s v)) := by
      linarith only [j,k v]
    exact log_injOn_pos l (ν.posterior_pos s p v) e
  have d (i : S) (w v : F) (e : x false (p w) = x false (p v)) :
      ν.posterior s p (p w) i ≤ ν.posterior s p (p v) i := by
    rcases (ν.posterior_nonneg s i p (p w)).eq_or_lt with z|z
    · exact z.symm.trans_le (ν.posterior_nonneg _ _ _ _)
    obtain ⟨j,f,rfl⟩ := ν.posterior_hit s p w _ z
    obtain ⟨y,l,t⟩ := optimal_support h o false (u := j) (v := v) (by rwa [f])
    rw [← f,← l]
    exact (u y j t).symm.le
  have t : ν.given s p = ν.given s (x false ∘ p) :=
    ν.given_eq_of_read _ (fun _ _ e => congrArg (x false) e)
      (fun i w v e => le_antisymm (d i w v e) (d i v w e.symm))
  linarith only [t,(optimal_tie h o).1 false,r]

end Rati.Condensation.TwoReader.Experiment

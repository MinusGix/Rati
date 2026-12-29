/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.ParityAdaptiveLayer
import Rati.Condensation.ParityAdaptiveMean
import Rati.Condensation.ParityAdaptiveExact
import Rati.Condensation.ParityFittedLimit

/-!
# All relative error budgets with the noise unknown

One deterministic table per block length and requested error
fraction. Both forecasters use the public file alone. The file
retains the entire statistical experiment for the noise, and the
two individual readers recover even their private masks.

The overhead is uniform in the noise, the fraction and both
mask laws. At zero error the identity table has zero overhead
by `verbatim`.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Adaptive
open Real Set TwoReader Masks Rati.Learning Law ProbDist
open Fitted Universal Masks.Frozen

open Filter

variable {n : ℕ} {c : ℝ}

def allowance (n : ℕ) := 4.43 + 4 * log (n+1:ℝ)

theorem allowance_eq (n : ℕ) : allowance n = Fitted.bound n + 1 := by
  rw [allowance,Fitted.bound]
  ring

theorem above_half (hn : 0 < n) (hc : c ∈ Ioc (1 / 2 : ℝ) 1) :
    ∃ s : Input n → Input n, Meets s c (allowance n) := by
  obtain ⟨s,b⟩ := fraction (c:=c) hn (curve c) (fun _ hu => layer hn hc hu)
  refine ⟨s,fun {_ _} _ _ μ ν => ⟨supplies s μ ν,raw_decodes _ _,fun x => ?_⟩⟩
  obtain ⟨u,h⟩ := b x
  have ht : c*x.p ∈ Ioc (0 : ℝ) x.p :=
    ⟨mul_pos (by linarith only [hc.1]) x.pos,mul_le_of_le_one_left x.pos.le hc.2⟩
  refine ⟨h,above s μ ν x hn ht.1 h,(under s μ ν x ht h u).trans ?_⟩
  have k := average x hn hc
  rw [at_noise x hc] at k
  rw [allowance]
  linarith only [k,fee_bound n]

/-- At every positive fraction the unrestricted asymptotic
price is strictly below our finite cost. The difference is
at most 4.43 + 4 log(n+1) nats for the entire block. -/
theorem all_fractions (hn : 0 < n) (hc : c ∈ Ioc (0 : ℝ) 1) :
    ∃ s : Input n → Input n, Meets s c (allowance n) := by
  rcases le_or_gt c (1/2) with l|l
  · obtain ⟨s,b⟩ := fitted hn (show c ∈ Ioc (0 : ℝ) (1 / 2) from ⟨hc.1,l⟩)
    exact ⟨s,b.mono (by rw [allowance_eq]; linarith only)⟩
  exact above_half hn ⟨l,hc.2⟩

theorem small {ε : ℝ} (he : 0 < ε) : ∀ᶠ n : ℕ in atTop, allowance n < n * ε := by
  filter_upwards [Fitted.small (half_pos he)] with n h
  rw [allowance_eq,Fitted.bound]
  rw [Fitted.bound] at h
  linarith only [h,log_nonneg (show (1:ℝ) ≤ n+1 by simp)]

theorem uniform {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ c ∈ Ioc (0 : ℝ) 1,
      ∃ s : Input n → Input n, Meets s c (n*ε) := by
  filter_upwards [small he,eventually_gt_atTop 0] with n h hn
  intro c hc
  obtain ⟨s,b⟩ := all_fractions hn hc
  exact ⟨s,b.mono h.le⟩

theorem thousand (hc : c ∈ Ioc (0 : ℝ) 1) :
    ∃ s : Input 1000 → Input 1000, Meets s c 32.1 := by
  obtain ⟨s,b⟩ := all_fractions (n:=1000) (by decide) hc
  refine ⟨s,b.mono ?_⟩
  rw [allowance]
  norm_num
  linarith only [thousand_fee]

end Rati.Condensation.NoisyParity.Words.Adaptive

/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RatiSLT.FollowupResidual
import RatiSLT.FlipLikelihood

/-!
# The effect on limiting posterior odds of one late action

After a finite prefix the signal amplitude is fixed. Flipping action
m gives an observable, exactly computable shift in the log odds.
With finite evidence the same identity holds at infinite time.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning MeasureTheory Set Filter BinaryEvidence
open Channel JointOverlap
open scoped Topology

open Real (log)
variable {Θ : Type} [Fintype Θ] {k m : ℕ} {π : ProbDist Θ ℝ}
  (F : Θ → ProbePlan) (d : Row k → Θ → ℝ) (r : ℕ → ℝ)

def logOdds (i j : Θ) (p : ProbDist Θ ℝ) := log (p i) - log (p j)

theorem logOdds_record (p : ∀ i, 0 < π i) (i j : Θ) (s : Stream) (n : ℕ) :
    logOdds i j (recordPosterior π F (fun _ => 1) s n) =
      logOdds i j π + (log ((F i).law 1 n (history coord n s)) -
        log ((F j).law 1 n (history coord n s))) := by
  have l := record_marginal_pos F (fun _ => 1) (p i) (history coord n s)
  have e (t : Θ) :
      log (recordPosterior π F (fun _ => 1) s n t) =
        log (π t) + log ((F t).law 1 n (history coord n s)) -
          log ((recordChannel F (fun _ => 1) n).marginal π (history coord n s)) := by
    rw [recordPosterior, reversal_of_pos l, posterior_apply]
    have a : 0 < recordChannel F (fun _ => 1) n t (history coord n s) := (F t).law_pos 1 _
    rw [Real.log_div (mul_pos (p t) a).ne' l.ne', Real.log_mul (p t).ne' a.ne']
    rfl
  rw [logOdds, e, e, logOdds]
  ring

theorem toggle_odds (p : ∀ i, 0 < π i) (i j : Θ) (s : Stream) (a : k ≤ m)
    {n : ℕ} (b : m < n) :
    let H := followupFamily F (fixed r) d
    let f := fun z => logOdds i j (recordPosterior π H (fun _ => 1) z n)
    f (toggle m s) - f s =
      -2 * sign (s m) * r m * (d (history coord k s) i - d (history coord k s) j) := by
  let H := followupFamily F (fixed r) d
  have h (t) := toggle_log_law (H t) (fixed_after (F t) r (fun y => d y t) s a) b
  have u (t) : (H t).setting s m = r m * d (history coord k s) t :=
    followup_after _ (fixed r) _ a _
  dsimp only
  rw [logOdds_record _ p, logOdds_record _ p]
  have l := h i
  have v := h j
  rw [u] at l v
  linarith only [l, v]

variable {r}
  (b : (fixed r).Bounded) (g : ∀ s, ¬ (fixed r).Growing coord s)

include b g

theorem logOdds_limit (p : ∀ i, 0 < π i) (z i j : Θ) :
    let H := followupFamily F (fixed r) d
    ∀ᵐ s ∂streamLaw 0, Tendsto (fun n => logOdds i j (recordPosterior π H (fun _ => 1) s n))
      atTop (𝓝 (logOdds i j (limitPosterior π H (fun _ => 1) z (p z) s))) := by
  intro H
  apply (followup_fair b g (F z) (fun a => d a z) _).mp
  filter_upwards [ae_recordPosterior H (fun _ => 1) (p z)] with s hs
  have a (t) := (hs.2 t).mpr ⟨p t, followup_all b g _ _ _ _ _⟩
  have e (t) := (tendsto_pi_nhds.mp hs.1 t).log (a t).ne'
  exact (e i).sub (e j)

theorem toggle_limit (p : ∀ i, 0 < π i) (z i j : Θ) :
    let H := followupFamily F (fixed r) d
    let f := fun s => logOdds i j (limitPosterior π H (fun _ => 1) z (p z) s)
    ∀ᵐ s ∂streamLaw 0, ∀ m ≥ k, f (toggle m s) - f s =
      -2 * sign (s m) * r m * (d (history coord k s) i - d (history coord k s) j) := by
  intro H f
  have t := logOdds_limit F d b g p z i j
  filter_upwards [t, ae_all_iff.mpr fun m => (toggle_fair m).quasiMeasurePreserving.ae t]
    with s hs e m a
  refine tendsto_nhds_unique ((e m).sub hs) (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_gt_atTop m] with n hn
  exact (toggle_odds F d r p i j s a hn).symm

end Rati.SLT.DiscountProbe.ProbePlan

/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityNoiseTail
import Rati.Condensation.ParityScreen
import Rati.Condensation.ParityScan

/-!
# From an ordered sample to the private-mask decision

The same rational covariance search works on individual observations
of unit weight. A wrong definite answer has probability at most
two to the power minus k. The guarantee assumes the population is
a noisy parity refinement.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Refined.Fit
open Real Set TwoReader Masks Words Law Rati.Learning

variable {E X : Type} [Fintype E] {n : Noise} {μ : Law E} {x : Bool → E → X}
  {b : E → Bool × Bool}
variable [Fintype X]
variable {N : ℕ} [NeZero N]

/-- Any procedure returning the exact fitted noise has the guarantee.
Only one of the two directions can be wrong on the fixed population. -/
theorem Window.screen_error (W : Window) (e : Experiment n μ x b) (k : ℕ)
    (v : (Fin N → E) → ℚ)
    (h : ∀ w, ∃ c, Best (table x w) c ∧ level (table x w) c = (v w : ℝ)) :
    (μ.iid N).chance (fun w => ¬ (W.screen (Fintype.card X) N k (v w)).valid n) ≤
      1 / 2^k := by
  let bad := fun w => ¬ (W.screen (Fintype.card X) N k (v w)).valid n
  by_cases some : ∃ w, bad w
  · obtain ⟨w,hw⟩ := some
    by_cases helps : Helps n
    · have unit := radius_unit (W.false_stop helps hw).1
      refine le_trans ?_ ((noise_tail N e unit).trans (stop_price _ _ _))
      apply chance_mono
      intro u no
      obtain ⟨c,top,eq⟩ := h u
      refine ⟨c,top,?_⟩
      rw [eq,abs_sub_comm]
      exact (W.false_stop helps no).2.trans (le_abs_self _)
    have unit := radius_unit (W.false_gain helps hw).1
    refine le_trans ?_ ((overestimate N e unit).trans (gain_price _ _))
    apply chance_mono
    intro u no
    obtain ⟨c,top,eq⟩ := h u
    refine ⟨c,top,?_⟩
    rw [eq]
    exact (W.false_gain helps no).2
  rw [(μ.iid N).chance_zero (not_exists.mp some)]
  positivity

theorem screen_error (e : Experiment n μ x b) (k : ℕ)
    (v : (Fin N → E) → ℚ)
    (h : ∀ w, ∃ c, Best (table x w) c ∧ level (table x w) c = (v w : ℝ)) :
    (μ.iid N).chance (fun w => ¬ (screen (Fintype.card X) N k (v w)).valid n) ≤
      1 / 2^k :=
  fixed.screen_error e k v h

/-- Each sample position contributes one count. -/
def ones (N : ℕ) : Weights (Fin N) := ⟨fun _ => 1,fun _ => by norm_num⟩

def inputs (z : Fin N → X × X) (i : Bool) (j : Fin N) := if i then (z j).2 else (z j).1

omit [Fintype E] in
theorem sample_table (x : Bool → E → X) (w : Fin N → E) :
    observed (ones N).law (inputs (reports x ∘ w)) = table x w := by
  classical
  have eq : (ones N).law.p = (ProbDist.uniform (R := ℝ)) := by
    ext j
    simp [Weights.law,ones]
  unfold observed table empirical
  rw [eq,show reports (inputs (reports x ∘ w)) = reports x ∘ w from rfl]
  congr 1
  exact Subsingleton.elim _ _

variable [DecidableEq X]

def fitNoise (z : Fin N → X × X) := (ones N).fittedNoise (inputs z)

def assess (k : ℕ) (z : Fin N → X × X) :=
  screen (Fintype.card X) N k (fitNoise z)

omit [Fintype E] in
theorem sample_fit (x : Bool → E → X) (w : Fin N → E) {f : X → Bool}
    (h : f ∈ (ones N).winners (inputs (reports x ∘ w))) :
    let c := (ones N).complete (inputs (reports x ∘ w)) f
    Best (table x w) c ∧ level (table x w) c = (fitNoise (reports x ∘ w) : ℝ) := by
  have b := (ones N).winner (inputs (reports x ∘ w)) h
  rw [sample_table] at b
  exact b

theorem assess_error (e : Experiment n μ x b) (k : ℕ) (N : ℕ) [NeZero N] :
    (μ.iid N).chance (fun w => ¬ (assess k (reports x ∘ w)).valid n) ≤ 1 / 2^k := by
  apply screen_error e k (fun w => fitNoise (reports x ∘ w))
  intro w
  obtain ⟨f,good⟩ := (ones N).winner_exists (inputs (reports x ∘ w))
  exact ⟨_,sample_fit x w good⟩

end Rati.Condensation.NoisyParity.Refined.Fit

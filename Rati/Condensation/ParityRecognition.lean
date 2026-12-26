/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityLikelihood

/-!
# Recover both bits and the noise from the unlabeled report law
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Refined
open Real Set TwoReader Masks Words Law Rati.Learning

open Priority
variable {E X S : Type} [Fintype E] {n : Noise} {μ : Law E}
  {x : Bool → E → X} {b : E → Bool × Bool} {s : E → S}

/-- Read the sign of the difference between the joint probability and
the product of the marginals. The worlds need not be the same. -/
def above (μ : Law E) (x : Bool → E → X) (w v : E) :=
  decide (1 < μ.likelihood (x false) (x true) w v)

/-- Fix the reference column as bit one. Use a single row and column
to name both partitions in the same orientation. -/
def recover (μ : Law E) (x : Bool → E → X) (r w : E) : Bool × Bool :=
  (above μ x w r,decide (above μ x r w = above μ x r r))

def estimate (μ : Law E) (x : Bool → E → X) (r : E) :=
  (1 - |μ.likelihood (x false) (x true) r r - 1|) / 2

def orientBy (k : Bool) (z : Bool × Bool) : Bool × Bool :=
  (decide (z.1 = k),decide (z.2 = k))

theorem recover_local (μ : Law E) (x : Bool → E → X) (r : E) (i) :
    Function.FactorsThrough (Words.read i ∘ recover μ x r) (x i) := by
  intro w v h
  cases i
  · change above μ x w r = above μ x v r
    exact congrArg (fun t : ℝ => decide (1 < t))
      (show μ.likelihood (x false) (x true) w r = μ.likelihood (x false) (x true) v r by
        rw [likelihood,likelihood,h])
  have e : above μ x r w = above μ x r v :=
    congrArg (fun t : ℝ => decide (1 < t))
      (show μ.likelihood (x false) (x true) r w = μ.likelihood (x false) (x true) r v by
        rw [likelihood,likelihood,h])
  simp [recover,Words.read,e]

/-- An exact test on the given table, with no latent variables
or entropy comparisons. -/
def Pattern (n : Noise) (μ : Law E) (x : Bool → E → X) (r : E) :=
  ∀ w v, μ.likelihood (x false) (x true) w v =
    4 * cell n (recover μ x r w).1 (recover μ x r v).2

namespace Experiment

variable (e : Experiment n μ x b)
include e

theorem ratio (w v : E) :
    μ.likelihood (x false) (x true) w v = 4 * cell n (b w).1 (b v).2 :=
  (experiment_iff_likelihood e.reads).mp e w v

theorem forecast_iff (i : Bool) (w v : E) :
    forecast μ x i w = forecast μ x i v ↔ Words.read i (b w) = Words.read i (b v) := by
  rw [forecast,forecast,← μ.likelihood_row_iff]
  have d := orient_ratio e.ratio i
  constructor
  · intro h
    have a := congrFun h w
    rw [d,d] at a
    generalize Words.read i (b w) = l, Words.read i (b v) = r,
      Words.read (!i) (b w) = c at *
    cases l <;> cases r <;> cases c <;> first | rfl | norm_num [cell] at a; linarith [n.small]
  intro h
  funext z
  rw [d,d,h]

theorem noise (r : E) : estimate μ x r = n.p := by
  rw [estimate,e.ratio,cell]
  split
  · rw [abs_of_pos (by linarith [n.small])]
    ring
  rw [abs_of_neg (by linarith [n.small])]
  ring

theorem sign (w v : E) : above μ x w v = decide ((b w).1 = (b v).2) := by
  unfold above
  apply decide_eq_decide.mpr
  rw [e.ratio,cell]
  split <;> constructor <;> intro h <;> first | assumption | linarith [n.small] | contradiction

theorem recovered (r w : E) : recover μ x r w = orientBy (b r).2 (b w) := by
  rw [recover,e.sign,e.sign,e.sign]
  rcases b r with ⟨_|_,_|_⟩ <;> rcases b w with ⟨_|_,_|_⟩ <;> rfl

theorem pattern (r : E) : Pattern n μ x r := by
  intro w v
  rw [e.ratio,e.recovered,e.recovered]
  rcases b r with ⟨_,_|_⟩ <;> rcases b w with ⟨_|_,_⟩ <;>
    rcases b v with ⟨_,_|_⟩ <;> rfl

/-- Two noisy parity presentations on the same reports agree on
the noise and differ by at most one simultaneous bit flip. -/
theorem identify {m : Noise} {c : E → Bool × Bool} (h : Experiment m μ x c) :
    n.p = m.p ∧ ∃ k, ∀ w, b w = orientBy k (c w) := by
  obtain ⟨r⟩ := μ.nonempty
  refine ⟨(e.noise r).symm.trans (h.noise r),decide ((b r).2 = (c r).2),fun w => ?_⟩
  have eq := (e.recovered r w).symm.trans (h.recovered r w)
  generalize (b r).2 = l, (c r).2 = t, b w = a, c w = d at *
  revert eq
  cases l <;> cases t <;> rcases a with ⟨_|_,_|_⟩ <;> rcases d with ⟨_|_,_|_⟩ <;> decide

end Experiment

theorem recognize (n : Noise) (μ : Law E) (x : Bool → E → X) (r : E) :
    (∃ b, Experiment n μ x b) ↔ Pattern n μ x r := by
  constructor
  · rintro ⟨_,e⟩
    exact e.pattern r
  exact fun k => ⟨_,(experiment_iff_likelihood (recover_local μ x r)).mpr k⟩

end Rati.Condensation.NoisyParity.Refined

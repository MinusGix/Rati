/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.Check
import Rati.Condensation.ParityRecognition

/-!
# An exact rational decision procedure for noisy parity
-/

noncomputable section
namespace Rati.Condensation.Weights
open NoisyParity NoisyParity.Masks NoisyParity.Refined

variable {E X : Type} [Fintype E] [DecidableEq X] (t : Weights E)
  (x : Bool → E → X)

/-- The density relative to the independent marginals, calculated
from unnormalized rational weights. Only the row of w and column of v matter. -/
def ratio (w v : E) : ℚ :=
  let f := fun u => decide (x false u = x false w)
  let g := fun u => decide (x true u = x true v)
  t.count (fun u => f u && g u) * t.count (fun _ => true) / (t.count f * t.count g)

/-- Infer the only possible noise from one occupied cell. -/
def noise (r : E) : ℚ := (1 - |t.ratio x r r - 1|) / 2

/-- Name the two classes of rows and columns with a common orientation. -/
def bits (r w : E) : Bool × Bool :=
  (decide (1 < t.ratio x w r),decide (decide (1 < t.ratio x r w) = decide (1 < t.ratio x r r)))

/-- Check the entire rectangular table, including missing cells.
A row in the input stands for one world, with possible repetitions. -/
def parity (r : E) : Bool :=
  let p := t.noise x r
  decide (0 < p ∧ p < 1/2 ∧ ∀ w v, t.ratio x w v =
    2 * (if (t.bits x r w).1 = (t.bits x r v).2 then 1 - p else p))

variable [Nonempty E]

theorem ratio_eq (w v : E) :
    (t.ratio x w v : ℝ) = t.law.likelihood (x false) (x true) w v := by
  let f := fun u => decide (x false u = x false w)
  let g := fun u => decide (x true u = x true v)
  rw [Law.likelihood,t.mass_count _ _ (fun u => f u && g u) (by simp [f,g]),
    t.mass_count _ _ f (by simp [f]),t.mass_count _ _ g (by simp [g])]
  have a : (t.count (fun _ => true) : ℝ) = ∑ u, (t.weight u : ℝ) := by simp [count]
  change ((t.count (fun u => f u && g u) * t.count (fun _ => true) /
    (t.count f * t.count g) : ℚ) : ℝ) = _
  rw [Rat.cast_div,Rat.cast_mul,Rat.cast_mul,a]
  have h := t.total_pos.ne'
  field_simp

theorem noise_eq (r : E) : (t.noise x r : ℝ) = estimate t.law x r := by
  simp [noise,estimate,ratio_eq]

theorem bits_eq (r : E) : t.bits x r = recover t.law x r := by
  have step (w v : E) : decide (1 < t.ratio x w v) = above t.law x w v := by
    apply decide_eq_decide.mpr
    rw [← ratio_eq]
    norm_cast
  funext w
  simp only [bits,recover,step]

private theorem check_iff (r : E) :
    t.parity x r ↔ 0 < estimate t.law x r ∧ estimate t.law x r < 1/2 ∧
      ∀ w v, t.law.likelihood (x false) (x true) w v =
        2 * (if (recover t.law x r w).1 = (recover t.law x r v).2 then
          1 - estimate t.law x r else estimate t.law x r) := by
  simp only [parity,decide_eq_true_eq,bits_eq]
  refine and_congr ?_ (and_congr ?_ (forall_congr' fun w => forall_congr' fun v => ?_))
  · rw [← noise_eq]; norm_cast
  · rw [← Rat.cast_lt (K := ℝ)]; push_cast; rw [noise_eq]
  rw [← Rat.cast_inj (α := ℝ)]
  push_cast
  rw [ratio_eq]
  split <;> push_cast <;> rw [noise_eq]

/-- A positive answer produces both the noise and a specific
presentation on the given reports. -/
theorem parity_sound (r : E) (ok : t.parity x r) :
    ∃ n : Noise, n.p = (t.noise x r : ℝ) ∧ Experiment n t.law x (t.bits x r) := by
  obtain ⟨lo,hi,h⟩ := (t.check_iff x r).mp ok
  refine ⟨⟨_,lo,hi⟩,(t.noise_eq x r).symm,?_⟩
  rw [bits_eq,experiment_iff_likelihood (recover_local _ _ _)]
  intro w v
  rw [h,cell]
  ring

/-- Exact decision procedure for membership in the noisy parity family.
The reference world is arbitrary. -/
theorem parity_iff (r : E) :
    t.parity x r ↔ ∃ n b, Experiment n t.law x b := by
  constructor
  · intro h
    obtain ⟨n,_,e⟩ := t.parity_sound x r h
    exact ⟨n,_,e⟩
  rintro ⟨n,b,e⟩
  rw [check_iff,e.noise r]
  refine ⟨n.pos,n.small,fun w v => ?_⟩
  rw [e.pattern r w v,cell]
  ring

end Rati.Condensation.Weights

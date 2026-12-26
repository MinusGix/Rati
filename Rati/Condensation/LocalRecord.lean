/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ConditionalCharge

/-!
# The size of a local message

A message computed from one observation can save at most the original
mutual information when coded with the other observation as side information.
An entropy cap therefore forces a frequent label, regardless of the alphabet.
-/

noncomputable section
namespace Rati.Condensation.Law
open Real Rati.Learning

variable {E S X Y : Type} [Fintype E] (μ : Law E)

/-- One of the observed messages has surprise at most the mean. -/
theorem exists_surprise_le (s : E → S) : ∃ e, -log (μ.mass s (s e)) ≤ μ.H s := by
  have ne : Nonempty E := by by_contra! empty; simpa using μ.p.sum_eq_one
  obtain ⟨e,_,h⟩ := Finset.univ.exists_min_image (fun w => -log (μ.mass s (s w)))
    Finset.univ_nonempty
  have b : μ.p.expect (fun _ => -log (μ.mass s (s e))) ≤ μ.H s :=
    μ.p.expect_mono (g := fun w => -log (μ.mass s (s w))) (fun w => h w (Finset.mem_univ _))
  exact ⟨e,(ProbDist.expect_const _ _).symm.trans_le b⟩

theorem half_mass {s : E → S} (h : μ.H s ≤ log 2) : ∃ z, 1/2 ≤ μ.mass s z := by
  obtain ⟨i,hi⟩ := μ.exists_surprise_le s
  refine ⟨s i,(log_le_log_iff (by norm_num) (μ.mass_pos s i)).mp ?_⟩
  rw [one_div,log_inv]
  linarith only [h,hi]

/-- Data processing in the form needed for a local message. -/
theorem local_gain {s : E → S} {x : E → X} (y : E → Y)
    (localMap : Function.FactorsThrough s x) :
    μ.H s - μ.given s y ≤ μ.H x + μ.H y - μ.H (fun w => (x w,y w)) := by
  have h := μ.given_le y localMap
  have i := μ.given_swap x y
  rw [given] at i
  linarith only [h,i,μ.given_swap s y]

end Rati.Condensation.Law

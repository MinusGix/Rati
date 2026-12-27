/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityDialogueTest

/-!
# Certified signs at the change of reply
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Dialogue
open Real Set Priority Priority.Diagonal TwoReader

open Rati.Condensation.Bracket

def lowP : ℚ := 0.095376534502827770
def highP : ℚ := 0.095376534502827774
private def q₁ : ℚ := 0.1997257767832998083
private def r₁ : ℚ := 0.2718865172556825401
private def q₂ : ℚ := 0.1997257767832998138
private def r₂ : ℚ := 0.2718865172556825460

private theorem full_estimate {n : Noise} {p q : ℚ} (e : n.p = p) (h : q ∈ Ioo (0 : ℚ) 1) :
    Holds (scale (1-q/2) (Bracket.binary p)) (Priority.left n.p q 1) := by
  rw [bit_reply,e]
  have k := (binary_spec (Trial.noise_mem e)).scale
    (show 0 ≤ 1-q/2 by linarith only [h.2])
  push_cast at k
  exact k

theorem low_test {n : Noise} (e : n.p = lowP) : gap n < 0 := by
  have x : q₁ ∈ Ioo (0 : ℚ) 1 := by decide +kernel
  have y : r₁ ∈ Ioo (0 : ℚ) 1 := by decide +kernel
  obtain ⟨a,b,j,_⟩ := Trial.cost_estimates e x y
  have u := full_estimate e x
  apply negative_test n (by rw [e]; norm_num [lowP])
    (q := q₁) (r := r₁) (by norm_num [q₁]) (Trial.unit y)
  · rw [e] at u ⊢
    exact u.lt b (by decide +kernel)
  · rw [e]
    exact b.lt a (by decide +kernel)
  rw [e]
  exact b.lt j (by decide +kernel)

theorem high_test {n : Noise} (e : n.p = highP) : 0 < gap n := by
  have x : q₂ ∈ Ioo (0 : ℚ) 1 := by decide +kernel
  have y : r₂ ∈ Ioo (0 : ℚ) 1 := by decide +kernel
  obtain ⟨a,b,j,_⟩ := Trial.cost_estimates e x y
  have u := full_estimate e x
  apply positive_test n (r := r₂) (Trial.unit x) (by norm_num [r₂])
  · rw [e] at u ⊢
    exact b.lt u (by decide +kernel)
  · rw [e]
    exact a.lt b (by decide +kernel)
  rw [e]
  exact j.lt b (by decide +kernel)

end Rati.Condensation.NoisyParity.Masks.Dialogue

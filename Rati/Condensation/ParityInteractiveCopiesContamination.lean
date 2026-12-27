/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveCopiesSimulation

/-!
# Partial trust in the noisy-pair law
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive.Copies
open Real Set Priority Priority.Diagonal TwoReader

open Rati.Learning
namespace Uncertain

/-- Keep a fraction 1-c of the noisy-pair prior. The remaining
mass c can be assigned by any distribution on the two bits. -/
def contamination (n : Noise) (c : ℝ) : Priors :=
  {w | ∃ u : ProbDist (Bool × Bool) ℝ, ∀ z, w z = (1-c) * (square n).p z + c * u z}

def total (c : ℝ) := (1+c)/2

def disagreement (n : Noise) (c : ℝ) := (1-c) * (n.p/2) + c

variable {n : Noise} {i : Binary.Report} {c : ℝ}

theorem contaminated (n : Noise) (i : Binary.Report) (h : c ∈ Icc (0 : ℝ) 1) :
    Range n i (contamination n c) (total c) (disagreement n c) := by
  have x := h.1
  have y := h.2
  have z := n.pos
  have l := n.small
  have e : (square n).p (i.1, i.1) = (1-n.p)/2 := by simp [square,cell]
  have f : (square n).p (i.1, !i.1) = n.p/2 := by cases i.1 <;> simp [square,cell]
  have r (u : ProbDist (Bool × Bool) ℝ) : u (i.1, i.1) + u (i.1, !i.1) ≤ 1 := by
    have g := Finset.single_le_sum
      (f := fun b : Bool => ∑ a, u (b,a))
      (fun _ _ => Finset.sum_nonneg fun _ _ => u.nonneg _) (Finset.mem_univ i.1)
    rw [← Fintype.sum_prod_type,u.sum_eq_one] at g
    cases o : i.1 <;> simpa [o,Fintype.sum_bool,add_comm] using g
  refine ⟨by unfold total; positivity,?_,?_,?_,?_,?_⟩
  · unfold total disagreement
    nlinarith only [x,mul_nonneg x (show 0 ≤ 1-n.p by linarith only [l])]
  · unfold total disagreement
    nlinarith only [mul_nonneg (sub_nonneg.mpr y) (show 0 ≤ 1-n.p by linarith only [l])]
  · rintro w ⟨u,t⟩
    rw [t,t,e,f,total]
    linarith only [mul_le_mul_of_nonneg_left (r u) x]
  · rintro w ⟨u,t⟩
    rw [t,f,disagreement]
    exact add_le_add_right (mul_le_of_le_one_right x (u.le_one _)) _
  intro a h
  let b := a - (1-c) * (n.p/2)
  have p : 0 ≤ b := by
    unfold b
    unfold total at h
    linarith only [h.1,mul_nonneg x z.le]
  have q : b ≤ c := by
    unfold b
    unfold disagreement at h
    linarith only [h.2]
  have k : c * (b/c) = b := by
    rcases x.eq_or_lt with g|g
    · rw [← g,zero_mul]
      exact p.antisymm (q.trans_eq g.symm)
    exact mul_div_cancel₀ _ g.ne'
  let u : ProbDist (Bool × Bool) ℝ := ProbDist.mix (b/c) (div_nonneg p x)
    (div_le_one_of_le₀ q x) (ProbDist.dirac (i.1, i.1)) (ProbDist.dirac (i.1, !i.1))
  refine ⟨ProbDist.mix c x y (square n).p u,⟨u,fun _ => rfl⟩,?_,?_⟩
  · have t : u (i.1, i.1) = 1-b/c := by simp [u,ProbDist.dirac]
    rw [ProbDist.mix_apply,e,t,mul_sub,k,total]
    unfold b
    ring
  have t : u (i.1, !i.1) = b/c := by simp [u,ProbDist.dirac]
  rw [ProbDist.mix_apply,f,t,k]
  unfold b
  ring

end Uncertain

end Rati.Condensation.NoisyParity.Masks.Interactive.Copies

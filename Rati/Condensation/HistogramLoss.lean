/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.HistogramBias

/-!
# A constant bound on total leakage at the individual positions

Losing a histogram costs at most the size of the state and
target product alphabet minus one, summed over all positions.
The fine signal alphabet does not occur in this bound.
-/

noncomputable section
namespace Rati.Condensation.Law
open Real Set Rati.Learning

variable {F E D : Type} [Fintype F] [Fintype E] [Fintype D]
  (ν : Law F) (z : F → E) (t : F → D) {n : ℕ}

def alphabetLoss (N d : ℕ) : ℝ := N * (d:ℝ) - 1

theorem histogram_loss (i : Fin n) :
    n * (ν.given z t - (ν.iid n).given (fun w => z (w i))
      (fun w => (word n t w,counts n w))) ≤ alphabetLoss (Fintype.card E) (Fintype.card D) := by
  rw [given_coarse_counts]
  cases n with
  | zero => exact Fin.elim0 i
  | succ k =>
    let x := fun a => (z a,t a)
    let ρ := ν.iid (k+1)
    let s := counts (E := F) (k+1)
    let u := fun w : Fin (k+1) → F => z (w i)
    let v := fun w : Fin (k+1) → F => t (w i)
    have m : ρ.given (fun w => x (w 0)) s = ρ.given (fun w => x (w i)) s := by
      have a := (ν.iid_perm (Equiv.swap 0 i)).given (fun w => x (w 0)) s
      symm
      have r : s ∘ (fun w => w ∘ Equiv.swap 0 i) = s := funext fun _ => counts_perm _ _
      rw [r] at a
      simpa only [Function.comp_def,Equiv.swap_apply_left] using a
    have b : ρ.given (fun w => x (w i)) s =
        ρ.given u (fun w => (v w,s w)) + ρ.given v s := by
      have a : ρ.H (fun w => (x (w i),s w)) = ρ.H (fun w => (u w,v w,s w)) :=
        ρ.H_congr (by simp [u,v,x,and_assoc])
      unfold given
      rw [a]
      ring
    have a : ρ.given v s ≤ ν.H t :=
      (ρ.given_le_H v s).trans_eq ((ν.iid_at _ i).H t)
    have e : ν.given z t - ρ.given u (fun w => (v w,s w)) ≤
        ν.H x - ρ.given (fun w => x (w 0)) s := by
      rw [m,b,show ν.given z t = ν.H x - ν.H t from rfl]
      linarith only [a]
    refine (mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (k+1))).trans ?_
    simpa only [alphabetLoss,Fintype.card_prod,Nat.cast_mul] using ν.histogram_bias x k

theorem sum_histogram_loss [NeZero n] :
    n * ν.given z t - alphabetLoss (Fintype.card E) (Fintype.card D) ≤
      ∑ i : Fin n, (ν.iid n).given (fun w => z (w i))
        (fun w => (word n t w,counts n w)) := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => ν.histogram_loss z t (n := n) i
  simp only [← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul] at h
  linarith only [le_of_mul_le_mul_left h (Nat.cast_pos.mpr (NeZero.pos n))]

end Rati.Condensation.Law

/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.DivergenceRefinement
import Rati.Condensation.ParityRigidityStability
import Rati.Condensation.BinaryPrediction

/-!
# Reading a latent orientation from either side

The closer spike is computed from the full history. If a reader
loses little conditional entropy by seeing only its own past, the
reader can predict this orientation too.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Latent
open Real Set TwoReader Masks Rati.Learning Law Law.Local Words.Order Rigidity

open Relative

variable (p : Noise) {F S T U Y : Type} [Fintype F] {ν : Law F}
    {n r : ℕ} {z : F → Fin n → State} {s : F → S} {t : F → T}
    {x : F → State} {A : Finset (Fin n)} {i : Fin n} {C ε δ : ℝ}

def label (ν : Law F) (x : F → State) (s : F → S) (a : S) :=
  closest p (ν.posterior x s a)

def bit (ν : Law F) (x : F → State) (s : F → S) :=
  label p ν x s ∘ s

theorem label_loss (m : LossBound p C) (ν : Law F) (x : F → State) (s : F → S) :
    ν.p.expect (fun v => divergence (ν.posterior x s (s v))
      (raised p (bit p ν x s v)).p.prob) ≤ C * single p ν x s := by
  have k := ν.p.expect_mono fun v => m.closest_le p (ν.posterior_simplex x s v)
  rw [ProbDist.expect_const_mul,single_eq] at k
  exact k

private theorem predict_side (ν : Law F) (x : F → State) (s : F → S) (v : F) (j b : Bool) :
    2 * (ν.posterior (read j ∘ x) s (s v) true - side p b true)^2 ≤
      divergence (ν.posterior x s (s v)) (raised p b).p.prob := by
  classical
  have a : AbsCont (atMessage ν x s v) (raised p b).p := fun y _ => ((raised p b).pos y).ne'
  have u := event_sq a (@Finset.filter State (fun y => read j y = true)
    (fun _ => Classical.propDecidable _) Finset.univ)
  rw [Finset.sum_filter,Finset.sum_filter] at u
  change 2 * (Weighted.mass (ν.posterior x s (s v)) (read j) true -
    Weighted.mass (raised p b).p.prob (read j) true)^2 ≤ _ at u
  rw [side_mass] at u
  obtain ⟨G,l,ρ,e,_,t⟩ := ν.slice_at s v
  rw [t,Weighted.mass_eq (ρ := ρ) (e := x ∘ e) (fun _ => rfl)] at u
  rw [t]
  exact u

def majority (a : ℝ) : Bool := decide (1/2 ≤ a)

private theorem mismatch (a b : ℝ) (j : Bool) :
    (1/2-p.p)^2 * (@ite ℝ (j = majority a) (Classical.propDecidable _) 0 1) ≤
      2 * (b-a)^2 + 2 * (b-side p j true)^2 := by
  refine le_trans ?_ (show (a-side p j true)^2 ≤ _ from by
    linarith only [sq_nonneg (2*b-a-side p j true)])
  split
  · rw [mul_zero]
    exact sq_nonneg _
  next e =>
    rw [mul_one]
    apply sq_le_sq.mpr
    rw [abs_of_pos (by linarith only [p.small] : 0 < 1/2-p.p)]
    cases j
    · have d : 1/2 ≤ a := by simpa [majority] using e
      exact le_trans (by simp [side]; linarith only [d]) (le_abs_self _)
    have d : a < 1/2 := by simpa [majority] using e
    exact le_trans (by simp [side]; linarith only [d]) (neg_le_abs _)

theorem side_error (m : LossBound p C) (h : Function.FactorsThrough s t)
    (ν : Law F) (x : F → State) (j : Bool) :
    (1/2-p.p)^2 * ν.error (bit p ν x t) s (fun a => majority (ν.posterior (read j ∘ x) s a true))
      ≤ ν.given (read j ∘ x) s - ν.given (read j ∘ x) t + C * single p ν x t := by
  let y := read j ∘ x
  refine le_trans ?_ (add_le_add (change_sq h ν y true) (label_loss p m ν x t))
  rw [Law.error,← ProbDist.expect_const_mul,← ProbDist.expect_add]
  refine ν.p.expect_mono fun v => ?_
  have b := mismatch p (ν.posterior y s (s v) true) (ν.posterior y t (t v) true) (bit p ν x t v)
  exact b.trans
    (add_le_add le_rfl (predict_side p ν x t v j _))

end Rati.Condensation.NoisyParity.Words.Latent

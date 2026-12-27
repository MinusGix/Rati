/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.NewLabel
import Rati.Condensation.ExperimentPrice

/-!
# An improving perturbation at a missing label

If two states share a report and a forecast label is possible
at just one of them, adding that label to the other saves a
logarithmic term on this side. The two other prices increase
at most linearly, including for a randomized original forecast.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

variable {E F S X : Type} [Fintype E] [Fintype F] {ν : Law F} {μ : Law E}
    {p : F → E} {s : F → S} {u v : F} {t : ℝ}
    {x : Bool → E → X}
open Function

theorem opening (h : ν.Push μ p) (same : x false (p u) = x false (p v))
    (miss : ∀ w, p w = p v → s w ≠ s u) :
    ∃ d : ℝ, ∀ t : ℝ, t ∈ Ioo (0 : ℝ) 1 →
      ∃ (ρ : Law (F × Bool)) (q : F × Bool → S) (a : ρ.Push μ (p ∘ Prod.fst)),
        price x a q ≤ price x h s + t*d ∧
        help ρ (fun i => x i ∘ (p ∘ Prod.fst)) q false ≤
          price x h s + t*d - ν.mass p (p v) * (-t * log t) := by
  classical
  let g := replaceAt p u v
  let y := fun i => x i ∘ p
  have keep (a) : y false (g a) = y false a := by
    by_cases e : p a = p v <;> simp [y,g,replaceAt,e,same]
  let m := price x h s
  have eq : objective ν y s = m + ν.given s p := (sub_add_cancel _ _).symm
  rw [objective] at eq
  have sl := (le_max_left _ _).trans ((le_max_left _ _).trans_eq eq)
  have sr := (le_max_right _ _).trans ((le_max_left _ _).trans_eq eq)
  have sj := (le_max_right _ _).trans_eq eq
  let L := ν.p.expect (ν.charge s (y false) ∘ g)
  let R := ν.given (s ∘ g) (y true) - ν.given (s ∘ g) p
  let l := L - ν.given s (y false) + ν.given s p
  let r := R - (ν.given s (y true) - ν.given s p)
  let j := L - ν.given s (y false) + r + ν.H s
  let d := max l (max r j)
  have dl : L - ν.given s (y false) + ν.given s p ≤ d := le_max_left _ _
  have dr : R - (ν.given s (y true) - ν.given s p) ≤ d :=
    (le_max_left _ _).trans (le_max_right _ _)
  have dj : L - ν.given s (y false) + (R - (ν.given s (y true) - ν.given s p)) + ν.H s ≤ d :=
    (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨d,fun t ht => ?_⟩
  let w := toss t ht
  let ρ := ν.prod w
  let q := mixLabel s g
  let f := fun i => y i ∘ (Prod.fst : F × Bool → F)
  let b := p ∘ (Prod.fst : F × Bool → F)
  have a : ρ.Push μ b := (ν.prod_fst w).comp h
  have wt : w.p true = t := rfl
  have wf : w.p false = 1-t := rfl
  have high : (1-t) * ν.H s ≤ ρ.H q := by
    refine le_trans ?_ (ρ.given_le_H q Prod.snd)
    rw [prod_given_snd,Fintype.sum_bool,wt,wf]
    exact le_add_of_nonneg_left (mul_nonneg ht.1.le (ν.H_nonneg _))
  have z : (1-t) * ν.given s p + ν.mass p (p v) * (-t * log t) ≤ ρ.given q b :=
    new_label miss ht
  have left : ρ.given q (f false) ≤ (1-t)*ν.given s (y false) + t*L :=
    keep_fibre keep ht
  have right : ρ.given q (f true) - ρ.given q b ≤
      (1-t) * (ν.given s (y true) - ν.given s p) + t*R := by
    have e := ν.prod_help_gap w q (x := y true) (y := p) (fun _ _ k => congrArg (x true) k)
    rw [Fintype.sum_bool,wt,wf,add_comm] at e
    exact e
  have cut : ρ.given q (f false) - ρ.given q b ≤
      m + t*d - ν.mass p (p v) * (-t * log t) := by
    linarith only [z,left,sl,mul_le_mul_of_nonneg_left dl ht.1.le]
  refine ⟨ρ,q,a,?_,le_trans (sub_le_sub le_rfl ?_) cut⟩
  · have infoEq : info ρ f = info ν y := info_pull (ν.prod_fst w) y
    have nn : 0 ≤ ν.mass p (p v) * (-t * log t) :=
      mul_nonneg (ν.mass_nonneg _ _) (mul_nonneg_of_nonpos_of_nonpos
        (neg_nonpos.mpr ht.1.le) (log_nonpos ht.1.le ht.2.le))
    change objective ρ f q - ρ.given q b ≤ m + t*d
    rw [sub_le_iff_le_add,objective,infoEq,max_le_iff,max_le_iff]
    exact ⟨⟨by linarith only [cut,nn],
      by linarith only [right,sr,mul_le_mul_of_nonneg_left dr ht.1.le]⟩,
      by linarith only [left,right,high,sj,mul_le_mul_of_nonneg_left dj ht.1.le]⟩
  · exact ρ.given_le _ (fun _ _ e => congrArg (reports x) e)

end Rati.Condensation.TwoReader.Experiment

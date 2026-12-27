/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityOrderSubset
import Rati.Condensation.ParityOrderAtom
import Rati.Condensation.BlockMasks

/-!
# Charging the entropy of the whole message

The same positive weights expose the limiting price and bound the
common entropy. Information-preserving refinements are allowed.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Order
open Real Set TwoReader Masks Rati.Learning Law Law.Local

variable (p : Noise) {F S : Type} [Fintype F] {ν : Law F} {n r : ℕ}
    {z : F → Fin n → Bool × Bool} {s : F → S} {i : Fin n} {A B : Finset (Fin n)}
    {Y : Type} {y : Bool → F → Y}

def weighted (ν : Law F) (y : Bool → F → Y) (s : F → S) :=
  (1 - price p) * (help ν y s false + help ν y s true) +
    (2 * price p - 1) * residualInfo ν y s

theorem coeff_pos : 0 < 2 * price p - 1 := by linarith only [(price_mem p).1]

theorem weighted_le (ν : Law F) (y : Bool → F → Y) (s : F → S) :
    weighted p ν y s ≤ objective ν y s ∧
      weighted p ν y s ≤ 2 * price p * objective ν y s +
        (2 * price p - 1) * (info ν y - ν.H s) := by
  have h := hiddenEntropy_nonneg ν y s
  have t := joint_gap ν y s
  have l : ν.given s (y false) ≤ objective ν y s := (le_max_left _ _).trans (le_max_left _ _)
  have r : ν.given s (y true) ≤ objective ν y s := (le_max_right _ _).trans (le_max_left _ _)
  have j : info ν y + ν.given s (y false) + ν.given s (y true) - ν.H s ≤ objective ν y s :=
    le_max_right _ _
  unfold weighted help
  have a := mul_le_mul_of_nonneg_left (add_le_add l r) (sub_nonneg.mpr (price_mem p).2.le)
  have b := mul_le_mul_of_nonneg_left j (coeff_pos p).le
  have e := congrArg ((2 * price p - 1) * ·) t
  constructor
  · linarith only [a,b,h,e]
  linarith only [e,h,mul_le_mul_of_nonneg_left (add_le_add l r) (price_pos p).le]

theorem weighted_mono {X : Type} {x : Bool → F → X}
    (f : ∀ i, Function.FactorsThrough (x i) (y i)) (b : info ν y ≤ info ν x) :
    weighted p ν x s ≤ weighted p ν y s :=
  add_le_add (mul_le_mul_of_nonneg_left
    (add_le_add (help_refinement ν s f b false) (help_refinement ν s f b true))
      (sub_nonneg.mpr (price_mem p).2.le))
    (mul_le_mul_of_nonneg_left (residual_mono ν s f) (coeff_pos p).le)

theorem weighted_eq (a : ν.Push ((square p).iid n) z) (s : F → S) :
    weighted p ν (fun i => words n read i ∘ z) s =
      n * binaryRate p.p + whole p ν z s Finset.univ := by
  let x := fun i => words n read i ∘ z
  have side (i) : ν.H (x i) = n * log 2 :=
    (a.H (words n read i)).trans (((square p).iid_H n (read i)).trans
      (congrArg ((n:ℝ) * ·) (fair p i)))
  have both : ν.H (reports x) = n * (log 2 + binEntropy p.p) :=
    (a.H (reports (words n read))).trans ((reports_words (square p) read n).trans
      (congrArg ((n:ℝ) * ·) (pair_entropy p)))
  have g : ν.given (reports x) s = ν.given z s := by
    unfold given
    refine congrArg (· - _) (ν.H_congr fun u v => ?_)
    simp only [Prod.mk.injEq,reports,x,words,read,Function.comp_apply,word,funext_iff,
      Bool.false_eq_true,ite_false,ite_true]
    simp [Prod.ext_iff,forall_and]
  have f (i) : ν.p.expect (penalty p ∘ fresh z i) = (square p).p.expect (penalty p) :=
    (a.comp ((square p).iid_at n i)).expect _
  rw [weighted,help_rate,help_rate,commonRate,residualInfo,whole,
    Local.all,Local.all,Local.all,← exposed_eq]
  simp only [f,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  dsimp only [x] at side both g
  rw [side,side,both,g]
  unfold exposed words
  ring

/-- Two consequences of a price bound. The same excess above the limiting
price bounds both the defect of the full posterior and the extra entropy
available for disclosing information. -/
theorem bills (a : ν.Push ((square p).iid n) z)
    (f : ∀ i, Function.FactorsThrough (words n read i ∘ z) (y i))
    (b : info ν y ≤ info ((square p).iid n) (words n read)) (s : F → S) :
    whole p ν z s Finset.univ ≤ objective ν y s - n * binaryRate p.p ∧
    whole p ν z s Finset.univ + (2 * price p - 1) * (ν.H s - n * common p) ≤
      2 * price p * (objective ν y s - n * binaryRate p.p) := by
  have u := weighted_mono p (s := s) f (b.trans_eq (info_pull a _).symm)
  rw [weighted_eq p a] at u
  obtain ⟨v,w⟩ := weighted_le p ν y s
  rw [info_words] at b
  unfold common
  constructor
  · linarith only [u,v]
  linarith only [u,w,mul_le_mul_of_nonneg_left b (coeff_pos p).le]

end Rati.Condensation.NoisyParity.Words.Order

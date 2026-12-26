/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.RandomizedLabel

/-!
# A strict converse for auxiliaries with a decision loss

The two private gaps alone suffice. On a fibre where a shared
label changes, a rare relabelling reduces their sum by order
−t log t. Every fixed decision loss changes by only order t.
-/

noncomputable section
namespace Rati.Condensation.TwoReader
open Real Set Rati.Learning Law

variable {E X B : Type} [Fintype E] (μ : Law E) (x : Bool → E → X) (s : E → B)

/-- A support lower bound may charge any finite loss at a fixed
price. An actual label always pays strictly more if the bound is
positive and the loss is within budget (centred at zero here). -/
theorem strict_mean (f : E → B → ℝ) {r : ℝ} (pos : 0 < r)
    (supports : ∀ {F : Type} [Fintype F] {ν : Law F} {p : F → E}, ν.Push μ p →
      ∀ q : F → B, r ≤ meanHelp ν (fun i => x i ∘ p) q + ν.p.expect (fun a => f (p a) (q a)))
    (budget : μ.p.expect (fun a => f a (s a)) ≤ 0) :
    r < (μ.given s (x false) + μ.given s (x true))/2 := by
  classical
  obtain ⟨i,bad⟩ : ∃ i, ¬ Function.FactorsThrough s (x i) := by
    by_contra! h
    have zero (i) : μ.given s (x i) = 0 := (μ.given_zero_iff s (x i)).mpr (h i)
    have low : r ≤ meanHelp μ x s + μ.p.expect (fun a => f a (s a)) :=
      supports μ.push_id s
    rw [meanHelp,help,help,zero,zero] at low
    linarith only [low,budget,pos,hiddenEntropy_nonneg μ x s]
  unfold Function.FactorsThrough at bad
  push Not at bad
  obtain ⟨u,v,same,ne⟩ := bad
  let g := fun w => if w = v then u else w
  have keep (a) : x i (g a) = x i a := by by_cases h : a = v <;> simp [g,h,same]
  have change : s (g v) ≠ s v := by simpa [g] using ne
  let A := μ.given s (x i)
  let B' := μ.given s (x (!i))
  let L := μ.p.expect (μ.charge s (x i) ∘ g)
  let R := μ.given (s ∘ g) (x (!i))
  let F := μ.p.expect (fun a => f a (s a))
  let G := μ.p.expect (fun a => f a (s (g a)))
  let D := L-A + (R-B') + 2*(G-F)
  let c := min (-1) ((-D-1) / μ.p v)
  let t := exp c
  have ht : t ∈ Ioo (0 : ℝ) 1 :=
    ⟨exp_pos _,exp_lt_one_iff.mpr ((min_le_left _ _).trans_lt (by norm_num))⟩
  have drop : D + μ.p v * log t < 0 := by
    rw [show log t = c from log_exp c]
    have e := (le_div_iff₀ (μ.pos v)).mp (show c ≤ (-D-1) / μ.p v from min_le_right _ _)
    linarith only [e]
  obtain ⟨ν,q,p,l,_,hid,test,k⟩ := μ.randomize_statistics s keep change ht
  let y := fun j => x j ∘ (Prod.fst : E × Bool → E)
  have h : μ.p v * (-t * log t) ≤ hiddenEntropy ν y q :=
    hid.trans (ν.given_le q fun _ _ e => congrArg (reports x) e)
  have l' : help ν y q i ≤ (1-t)*A + t*L - μ.p v * (-t * log t) := sub_le_sub l h
  have r' : help ν y q (!i) ≤ (1-t)*B' + t*R := by
    apply k _ (reports x)
    cases i
    · exact fun _ _ e => congrArg Prod.snd e
    exact fun _ _ e => congrArg Prod.fst e
  have bound : r ≤ meanHelp ν y q + ((1-t)*F + t*G) := (supports p q).trans_eq
    (congrArg (meanHelp ν y q + ·) (test f))
  have swap (w : Bool → ℝ) : w false + w true = w i + w (!i) := by
    cases i <;> simp [add_comm]
  rw [meanHelp,swap (help ν y q)] at bound
  rw [swap (fun j => μ.given s (x j))]
  change r < (A + B')/2
  have gap := mul_neg_of_pos_of_neg ht.1 drop
  unfold D at gap
  change F ≤ 0 at budget
  linarith only [gap,bound,l',r',budget]

/-- A lower bound for the mean private information gaps is
strict for the worst excess of any actual, decodable record. -/
theorem strict_worst {Y : Finset Bool → Type} {a : (I : Finset Bool) → E → Y I}
    (dec : Decodes x a) (f : E → Y Finset.univ → ℝ) {r : ℝ} (pos : 0 < r)
    (supports : ∀ {F : Type} [Fintype F] {ν : Law F} {p : F → E}, ν.Push μ p →
      ∀ q : F → Y Finset.univ, r ≤ meanHelp ν (fun i => x i ∘ p) q +
        ν.p.expect (fun w => f (p w) (q w)))
    (budget : μ.p.expect (fun w => f w (a Finset.univ w)) ≤ 0) :
    r < worst μ x a := by
  refine (strict_mean μ x _ f pos supports budget).trans_le (le_trans ?_ (lower μ dec))
  unfold objective
  have mean (u v : ℝ) : (u+v)/2 ≤ max u v := by
    linarith only [le_max_left u v,le_max_right u v]
  exact (mean _ _).trans (le_max_left _ _)

end Rati.Condensation.TwoReader

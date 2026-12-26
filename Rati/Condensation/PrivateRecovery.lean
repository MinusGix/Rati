/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.PrivateNormalization

/-!
# Recover a coarse code from a code on finer reports
-/

noncomputable section
namespace Rati.Condensation.Law
open Real Set Rati.Learning

variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E]
    {X Y : I → Type} {Z : Finset I → Type}
    (μ : Law E) {x : (i : I) → E → X i} {y : (i : I) → E → Y i}
    (a : (B : Finset I) → E → Z B)

variable {a} (reads : ∀ i, Function.FactorsThrough (x i) (y i))
include reads

/-- Conditioning on the retained part of a report instead of the full
report costs at most the uncertainty left by the other readers plus
the information lost about those readers. -/
theorem given_coarsen {S : Type} (s : E → S) (i : I) :
    μ.given s (x i) ≤ μ.given s (y i) + μ.given s (block y (Finset.univ.erase i)) +
      μ.localLoss x y i := by
  let z := block y (Finset.univ.erase i)
  let g (w) := (z w,x i w)
  have h := μ.given_merge s (g := g) (reads i) (fun _ _ e => congrArg Prod.snd e)
  have b : μ.given s g ≤ μ.given s z := μ.given_le _ (fun _ _ e => congrArg Prod.fst e)
  have eq : μ.H (fun w => (y i w,g w)) = μ.H (fun w => (z w,y i w)) := by
    apply μ.H_congr
    intro u v
    simp only [g,Prod.mk.injEq]
    exact ⟨fun t => ⟨t.2.1,t.1⟩,fun t => ⟨t.2,t.1,reads i t.2⟩⟩
  rw [eq] at h
  change _ ≤ _ + μ.given s z + ((μ.H g - μ.H (x i)) - (μ.H (fun w => (z w,y i w)) - μ.H (y i)))
  linarith only [h,b]

variable (dec : Decodes y a)
include dec

/-- Change the private slots back to the coarse reports and keep all
shared slots. The costs of the other readers already bound how much
the old private information could help each reader. -/
theorem private_change (i : I) :
    μ.given (x i) (block (sharedOnly a) (cone {i})) + μ.given (y i) (x i) ≤
      μ.given (y i) (block (sharedOnly a) (cone {i})) +
        (μ.score a (Finset.univ.erase i) - μ.joint y (Finset.univ.erase i) +
          μ.localLoss x y i) := by
  let z := block (sharedOnly a) (cone {i})
  rw [μ.given_of_factor (reads i)]
  linarith only [μ.given_coarsen reads z i,μ.shared_uncertainty dec i,
    μ.given_swap (x i) z,μ.given_swap (y i) z]

/-- The reverse of the bound for appending private reports, expressed
at every group including the empty one. -/
theorem excess_coarsen (A : Finset I) :
    μ.score (addPrivate x (sharedOnly a)) A - μ.joint x A ≤
      μ.score a A - μ.joint y A - μ.correlationGain x y A +
        ∑ i ∈ A, (μ.score a (Finset.univ.erase i) - μ.joint y (Finset.univ.erase i) +
          μ.localLoss x y i) := by
  have h := Finset.sum_le_sum (s := A) fun i _ => μ.private_change reads dec i
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib] at h
  have b := μ.normalized_score dec A
  rw [score_addPrivate] at b
  rw [score_addPrivate,correlationGain]
  linarith only [h,b]

/-- A single coarse budget for all groups. Each of m readers loses
at most one more copy of the fine budget plus the information change. -/
theorem budget_coarsen {t : ℝ} (cost : ∀ A, μ.score a A ≤ μ.joint y A + t)
    (A : Finset I) :
    μ.score (addPrivate x (sharedOnly a)) A ≤ μ.joint x A +
      (t + A.card * (t + (μ.totalCorrelation y - μ.totalCorrelation x)) -
        μ.correlationGain x y A) := by
  have b := μ.excess_coarsen reads dec A
  have r := Finset.sum_le_sum (s := A) fun i _ =>
    add_le_add (sub_le_iff_le_add'.mpr (cost (Finset.univ.erase i))) (μ.localLoss_le reads i)
  rw [Finset.sum_const,nsmul_eq_mul] at r
  linarith only [b,r,cost A]

theorem uniform_coarsen {t : ℝ} (nt : 0 ≤ t) (cost : ∀ A, μ.score a A ≤ μ.joint y A + t)
    (A : Finset I) :
    μ.score (addPrivate x (sharedOnly a)) A ≤ μ.joint x A +
      (t + Fintype.card I * (t + (μ.totalCorrelation y - μ.totalCorrelation x)) -
        (μ.totalCorrelation y - μ.totalCorrelation x)) := by
  refine (μ.budget_coarsen reads dec cost A).trans ?_
  by_cases full : A = Finset.univ
  · rw [full,μ.gain_full reads,Finset.card_univ]
  have lt : (A.card : ℝ) + 1 ≤ (Fintype.card I : ℝ) := by
    have sub : A ⊂ Finset.univ := ⟨Finset.subset_univ A,fun k =>
      full (Finset.Subset.antisymm (Finset.subset_univ _) k)⟩
    have b := Finset.card_lt_card sub
    rw [Finset.card_univ] at b
    exact_mod_cast b
  have pos := add_nonneg nt (sub_nonneg.mpr (totalCorrelation_le (x := x) μ.push_id reads))
  linarith only [nt,μ.gain_nonneg reads A,mul_le_mul_of_nonneg_right lt pos]

end Rati.Condensation.Law

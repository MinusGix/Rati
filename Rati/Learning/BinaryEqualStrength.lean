/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.BinaryStrength

/-!
# Two fair, equally strong links that cost different powers of sample size

Both channels output a uniform tag among three positions and
a noisy bit. The output law at a fair input, the best guessing
accuracy and the link strength all agree. Only the first link
has a tag where the bit is received exactly.
-/

noncomputable section
namespace Rati.Learning.SampleConversion.BinarySource
open Set Real Filter Topology CountSimulation Channel.MixtureBudget ProbDist
open Channel.BinaryMixture Rati.Math.Triangular

open BinaryLink Channel.TwoState

namespace EqualStrength

def reliability (exactTag : Bool) (i : Fin 3) : ℝ :=
  if exactTag then if i = 0 then 1 else 1 / 4
  else if i = 0 then 0 else 3 / 4

def link (exactTag : Bool) : Channel Bool (Fin 3 × Bool) ℝ where
  kernel j := {
    prob := fun z =>
      if z.2 = j then (1 + reliability exactTag z.1)/6 else (1 - reliability exactTag z.1)/6
    nonneg := by
      rintro ⟨i,b⟩
      simp only [reliability]
      split_ifs <;> norm_num
    sum_eq_one := by
      cases j <;> simp [Fintype.sum_prod_type,Fin.sum_univ_succ] <;> ring }

theorem fair_law (e : Bool) (z : Fin 3 × Bool) : reference (link e) z = 1 / 6 := by
  rcases z with ⟨i,b⟩
  cases b <;> simp [reference,link] <;> ring

theorem accuracy (e : Bool) :
    (link e).optimum (Channel.guess (fun _ => 1 / 2)) = 3 / 4 := by
  rw [gain_guess]
  cases e <;> norm_num [gain,link,reliability,Fintype.sum_prod_type,Fin.sum_univ_succ,max_def]

theorem information (e : Bool) : strength (link e) = 3 / 8 := by
  cases e <;> norm_num [strength_formula,link,reliability,Fintype.sum_prod_type,Fin.sum_univ_succ]

theorem witnesses (e : Bool) (j : Bool) : certified (link e) j = if e then 1 / 3 else 0 := by
  cases e <;> cases j <;>
    norm_num [certified,link,reliability,Fintype.sum_prod_type,Fin.sum_univ_succ]

theorem distinguishes (e : Bool) : link e false ≠ link e true := by
  intro h
  have he := information e
  rw [← half_strength,fraction_half,h] at he
  norm_num [triangular,term_self] at he

variable {Θ : Type*} {U : Channel Θ Bool ℝ} {M N : ℕ → ℕ}

/-- The two links are tested on the same population family. -/
theorem costs (h : BiasRange U 0 (1 / 2)) (hn : Tendsto N atTop atTop) :
    (Vanishing ((link true).comp U) U M N ↔ AtLeast M N 3) ∧
    (Vanishing ((link false).comp U) U M N ↔ Superquadratic M N) := by
  constructor
  · rw [survey_recovery _ h hn]
    norm_num [witnesses,information,distinguishes]
  rw [survey_recovery _ h hn]
  norm_num [witnesses,information,distinguishes]

end EqualStrength

end Rati.Learning.SampleConversion.BinarySource

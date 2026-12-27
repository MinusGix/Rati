/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.TwoReaderBinary
import Rati.Condensation.WordDensity
import Rati.Condensation.AgreementEntropy
import Rati.Condensation.ConditionalCharge

/-!
# Cutting a rectangular record down to one reply without losing the column posterior
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Rectangular
open Function Rati.Learning

variable {E X S T : Type} [Fintype E] {s : E → S} {t : E → T}

/-- Pooling some observations is free for prediction of a target
when every pooled cell determines that target. The other cells must
keep their original labels. -/
theorem given_of_cells (μ : Law E) (y : E → X) (h : FactorsThrough t s)
    (split : ∀ w, (∀ z, t z = t w → s z = s w) ∨ (∀ z, t z = t w → y z = y w)) :
    μ.given y s = μ.given y t := by
  have one {A : Type} (a : E → A) (w : E) (k : ∀ z, a z = a w → y z = y w) :
      μ.posterior y a (a w) (y w) = 1 := by
    have eq : μ.mass (fun z => (y z,a z)) (y w,a w) = μ.mass a (a w) := by
      apply Law.mass_congr
      exact fun z => ⟨fun e => congrArg Prod.snd e,fun e => Prod.ext (k z e) e⟩
    rw [Law.posterior,eq,div_self (μ.mass_pos a w).ne']
  rw [Law.given_log,Law.given_log]
  apply ProbDist.expect_congr
  intro w
  rcases split w with a|a
  · have eq (z) : s z = s w ↔ t z = t w := ⟨fun e => h e,a z⟩
    have pair : μ.mass (fun z => (y z,s z)) (y w,s w) =
        μ.mass (fun z => (y z,t z)) (y w,t w) := Law.mass_congr (by simp [eq])
    rw [Law.posterior,Law.posterior,pair,Law.mass_congr eq]
  rw [one t w a,one s w (fun z e => a z (h e))]

variable {I J : Type} [Fintype I] [Fintype J] {f : I × J → S} (μ : Law (I × J))

/-- The column posterior itself survives, including probabilities
of column values other than the actual one. -/
theorem column (h : Rectangular f) (r : Resolves f) (w : I × J) (b : J) :
    μ.posterior Prod.snd f (f w) b = μ.posterior Prod.snd (ask f) (ask f w) b :=
  (μ.given_eq_iff_posterior Prod.snd (h.keeps r)).mp
    (given_of_cells μ _ (h.keeps r) (cells f)) w b

/-- The row cost stays fixed. The column cost drops by precisely
the entropy saved, so the joint cost is unchanged. -/
theorem costs (h : Rectangular f) (r : Resolves f) :
    μ.given (ask f) Prod.fst = μ.given f Prod.fst ∧
    μ.given f Prod.snd - μ.given (ask f) Prod.snd = μ.H f - μ.H (ask f) ∧
    μ.given (ask f) Prod.snd ≤ μ.given f Prod.snd := by
  have a := h.keeps r
  refine ⟨(μ.given_refine Prod.fst a).2.mpr (read f),?_,(μ.given_refine Prod.snd a).1⟩
  linarith only [μ.given_swap f Prod.snd,μ.given_swap (ask f) Prod.snd,
    given_of_cells μ Prod.snd a (cells f)]

/-- Equality in the only possible saving is exactly preservation
of the entire original partition. -/
theorem tight (h : Rectangular f) (r : Resolves f) :
    μ.given (ask f) Prod.snd = μ.given f Prod.snd ↔ FactorsThrough f (ask f) := by
  have a := (h.costs μ r).2.1
  rw [← μ.H_eq_iff (h.keeps r)]
  constructor <;> intro k <;> linarith only [a,k]

end Rati.Condensation.TwoReader.Rectangular

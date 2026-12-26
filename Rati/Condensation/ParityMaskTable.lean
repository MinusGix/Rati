/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityFixedValue
import Rati.Condensation.ContinuousMinimum

/-!
# Varying the two mask laws

The exact optimum on fixed masks extends continuously to the closed
simplices. Zeros mean deletion of those private mask outcomes.
-/

noncomputable section
namespace Rati.Condensation
open Set

namespace NoisyParity.Masks.Table

variable {U V P Q : Type} [Fintype U] [Fintype V] [Fintype P] [Fintype Q]

/-- Work in fixed ambient alphabets. Only the positive rows will be
used in the probabilistic interpretation. -/
def entries (p : ℝ) (a : P → ℝ) (b : Q → ℝ) (x : World P Q) : ℝ :=
  ((if x.1.1 = x.2.1 then 1 - p else p) / 2) * a x.1.2 * b x.2.2

omit [Fintype P] [Fintype Q] in
theorem continuous_entries :
    Continuous (fun z : ℝ × (P → ℝ) × (Q → ℝ) => entries z.1 z.2.1 z.2.2) := by
  apply continuous_pi
  intro x
  unfold entries
  split <;> fun_prop

def value (p : ℝ) (a : P → ℝ) (b : Q → ℝ) := Seed.value obs (entries p a b)

theorem continuous_value :
    Continuous (fun z : ℝ × (P → ℝ) × (Q → ℝ) => value z.1 z.2.1 z.2.2) :=
  (Seed.continuous_value obs).comp continuous_entries

def rename (f : U → P) (g : V → Q) : World U V → World P Q :=
  Prod.map (Prod.map id f) (Prod.map id g)

variable (n : Noise) (μ : Law U) (ν : Law V)

omit [Fintype P] [Fintype Q] in
theorem rename_mass (f : U → P) (g : V → Q) :
    (law n μ ν).mass (rename f g) = entries n.p (μ.mass f) (ν.mass g) := by
  classical
  funext x
  rcases x with ⟨⟨i,r⟩,j,s⟩
  change _ = cell n i j * μ.mass f r * ν.mass g s
  simp only [Law.mass,Fintype.sum_prod_type,rename,Prod.map_apply,id_eq,Prod.mk.injEq,law_apply,
    ite_and,Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq',
    Finset.mem_univ,↓reduceIte]
  rw [Finset.mul_sum (Finset.univ : Finset U),Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  by_cases eq : f k = r <;> simp [eq,Finset.mul_sum,mul_ite]

omit [Fintype U] [Fintype V] [Fintype P] [Fintype Q] in
theorem same (f : U ↪ P) (g : V ↪ Q) (i : Bool) (x y : World U V) :
    obs i (rename f g x) = obs i (rename f g y) ↔ obs i x = obs i y := by
  cases i <;> simp [obs,rename,Prod.ext_iff]

theorem value_eq (f : U ↪ P) (g : V ↪ Q) :
    value n.p (μ.mass f) (ν.mass g) = fixedValue n μ ν := by
  rw [value,← rename_mass,Seed.value_map]
  exact (law n μ ν).bestExcess_congr (same f g)

theorem value_eq_full : value n.p μ.p ν.p = fixedValue n μ ν :=
  Seed.value_eq_full obs (law n μ ν)

end NoisyParity.Masks.Table

end Rati.Condensation

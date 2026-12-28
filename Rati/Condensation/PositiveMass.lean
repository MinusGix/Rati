/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.WeightRelations
import Rati.Condensation.PairAlgebraic

/-!
# Positivity at all real specializations

Allow zero letter weights after specialization. An algebraic
nonzero event mass cannot specialize to zero, so it stays strictly
positive even at these boundary points.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Arithmetic
open Finset Function Rati.Learning

open Sampling
variable {E D : Type} [Fintype E] {σ : Law E} {x : ℝ} {n : ℕ}

/-- The real test on a nonzero entry. The ring homomorphism need
only be nonnegative on the original letter probabilities. -/
def Positive (σ : Law E) (x : ℝ) :=
  ∃ h : x ∈ sourceRing σ, ∀ φ : sourceRing σ →+* ℝ,
    (∀ e, 0 ≤ φ (weight σ e)) → 0 < φ ⟨x,h⟩

theorem Positive.mem (h : Positive σ x) : x ∈ sourceRing σ := h.choose

theorem value_image {q : sourceRing σ} {f : (Fin n → E) → ℤ}
    (a : value σ.p f = q.val) (φ : sourceRing σ →+* ℝ) :
    value (φ ∘ weight σ) f = φ q := by
  have w : ∑ y, (∏ i, weight σ (y i)) * f y = q := by
    apply (sourceRing σ).subtype_injective
    rw [← show (sourceRing σ).subtype q = q.val from rfl] at a
    rw [← a]
    simp only [value,map_sum,map_mul,map_prod,map_intCast]
    rfl
  rw [← w]
  simp only [value,comp_apply,map_sum,map_mul,map_prod,map_intCast]

theorem Positive.evaluate (h : Positive σ x) {p : E → ℝ} (s : p ∈ simplex E)
    (c : Compatible σ p) {f : (Fin n → E) → ℤ} (a : value σ.p f = x) :
    0 < value p f := by
  obtain ⟨φ,e⟩ := c.factors s
  obtain ⟨m,w⟩ := h
  have r : φ ∘ weight σ = p := funext e
  rw [← r,value_image (q := ⟨x,m⟩) a]
  exact w φ fun i => by rw [e]; exact s.1.1 i

theorem algebraic_ne_zero {A : Subring ℝ} (x : A) (a : IsAlgebraic ℚ x.val)
    (l : x.val ≠ 0) (φ : A →+* ℝ) : φ x ≠ 0 := by
  have t : IsAlgebraic ℤ x := (isAlgebraic_algebraMap_iff (A := ℝ)
    (S := A) A.subtype_injective).mp ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℝ).mpr a)
  obtain ⟨r,b,u,e⟩ := t.exists_ne_zero_dvd
    (mem_nonZeroDivisors_of_ne_zero (show x ≠ 0 from fun h => l (congrArg Subtype.val h)))
  intro k
  have z := congrArg φ e
  rw [map_mul,k,zero_mul] at z
  change φ (r : A) = 0 at z
  rw [map_intCast] at z
  exact b (Int.cast_eq_zero.mp z)

theorem positive_of_mass {f : (Fin n → E) → D} {d : D}
    (h : (σ.iid n).mass f d = x) (l : 0 < x) (a : IsAlgebraic ℚ x) : Positive σ x := by
  classical
  let q : sourceRing σ := ⟨x,h ▸ mass_mem σ f d⟩
  let g (w : Fin n → E) : ℤ := if f w = d then 1 else 0
  have b : value σ.p g = q.val := by simpa [q,value,g,mass,iid_apply,mul_ite] using h
  refine ⟨q.property,fun φ e => lt_of_le_of_ne ?_ (algebraic_ne_zero q a l.ne' φ).symm⟩
  change 0 ≤ φ q
  rw [← value_image b]
  exact sum_nonneg fun w _ => mul_nonneg (prod_nonneg fun _ _ => e _) (by
    simp only [g]
    split <;> simp)

/-- Addition and multiplication preserve strict positivity at every
admissible real image of the source. -/
theorem Positive.add {y : ℝ} (a : Positive σ x) (b : Positive σ y) : Positive σ (x+y) := by
  obtain ⟨i,u⟩ := a
  obtain ⟨j,v⟩ := b
  refine ⟨add_mem i j,fun φ l => ?_⟩
  change 0 < φ (⟨x,i⟩ + ⟨y,j⟩)
  rw [map_add]
  exact add_pos (u φ l) (v φ l)

theorem Positive.mul {y : ℝ} (a : Positive σ x) (b : Positive σ y) : Positive σ (x*y) := by
  obtain ⟨i,u⟩ := a
  obtain ⟨j,v⟩ := b
  refine ⟨mul_mem i j,fun φ l => ?_⟩
  change 0 < φ (⟨x,i⟩ * ⟨y,j⟩)
  rw [map_mul]
  exact mul_pos (u φ l) (v φ l)

end Rati.Condensation.Law.Marginal.Arithmetic

/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.DifferenceCover
import Rati.Condensation.MarginalTests

/-!
# Simultaneous coverage by differences of subset sums

Choose an array of group elements. After fixing any r columns,
the subset sums of rows outside those same r indices should cover
all tuples on the columns by differences. Each pair of distinct
subsets has a uniform difference under a random array.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal
open Real Set Function Rati.Learning

namespace SubsetSums
variable {G : Type} [AddCommGroup G] {n r : ℕ}

abbrev Table (n : ℕ) (G : Type) := Fin n → Fin n → G

abbrev Outside (s : Finset (Fin n)) := ↥(Finset.univ \ s).powerset

def sums (s : Finset (Fin n)) (a : Table n G) (u : Outside s) (i : s) :=
  ∑ j ∈ u.val, a j i

def shift (s : Finset (Fin n)) (j : Fin n) (g : s → G) : Table n G :=
  fun k i => if k = j then (if l : i ∈ s then g ⟨i,l⟩ else 0) else 0

theorem translate (s : Finset (Fin n)) (j : Fin n) (g : s → G)
    (a : Table n G) (u : Outside s) :
    sums s (a + shift s j g) u = sums s a u + if j ∈ u.val then g else 0 := by
  funext i
  simp [sums,shift,Finset.sum_add_distrib,i.property,ite_apply]

variable [Fintype G]

theorem uniform_difference (s : Finset (Fin n)) (u v : Outside s) (h : u ≠ v) :
    (uniformOn (Table n G)).mass (fun a => sums s a u - sums s a v) 0 =
      (Fintype.card (s → G) : ℝ)⁻¹ := by
  apply uniformOn_uniform.translate
  intro g
  obtain ⟨j,t⟩ : ∃ j, ¬ (j ∈ u.val ↔ j ∈ v.val) :=
    not_forall.mp fun b => h (Subtype.ext (Finset.ext b))
  by_cases k : j ∈ u.val
  · have l : j ∉ v.val := fun a => t (iff_of_true k a)
    exact ⟨shift s j g,fun a => by simp only [translate,k,l,ite_true,ite_false,add_zero]; abel⟩
  have l : j ∈ v.val := by by_contra a; exact t (iff_of_false k a)
  exact ⟨shift s j (-g),fun a => by simp only [translate,k,l,ite_true,ite_false,add_zero]; abel⟩

def Covers (r : ℕ) (a : Table n G) :=
  ∀ s : Positions n r, ∀ b : s.val → G,
    ∃ u v : Outside s.val, sums s.val a u - sums s.val a v = b

theorem exists_cover (G : Type) [AddCommGroup G] [Fintype G] (l : r ≤ n)
    (o : n.choose r * Fintype.card G ^ r < 2 ^ (n - r)) :
    ∃ a : Table n G, Covers r a := by
  let (s : Finset (Fin n)) : Nonempty (Outside s) :=
    ⟨⟨∅,Finset.mem_powerset.mpr (Finset.empty_subset _)⟩⟩
  let f := fun (s : Positions n r) (a : Table n G) =>
    Difference.excess (uniformOn (Outside s.val)) (sums s.val a)
  have h (s : Positions n r) :
      (uniformOn (Table n G)).p.expect (f s) ≤
        (Fintype.card G : ℝ)^r / 2 ^ (n - r) := by
    have p := Difference.mean (μ := uniformOn (Table n G)) (ρ := uniformOn (Outside s.val))
      uniformOn_uniform (f := sums (G := G) s.val) (uniform_difference (G := G) s.val)
    simpa only [Outside,Fintype.card_coe,Fintype.card_fun,Finset.card_powerset,
      Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin,
      s.property,min_eq_right l,Nat.cast_pow,Nat.cast_ofNat] using p
  have c : Fintype.card (Positions n r) * ((Fintype.card G : ℝ)^r / 2 ^ (n - r)) < 1 := by
    rw [← mul_div_assoc,div_lt_one (by positivity)]
    have q : Fintype.card (Positions n r) = n.choose r := by simp [Positions,l]
    rw [q]
    exact_mod_cast o
  obtain ⟨a,b⟩ := below_one _ f (fun _ _ => Difference.nonneg _ _) h c
  exact ⟨a,fun s => Difference.cover (b s)⟩

end SubsetSums

end Rati.Condensation.Law.Marginal

/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.BinarySeed
import Rati.Condensation.ParityDisclosure

/-!
# A table with a fair bit on each axis

Split each parity separately among the reports carrying it. These
weights can always be sampled by an independent mask. Both axes may
have different numbers of reports of each parity.
-/

noncomputable section
namespace Rati.Condensation

namespace Law.Push

variable {E F G S X : Type} [Fintype E] [Fintype F] [Fintype G]
    {μ : Law E} {ν : Law F} {ρ : Law G} {f : E → F} {g : F → G}

theorem comp (a : μ.Push ν f) (b : ν.Push ρ g) : μ.Push ρ (g ∘ f) :=
  fun x => (a.mass g x).trans (b x)

theorem given (a : μ.Push ν f) (s : F → S) (x : F → X) :
    μ.given (s ∘ f) (x ∘ f) = ν.given s x := by
  unfold Law.given
  rw [← a.H (fun w => (s w, x w)), ← a.H x]
  rfl

theorem refine_given (a : μ.Push ν f) (s : F → S) {x : F → X} {Y : Type} {y : E → Y}
    (reads : Function.FactorsThrough (x ∘ f) y) :
    μ.given (s ∘ f) y ≤ ν.given s x :=
  (μ.given_le _ reads).trans_eq (a.given s x)

end Law.Push

namespace NoisyParity.Masks
open Real

structure Axis (I : Type) [Fintype I] where
  marginal : Law I
  bit : I → Bool
  fair : ∀ b, marginal.mass bit b = 1/2

namespace Axis

variable {I J U V S : Type} [Fintype I] [Fintype J] [Fintype U] [Fintype V]
    (n : Noise) (x : Axis I) (y : Axis J)

private def half := coin (1/2) (by norm_num) (by norm_num)

private theorem half_apply (b : Bool) : half.p b = 1/2 := by
  cases b <;> norm_num [half, coin]

def ofMask (μ : Law U) : Axis (Bool × U) where
  marginal := half.prod μ
  bit := Prod.fst
  fair b := (half.prod_fst μ b).trans (half_apply b)

private theorem total (b : Bool) :
    ∑ i, x.marginal.p i * (4 * cell n (x.bit i) b) = 1 := by
  rw [← x.marginal.group_on x.bit Finset.univ (fun _ => Finset.mem_univ _) (fun a =>
    4 * cell n a b)]
  cases b <;> simp [x.fair, cell] <;> ring

private theorem symmetry (b c : Bool) : cell n b c = cell n c b := by
  simp [cell, eq_comm]

private theorem row (i : I) :
    ∑ j, x.marginal.p i * y.marginal.p j * (4 * cell n (x.bit i) (y.bit j)) =
      x.marginal.p i := by
  simp only [mul_assoc, ← Finset.mul_sum, symmetry n (x.bit i), total, mul_one]

/-- Each cell has the product mass times the parity likelihood ratio. -/
def table : Law (I × J) where
  p := {
    prob := fun z => x.marginal.p z.1 * y.marginal.p z.2 * (4 * cell n (x.bit z.1) (y.bit z.2))
    nonneg := by
      rintro ⟨i,j⟩
      apply mul_nonneg (mul_nonneg (x.marginal.p.nonneg i) (y.marginal.p.nonneg j))
      unfold cell
      split <;> linarith [n.pos, n.small]
    sum_eq_one := by
      rw [Fintype.sum_prod_type]
      simp_rw [row]
      exact x.marginal.p.sum_eq_one }
  pos := by
    rintro ⟨i,j⟩
    apply mul_pos (mul_pos (x.marginal.pos i) (y.marginal.pos j))
    unfold cell
    split <;> linarith [n.pos, n.small]

theorem table_apply (z : I × J) :
    (table n x y).p z = x.marginal.p z.1 * y.marginal.p z.2 *
      (4 * cell n (x.bit z.1) (y.bit z.2)) := rfl

theorem fst : (table n x y).Push x.marginal Prod.fst := by
  intro i
  rw [Law.mass, Fintype.sum_prod_type, Finset.sum_eq_single i]
  · simpa only [↓reduceIte, table_apply] using row n x y i
  · exact fun j _ ne => by simp [ne]
  · simp

theorem swap : (table n x y).Push (table n y x) Prod.swap := by
  rintro ⟨j,i⟩
  rw [Law.mass, Finset.sum_eq_single (i,j)]
  · simp only [Prod.swap_prod_mk, ↓reduceIte, table_apply, symmetry n (x.bit i),
      mul_comm (x.marginal.p i)]
  · intro w _ ne
    exact ite_eq_right (fun h => ne (by simpa using congrArg Prod.swap h))
  · simp

theorem snd : (table n x y).Push y.marginal Prod.snd :=
  (swap n x y).comp (fst n y x)

theorem ofMask_push (μ : Law U) (ν : Law V) :
    (table n (ofMask μ) (ofMask ν)).Push (law n μ ν) id := by
  intro w
  rw [Law.push_id, table_apply, law_apply]
  simp only [ofMask, Law.prod_apply, half_apply]
  ring

/-- Sample the reports conditionally using two independent finite tables.
This may reveal unused randomness to each reader. Each mask needs at
most one fewer value than the corresponding report alphabet. -/
theorem realize :
    ∃ (U V : Type) (_ : Fintype U) (_ : Fintype V) (μ : Law U) (ν : Law V)
      (a : Bool × U → I) (b : Bool × V → J),
      (law n μ ν).Push (table n x y) (fun w => (a w.1,b w.2)) ∧
        Fintype.card U + 1 ≤ Fintype.card I ∧ Fintype.card V + 1 ≤ Fintype.card J := by
  have left : x.marginal.Push half x.bit := fun b => (x.fair b).trans (half_apply b).symm
  have right : y.marginal.Push half y.bit := fun b => (y.fair b).trans (half_apply b).symm
  obtain ⟨U,_,μ,a,ha,ea,hu⟩ := left.binary_seed
  obtain ⟨V,_,ν,b,hb,eb,hv⟩ := right.binary_seed
  refine ⟨U,V,inferInstance,inferInstance,μ,ν,a,b,?_,hu,hv⟩
  rintro ⟨i,j⟩
  rw [table_apply, ← ha i, ← hb j, Law.mass, Law.mass, Law.mass, Fintype.sum_prod_type]
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  apply Finset.sum_congr rfl
  intro u _
  by_cases h : a u = i
  · subst i
    by_cases k : b v = j
    · subst j
      simp only [↓reduceIte, ea, eb, Law.prod_apply, half_apply, law_apply]
      ring
    · simp [k]
  · simp [h]

end Axis
end NoisyParity.Masks
end Rati.Condensation

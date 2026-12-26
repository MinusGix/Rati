/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.Local
import Rati.Condensation.Components

/-!
# A verified finite test for existence of a perfect condensation

Input rows have positive rational weights and can repeat an observation tuple.
The checker never evaluates an entropy or searches possible latent alphabets.
Failures report the slot and the pair of rows violating conditional independence.
-/

namespace Rati.Condensation

open Rati.Learning

/-- Supply the support only. The weights need not sum to one. -/
structure Weights (E : Type) where
  weight : E → ℚ
  positive : ∀ x, 0 < weight x

namespace Weights

variable {I E : Type} [Fintype E] (t : Weights E)

def count (p : E → Bool) : ℚ := ∑ x, if p x then t.weight x else 0

section Law

variable [Nonempty E]

omit [Fintype E] [Nonempty E] in
private theorem pos (x : E) : 0 < (t.weight x : ℝ) := by exact_mod_cast t.positive x

private theorem total_pos : 0 < ∑ x, (t.weight x : ℝ) :=
  Finset.sum_pos (fun x _ => t.pos x) Finset.univ_nonempty

noncomputable def law : Law E where
  p := ProbDist.ofNonnegWeights (fun x => (t.weight x : ℝ)) (fun x => (t.pos x).le) t.total_pos
  pos x := div_pos (t.pos x) t.total_pos

private theorem mass_count {V : Type} (f : E → V) (a : V) (p : E → Bool)
    (eq : ∀ x, p x ↔ f x = a) :
    t.law.mass f a = (t.count p : ℝ) / ∑ x, (t.weight x : ℝ) := by
  classical
  unfold Law.mass count
  rw [Rat.cast_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : f x = a
  · simp [h, (eq x).mpr h, law]
  · simp [h, mt (eq x).mp h]

end Law

variable [DecidableEq E] {X : I → Type} [∀ i, DecidableEq (X i)]
  (obs : (i : I) → E → X i)

/-- Two rows give the same bundle of component names. -/
def same (F : Family I) (x y : E) : Bool :=
  decide (∀ B ∈ F, component obs B x = component obs B y)

theorem same_iff (F : Family I) (x y : E) :
    same obs F x y ↔ block (part obs) F x = block (part obs) F y := by
  simp [same, component_eq, block_eq]

variable [Fintype I] [DecidableEq I]

/-- Both sides of the cross-multiplied probability test, in raw weights. -/
def products (B : Finset I) (x y : E) : ℚ × ℚ :=
  let f := fun w => same obs (cone B) w x
  let g := fun w => same obs (outside B) w y
  let z := fun w => same obs ((cone B).erase B) w x
  (t.count (fun w => f w && g w) * t.count z, t.count f * t.count g)

def fails (B : Finset I) (x y : E) : Bool :=
  same obs ((cone B).erase B) x y &&
    let p := t.products obs B x y
    decide (p.1 ≠ p.2)

/-- Enumerate all violating tests, with one report per slot and ordered row pair. -/
def failures : Finset (Finset I × E × E) :=
  Finset.univ.filter fun a => a.1.Nonempty ∧ t.fails obs a.1 a.2.1 a.2.2

variable [Nonempty E]

private theorem products_eq (B : Finset I) (x y : E) :
    (t.products obs B x y).1 = (t.products obs B x y).2 ↔
    t.law.mass (fun w => (block (part obs) (cone B) w, block (part obs) (outside B) w))
      (block (part obs) (cone B) x, block (part obs) (outside B) y) *
      t.law.mass (block (part obs) ((cone B).erase B)) (block (part obs) ((cone B).erase B) x) =
    t.law.mass (block (part obs) (cone B)) (block (part obs) (cone B) x) *
      t.law.mass (block (part obs) (outside B)) (block (part obs) (outside B) y) := by
  rw [t.mass_count _ _ (fun w => same obs (cone B) w x && same obs (outside B) w y)
      (by simp [same_iff]),
    t.mass_count _ _ _ (fun w => same_iff obs ((cone B).erase B) w x),
    t.mass_count _ _ _ (fun w => same_iff obs (cone B) w x),
    t.mass_count _ _ _ (fun w => same_iff obs (outside B) w y)]
  rw [div_mul_div_comm, div_mul_div_comm, div_left_inj₀ (mul_pos t.total_pos t.total_pos).ne']
  unfold products
  norm_cast

/-- The test is complete even against models on larger finite probability spaces. -/
theorem failures_empty_iff :
    t.failures obs = ∅ ↔ HasPerfect obs t.law := by
  rw [exists_iff_local]
  simp only [failures, Finset.eq_empty_iff_forall_notMem, Finset.mem_filter, Finset.mem_univ,
    true_and, Prod.forall, fails, Bool.and_eq_true, decide_eq_true_eq, same_iff,
    not_and, ne_eq, not_not, products_eq, Law.Independent]
  constructor
  · exact fun h B hb x y => h B x y hb
  · exact fun h B x y hb => h B hb x y

end Weights
end Rati.Condensation

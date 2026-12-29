/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalGroupUniformCylinder
import Rati.LogicalInduction.UniversalGroupUniformPrice

/-!
# Countably many tests for a common learner

A cylinder of inputs on which the learner has a uniform variation
budget can be recorded by a finite prefix of supports and two integers.
Use empty supports after the prefix except for a single variable set.
Thus even over an uncountable price field, only countably many different
experiments are needed to cover all laws a fixed learner handles.
-/

namespace Rati.LogicalInduction.Universal.Groups

open Finset

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {S : Set (Finset ℕ)} {P Q : Market ℕ R} {k m n i j : ℕ}
  {p q : ℕ → R} {A : Finset ℕ}

open Coding

/-- The prefix fixes a baseline. The prediction it elicits after
inserting a single support must satisfy the specified variation cap. -/
structure Trial where
  steps : ℕ
  sets : Fin steps → Finset ℕ
  start : ℕ
  cap : ℕ

instance : Countable Trial := by
  let make (x : Σ k : ℕ, (Fin k → Finset ℕ) × ℕ × ℕ) : Trial :=
    ⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩
  exact Function.Surjective.countable (f := make)
    (fun ⟨k, sets, m, b⟩ => ⟨⟨k, sets, m, b⟩, rfl⟩)

namespace Trial

variable {D : (ℕ → R) → Market ℕ R}

/-- An input with just the recorded prefix, padded with empty sets. -/
def seed (a : Trial) : Code Set.univ := fun t =>
  let F := if h : t < a.steps then a.sets ⟨t, h⟩ else ∅
  ⟨F, F, Set.mem_univ _, Subset.rfl⟩

def run (a : Trial) (D : (ℕ → R) → Market ℕ R) (F : Finset ℕ) (i : ℕ) : ℕ → R :=
  let base := price R a.seed
  D (base + bump R a.steps F) i - base

/-- Both tests are performed on one set. Neither depends on which
other sets belong to the law under consideration. -/
def Pass (a : Trial) (D : (ℕ → R) → Market ℕ R) (F : Finset ℕ) : Prop :=
  (∃ N, ∀ i ≥ N, ∀ j ≥ a.steps,
    |a.run D F i j - (if j ∈ F then mass R a.steps else 0)| ≤ mass R a.steps / 4) ∧
  ∀ n ≥ a.start, ∀ f : ℕ → ℕ,
    ∑ i ∈ Ico a.start n, |a.run D F (i + 1) (f i) - a.run D F i (f i)| ≤ a.cap

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem depends (a : Trial) (loc : Local D) (F : Finset ℕ) (i : ℕ) :
    ∃ n, ∀ G : Finset ℕ, (∀ j < n, j ∈ F ↔ j ∈ G) → a.run D F i = a.run D G i := by
  let base := price R a.seed
  let input F := base + bump R a.steps F
  obtain ⟨n, same⟩ := loc (input F) i
  refine ⟨n, fun G agree => ?_⟩
  have eq : D (input F) i = D (input G) i := by
    apply same
    intro j hj
    simp only [input, Pi.add_apply, bump, agree j hj]
  exact congrArg (· - base) eq

theorem realized_of_codes [Archimedean R] {W : WorldStream (ℕ → R)}
    (base : S.Nonempty) (live : ∀ i, (W.atDay i).Nonempty)
    (width : ∀ i j, Spread (W.atDay i) eval (Finsupp.single j 1) 2)
    (loc : Local D)
    (learn : ∀ x : Code S, IsLogicalInductorStream W eval Set.univ (D (price R x)) ∧
      Approaches W eval (fun _ => price R x) (D (price R x))) :
    ∃ a : Trial, ∀ F, Allowed S F →
      (∃ y : Code S, price R y = price R a.seed + bump R a.steps F) ∧ a.Pass D F := by
  let out (x : Code S) := D (price R x)
  have localOut (x : Code S) (i : ℕ) :
      ∃ k, ∀ y : Code S, (∀ j < k, x j = y j) → out x i = out y i := by
    obtain ⟨k, same⟩ := loc (price R x) i
    exact ⟨k, fun y eq => same _ (local_price x y eq)⟩
  obtain ⟨x, k, m, B, bound⟩ := uniform_on_prefix_of_width live width
    (fun _ => blank base) out localOut (fun y => (learn y).1)
  obtain ⟨b, large⟩ := exists_nat_gt B
  let a : Trial := ⟨k, fun t => (x t.val).val, m, b⟩
  let z : Code S := fun t => if t < k then x t else blank base
  have same : price R (write z k (blank base)) = price R a.seed := by
    funext j
    refine sum_congr rfl fun t _ => ?_
    by_cases h : t < k
    · simp [seed, a, write, h.ne, z, h]
    simp [seed, a, write, z, h, blank]
  refine ⟨a, fun F hF => ?_⟩
  let y := write z k ⟨F, hF⟩
  have eq : price R y = price R a.seed + bump R a.steps F := by
    unfold y
    rw [write_price_of_nonempty base, same]
  have norm (i : ℕ) : a.run D F i = out y i - price R a.seed := by
    unfold out
    rw [eq]
    rfl
  refine ⟨⟨y, eq⟩, ?_, ?_⟩
  · have pos := mass_pos R a.steps
    obtain ⟨N, near⟩ := (learn y).2 (mass R a.steps / 8) (by positivity)
    refine ⟨N, fun i hi j hj => ?_⟩
    have close := near i hi _ 2 zero_lt_two.le (width i j)
    simp only [value_single, one_mul] at close
    rw [abs_sub_comm] at close
    have sub : a.run D F i j - (if j ∈ F then mass R a.steps else 0) =
        D (price R y) i j - price R y j := by
      rw [norm]
      change _ - _ = out y i j - price R y j
      rw [Pi.sub_apply, sub_sub, congrFun eq j]
      simp only [Pi.add_apply, bump, hj, true_and]
    rw [sub]
    linarith
  intro n hn f
  have lim := bound y (fun t ht => by simp [y, z, write, ht, ht.ne]) n hn f
  simpa only [norm, Pi.sub_apply, sub_sub_sub_cancel_right] using lim.trans large.le

theorem exists_of_codes [Archimedean R] {W : WorldStream (ℕ → R)}
    (base : S.Nonempty) (live : ∀ i, (W.atDay i).Nonempty)
    (width : ∀ i j, Spread (W.atDay i) eval (Finsupp.single j 1) 2)
    (loc : Local D)
    (learn : ∀ x : Code S, IsLogicalInductorStream W eval Set.univ (D (price R x)) ∧
      Approaches W eval (fun _ => price R x) (D (price R x))) :
    ∃ a : Trial, ∀ F, Allowed S F → a.Pass D F := by
  obtain ⟨a, good⟩ := realized_of_codes base live width loc learn
  exact ⟨a, fun F hF => (good F hF).2⟩

end Trial
end Rati.LogicalInduction.Universal.Groups

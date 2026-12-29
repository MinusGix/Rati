/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.BooleanFrontier
import Rati.LogicalInduction.FourValued

/-!
# Unrestricted markets in Belnap–Dunn evidence streams

The two support bits are independent. Nevertheless, conjunction on positive
observations suffices to replicate all products, since every observation is
a positive observation or its cash complement. Even when negative and
positive reports accumulate together, the general frontier theorem applies.
-/

namespace Rati.LogicalInduction.FourValued

open Observation BooleanFrontier

variable {α : Type*} (release : ℕ → Set (Formula α))

private theorem affine_observation (c : Claim α) :
    ∃ (x : Formula α) (a b : ℚ), ∀ w,
      (system release).eval w c = a + b * (system release).eval w (x, positive) := by
  obtain ⟨x, o⟩ := c
  cases o with
  | positive => exact ⟨x, 0, 1, by simp⟩
  | negative =>
    refine ⟨.neg x, 0, 1, fun w => ?_⟩
    rw [one_mul, zero_add]
    rfl
  | both =>
    refine ⟨.conj x (.neg x), 0, 1, fun w => ?_⟩
    rw [one_mul, zero_add]
    rfl
  | neither =>
    refine ⟨.disj x (.neg x), 1, -1, fun w => ?_⟩
    simp only [system, payoff, gap]
    have bit (b : Bool) : (if !b then 1 else (0 : ℚ)) = 1 + -1 * (if b then 1 else 0) := by
      cases b <;> norm_num
    exact bit _

theorem products (s : Set (α → State)) : Products ((system release).eval '' s) := by
  intro c d
  obtain ⟨x, a, b, hx⟩ := affine_observation release c
  obtain ⟨y, u, v, hy⟩ := affine_observation release d
  have prod : Replicates ((system release).eval '' s)
      (fun z => z (x, positive) * z (y, positive)) := by
    apply (Replicates.coord (.conj x y, positive)).congr
    rintro _ ⟨w, _, rfl⟩
    change (if (interpret w x).1 && (interpret w y).1 then 1 else 0) =
      (if (interpret w x).1 then 1 else 0) * (if (interpret w y).1 then 1 else (0 : ℚ))
    cases (interpret w x).1 <;> cases (interpret w y).1 <;> norm_num
  apply ((((prod.scale (b * v)).add ((Replicates.coord (x, positive)).scale (b * u))).add
    ((Replicates.coord (y, positive)).scale (a * v))).add (Replicates.const (a * u))).congr
  rintro _ ⟨w, _, rfl⟩
  rw [hx, hy]
  ring

theorem eval_injective : Function.Injective (system release).eval := by
  have inj : Function.Injective (fun b : Bool => if b then 1 else (0 : ℚ)) := by
    intro a b
    cases a <;> cases b <;> norm_num
  intro w v h
  exact funext fun i => Prod.ext (inj (congrFun h (.atom i, positive)))
    (inj (congrFun h (.atom i, negative)))

/-- For arbitrary releases and atom types, eventually finitely many
assignments must remain. In this system every assignment is observable. -/
theorem unrestricted_iff :
    (∃ P, IsLogicalInductorStream (system release).stream (system release).eval Set.univ P) ↔
      ∃ n, ((system release).stream.atDay n).Finite := by
  have bounded : ∀ c, ∃ b : ℚ, ∀ w ∈ (system release).stream.atDay 0,
      |(system release).eval w c| ≤ b := by
    intro c
    refine ⟨1, fun w _ => ?_⟩
    obtain ⟨lo, hi⟩ := (system release).unit w c
    rwa [abs_of_nonneg lo]
  rw [products_iff bounded (products release _)]
  simp_rw [Set.finite_image_iff (eval_injective release).injOn]


/-- Negation swaps support bits, so it also preserves the information order. -/
theorem interpret_mono {u v : α → State} (le : u ≤ v) (x : Formula α) :
    interpret u x ≤ interpret v x := by
  have and_mono {a b c d : Bool} (h : a ≤ b) (k : c ≤ d) : (a && c) ≤ (b && d) := by
    simp only [Bool.le_iff_imp, Bool.and_eq_true] at *
    exact fun t => ⟨h t.1, k t.2⟩
  have or_mono {a b c d : Bool} (h : a ≤ b) (k : c ≤ d) : (a || c) ≤ (b || d) := by
    simp only [Bool.le_iff_imp, Bool.or_eq_true] at *
    exact Or.imp h k
  induction x with
  | atom i => exact le i
  | neg x h => exact ⟨h.2, h.1⟩
  | binary op x y h k =>
    cases op
    · exact ⟨and_mono h.1 k.1, or_mono h.2 k.2⟩
    · exact ⟨or_mono h.1 k.1, and_mono h.2 k.2⟩

/-- Atoms where the evidence does not yet force both signs. -/
def openAtoms (n : ℕ) : Set α :=
  {i | ∃ w ∈ (system release).stream.atDay n, w i ≠ (true, true)}

theorem finite_iff_openAtoms (n : ℕ) :
    ((system release).stream.atDay n).Finite ↔ (openAtoms release n).Finite := by
  classical
  constructor
  · intro fin
    have witnesses (i) (hi : i ∈ openAtoms release n) :
        ∃ w ∈ (system release).stream.atDay n, w i ≠ (true, true) ∧
          ∀ j, j ≠ i → w j = (true, true) := by
      obtain ⟨u, hu, ne⟩ := hi
      let w := fun j => if j = i then u i else (true, true)
      have le : u ≤ w := by
        intro j
        by_cases e : j = i
        · simp [w, e]
        · simp only [w, e, ↓reduceIte]
          exact ⟨Bool.le_true _, Bool.le_true _⟩
      refine ⟨w, fun x hx => ?_, by simpa [w] using ne, fun j hj => by simp [w, hj]⟩
      exact Bool.eq_true_of_true_le (show true ≤ (interpret w x).1 from
        (show (interpret u x).1 = true from hu x hx) ▸ (interpret_mono le x).1)
    choose! f live diff other using witnesses
    apply fin.of_injOn (f := f) (fun i hi => live i hi)
    intro i hi j hj e
    by_contra ne
    exact diff i hi ((congrFun e i).trans (other j hj i ne))
  intro fin
  have := fin.to_subtype
  let p := fun w : α → State => fun i : openAtoms release n => w i.val
  apply Set.Finite.of_injOn (f := p) (t := Set.univ) (fun _ _ => trivial) _ Set.finite_univ
  intro w hw v hv e
  funext i
  by_cases hi : i ∈ openAtoms release n
  · exact congrFun e ⟨i, hi⟩
  have forced : ∀ x ∈ (system release).stream.atDay n, x i = (true, true) :=
    fun x hx => by_contra fun ne => hi ⟨x, hx, ne⟩
  exact (forced w hw).trans (forced v hv).symm

/-- Even infinite reports per day are allowed. All but finitely many atoms
must be forced to the contradictory state by one common date. -/
theorem unrestricted_iff_openAtoms :
    (∃ P, IsLogicalInductorStream (system release).stream (system release).eval Set.univ P) ↔
      ∃ n, (openAtoms release n).Finite := by
  rw [unrestricted_iff]
  exact exists_congr (finite_iff_openAtoms release)

/-- Each formula inspects only finitely many atoms. -/
private theorem finite_support (x : Formula α) :
    ∃ s : Set α, s.Finite ∧ ∀ w : α → State, (∀ i ∈ s, w i = (true, true)) →
      interpret w x = (true, true) := by
  induction x with
  | atom i => exact ⟨{i}, Set.finite_singleton i, fun _ h => h i rfl⟩
  | neg x ih =>
    obtain ⟨s, hs, ok⟩ := ih
    exact ⟨s, hs, fun w h => congrArg Prod.swap (ok w h)⟩
  | binary op x y hx hy =>
    obtain ⟨s, hs, left⟩ := hx
    obtain ⟨t, ht, right⟩ := hy
    refine ⟨s ∪ t, hs.union ht, fun w h => ?_⟩
    change combine op (interpret w x) (interpret w y) = _
    rw [left w (fun i hi => h i (.inl hi)), right w (fun i hi => h i (.inr hi))]
    cases op <;> rfl

/-- With finitely many reports per date, no amount of eventual evidence
can compensate for an infinite supply of fresh atoms. -/
theorem unrestricted_iff_finite_atoms (finite : ∀ d, (release d).Finite) :
    (∃ P, IsLogicalInductorStream (system release).stream (system release).eval Set.univ P) ↔
      Finite α := by
  classical
  constructor
  · intro safe
    obtain ⟨n, fin⟩ := (unrestricted_iff_openAtoms release).mp safe
    choose s hs works using (finite_support (α := α))
    have seen := (Set.finite_Iic n).biUnion (t := release) (fun d _ => finite d)
    have used := seen.biUnion (t := s) (fun x _ => hs x)
    apply Set.finite_univ_iff.mp
    apply (fin.union used).subset
    intro i _
    by_cases mem : i ∈ ⋃ x ∈ (⋃ d ∈ Set.Iic n, release d), s x
    · exact .inr mem
    let w := fun j => if i = j then (false, false) else (true, true)
    refine .inl ⟨w, ?_, by simp [w]⟩
    rintro x ⟨d, hd, hx⟩
    apply congrArg Prod.fst (works x w _)
    intro j hj
    have ne : i ≠ j := by
      rintro rfl
      exact mem (Set.mem_biUnion (Set.mem_biUnion hd hx) hj)
    simp [w, ne]
  intro _
  exact (unrestricted_iff_openAtoms release).mpr ⟨0, Set.toFinite _⟩

end Rati.LogicalInduction.FourValued

/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.BranchEndpointSharpReduction

/-!
# Removing the central path

With at least one error to spend, every prefix of the central path still
occurs after we remove that path. Neither the financing problem nor the
mistake bound changes. Yet every remaining path eventually settles on a
single bit, and every finite subfamily admits the endpoint budget.
-/

namespace Rati.LogicalInduction.Branching.Odds

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {G : R} {S T : Set Path} {x y z : Path} {n d : ℕ}

/-- Only the collection of possible finite prefixes matters, including
when the bound has no slack. -/
theorem Finance.of_prefix_cover (h : Finance S G)
    (cover : ∀ x ∈ T, ∀ n, ∃ y ∈ S, Same x y n) : Finance T G := by
  obtain ⟨A, cert⟩ := h.reserves
  refine Reserves.finance (A := A) ⟨cert.online, ?_, ?_, ?_⟩
  · intro x hx n b
    obtain ⟨y, hy, same⟩ := cover x hx n
    rw [cert.online _ _ _ same]
    exact cert.unit y hy n b
  · intro x hx n b
    obtain ⟨y, hy, same⟩ := cover x hx (n+1)
    rw [cert.online _ _ _ same, cert.online _ _ _ (same.mono (Nat.le_succ n)),
      same _ (Nat.lt_succ_self n)]
    exact cert.carry y hy n b
  · intro x hx
    obtain ⟨y, hy, same⟩ := cover x hx 0
    rw [cert.online _ _ _ same]
    exact cert.start y hy

namespace Endpoint

/-- Require at least one deviation from the initial prediction path. -/
def deviations (x : Path) (d : ℕ) : Set Path := {y | y ∈ family x d ∧ y ≠ x}

theorem deviations_constant (h : y ∈ deviations x d) : EventuallyConstant y := by
  obtain ⟨i, diff⟩ := Function.ne_iff.mp h.2
  obtain ⟨k, hit⟩ := eventual h.1
  refine ⟨max i k, y (max i k), fun j hj => ?_⟩
  induction hj with
  | refl => rfl
  | @step j le ih =>
    change max i k ≤ j at le
    have off : ¬ Same y x (j+1) := fun eq => diff (eq i (by omega))
    rw [← hit (j+1) (by omega), follow_off off]
    exact ih

theorem deviations_primrec (h : y ∈ deviations x d) : Primrec y := by
  obtain ⟨n, b, tail⟩ := deviations_constant h
  apply ((Primrec.list_getD b).comp (.const (Effective.history y n)) .id).of_eq
  intro i
  rw [List.getD_eq_getElem?_getD, id_eq]
  rcases lt_or_ge i n with hi | hi
  · rw [Effective.get_history y hi]
    rfl
  · rw [List.getElem?_eq_none (by simpa using hi), tail i hi]
    rfl

theorem deviations_cover (hd : 0 < d) (y : Path) (hy : y ∈ family x d) (n : ℕ) :
    ∃ z ∈ deviations x d, Same y z n := by
  by_cases eq : y = x
  · subst y
    obtain ⟨z, hz, same, tail, _⟩ := deviate (x := x) (y := x) (n := n) (d := d)
      (by rw [hit_zero]; omega)
    refine ⟨z, ⟨hz, ?_⟩, same.symm⟩
    rintro rfl
    have bad := tail n le_rfl
    rw [follow_on (Same.refl _ _)] at bad
    simp at bad
  exact ⟨y, ⟨hy, eq⟩, Same.refl _ _⟩

theorem deviations_rank (x : Path) (hd : 0 < d) :
    Splits (deviations x d) d ∧ ¬ Splits (deviations x d) (d+1) := by
  refine ⟨?_, fun h => rank_upper x d (h.mono fun _ hx => hx.1)⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  by_contra low
  obtain ⟨f, online, fit⟩ := mistakes_iff.mpr low
  refine mistakes_iff.mp ⟨f, online, ?_⟩ (rank_lower x (k+1))
  intro y hy n
  obtain ⟨z, hz, same⟩ := deviations_cover hd y hy n
  rw [errors_online online _ _ _ same]
  exact fit z hz n

theorem deviations_iff (hd : 0 < d) :
    Finance (deviations x d) G ↔ Finance (family x d) G :=
  ⟨fun h => h.of_prefix_cover (deviations_cover hd),
   fun h => h.of_prefix_cover fun y hy n => ⟨y, hy.1, Same.refl y n⟩⟩

private theorem change_tail (same : Same x z n) (diff : ¬ Same y x n) (i : ℕ) :
    follow x y i = follow z y i := by
  rcases lt_or_ge i n with hi | hi
  · have old := same.mono hi.le
    by_cases eq : Same y x i
    · rw [follow_on eq, follow_on (eq.trans old), same i hi]
    · rw [follow_off eq, follow_off (fun h => eq (h.trans old.symm))]
  · rw [follow_off (fun h => diff (h.mono hi)),
      follow_off (fun h => diff ((h.mono hi).trans same.symm))]

/-- A uniform deadline for the first deviation suffices for exact financing.
Replace the unused tail of the central path by a constant. -/
theorem finance_of_deadline (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (sub : S ⊆ family x d) (gap : ∀ y ∈ S, ¬ Same y x n) :
    Finance S ((6:R)*5^d) := by
  let z : Path := fun i => if i < n then x i else false
  have same : Same x z n := fun _ hi => (ite_eq_left hi).symm
  have tail : EventuallyConstant z := ⟨n, false, fun _ hi => ite_eq_right (not_lt.mpr hi)⟩
  apply (inflate d (constant_finance R tail)).of_prefix_cover
  intro y hy i
  refine ⟨y, fun j => ?_, Same.refl _ _⟩
  have eq : follow x y = follow z y := funext (change_tail same (gap y hy))
  unfold errors
  rw [← eq]
  exact sub hy j

/-- Every finite set of deviating paths has a common deadline. -/
theorem deviations_finite (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (sub : S ⊆ deviations x d) (finite : S.Finite) : Finance S ((6:R)*5^d) := by
  have diff (y : Path) (hy : y ∈ S) := Function.ne_iff.mp (sub hy).2
  choose! i hi using diff
  obtain ⟨n, bound⟩ := (finite.image i).exists_le
  exact finance_of_deadline R (n := n+1) (x := x) (fun _ hy => (sub hy).1)
    fun y hy eq => hi y hy (eq _ (Nat.lt_succ_of_le (bound _ ⟨y, hy, rfl⟩)))

end Endpoint

end Rati.LogicalInduction.Branching.Odds

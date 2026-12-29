/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveReaderLimit
import Rati.LogicalInduction.EffectiveReaderExistence

/-!
# Consistency, compactness and finite questions

The answer patterns in the finite criterion can be made coherent.
Moreover any choice that can be settled with finitely many queries at
each possible answer vector has a finite support independent of that
vector. The support can still depend on the entire previous history.
-/

namespace Rati.LogicalInduction.Universal.Effective.Reader

variable {ι Φ World : Type*} {test : ι → ℚ → Bool} {claim : ℕ → Φ}
  {W : WorldStream World} {eval : World → Φ → ℚ}
  {P Q : Market Φ ℚ} {p : Φ → ℚ} {c : ℚ}

variable {a : ℚ} {v : ι → Bool} {κ : Type*}

def answers (test : ι → ℚ → Bool) (d : ℚ) (i : ι) : Bool := test i d

/-- Agreement on a finite set of tests, for arbitrary answer vectors. -/
def Match (S : Finset ι) (x y : ι → Bool) : Prop := ∀ i ∈ S, x i = y i

theorem Match.mono {S T : Finset ι} {x y : ι → Bool}
    (h : Match T x y) (sub : S ⊆ T) : Match S x y := fun i hi => h i (sub hi)

theorem pattern_eq_iff (S : Finset ι) (d e : ℚ) :
    pattern test S d = pattern test S e ↔ Match S (answers test d) (answers test e) := by
  constructor
  · intro h i hi
    apply Bool.eq_iff_iff.mpr
    simpa [answers, pattern, hi] using (Finset.ext_iff.mp h i)
  intro h
  exact Finset.filter_congr fun i hi => by rw [show test i d = test i e from h i hi]

/-- Every basic neighborhood of the same answer vector occurs densely.
The vector itself need never occur. -/
def Center (test : ι → ℚ → Bool) (a c : ℚ) (v : ι → Bool) : Prop :=
  ∀ S : Finset ι, ∀ l u : ℚ, a < l → l < u → u < c →
    ∃ d : ℚ, l < d ∧ d < u ∧ Match S (answers test d) v

theorem thick_iff_center : Thick test c ↔ ∃ v, Center test 0 c v := by
  classical
  constructor
  · intro rich
    obtain ⟨v, agree⟩ := consistent_answers (fun T i => decide (i ∈ rich.label T))
    refine ⟨v, fun S l u lo lt hi => ?_⟩
    obtain ⟨T, sub, h⟩ := agree S
    obtain ⟨d, dl, du, ans⟩ := (rich T).choose_spec l u lo lt hi
    refine ⟨d, dl, du, fun i mem => ?_⟩
    change pattern test T d = rich.label T at ans
    rw [← h i mem, ← ans]
    simp [answers, pattern, sub mem]
  rintro ⟨v, center⟩ S
  refine ⟨S.filter fun i => v i, fun l u lo lt hi => ?_⟩
  obtain ⟨d, dl, du, hit⟩ := center S l u lo lt hi
  exact ⟨d, dl, du, Finset.filter_congr fun i mem => by
    rw [show test i d = v i from hit i mem]⟩

/-- Local termination on every binary answer vector. -/
def Total (f : (ι → Bool) → κ) : Prop :=
  ∀ v, ∃ S : Finset ι, ∀ w, Match S w v → f w = f v

/-- When even inconsistent vectors must be handled, adaptively choosing
which question to ask does not change finite determination. -/
theorem total_iff_finite (f : (ι → Bool) → κ) :
    Total f ↔ ∃ S : Finset ι, ∀ x y, Match S x y → f x = f y := by
  constructor
  · intro done
    by_contra! fail
    choose x y same diff using fail
    obtain ⟨v, cluster⟩ := consistent_answers x
    obtain ⟨S, hit⟩ := done v
    obtain ⟨T, sub, agree⟩ := cluster S
    have both : Match S (y T) v := fun i hi =>
      (same T i (sub hi)).symm.trans (agree i hi)
    exact diff T ((hit _ agree).trans (hit _ both).symm)
  rintro ⟨S, works⟩ v
  exact ⟨S, fun w => works w v⟩

theorem Center.map {f : κ → (ι → Bool) → Bool}
    (center : Center test a c v) (total : ∀ j, Total (f j)) :
    Center (fun j d => f j (answers test d)) a c (fun j => f j v) := by
  classical
  choose ask hit using fun j => total j v
  intro S l u lo lt hi
  obtain ⟨d, dl, du, ok⟩ := center (S.biUnion ask) l u lo lt hi
  refine ⟨d, dl, du, fun j hj => hit j _ (ok.mono ?_)⟩
  exact fun _ hm => Finset.mem_biUnion.mpr ⟨j, hj, hm⟩

/-- Each derived question may inspect its own finite set, even when the
union over all derived questions is infinite. -/
theorem Room.map {f : κ → (ι → Bool) → Bool} (room : Room test) (total : ∀ j, Total (f j)) :
    Room (fun j d => f j (answers test d)) := by
  obtain ⟨c, pos, le, rich⟩ := room
  obtain ⟨v, center⟩ := thick_iff_center.mp rich
  exact ⟨c, pos, le, thick_iff_center.mpr ⟨_, center.map total⟩⟩

end Rati.LogicalInduction.Universal.Effective.Reader

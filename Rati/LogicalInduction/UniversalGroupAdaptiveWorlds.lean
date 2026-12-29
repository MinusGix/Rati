/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalGroupAdaptiveCheck
import Rati.LogicalInduction.UniversalGroupConstant
import Rati.LogicalInduction.UniversalGroupEffectiveDates

/-!
# Signed singleton worlds with enumerable support exclusions

Every row has its own pair of coordinates, with only one active in
each nonzero world. If a certificate is found, one coordinate becomes
silent from its certified date onwards. Each finite support test needs
only negative information from this search.
No bound on the time to discover the certificate is assumed.
-/

namespace Rati.LogicalInduction.Universal.Groups.Program.Diagonal

open Nat.Partrec (Code)
open Encodable (encode)
open Finset

/-- At most one coordinate, still live. -/
def AllowedAt (i : ℕ) (F : Finset ℕ) : Prop :=
  (∀ j ∈ F, ∀ k ∈ F, j = k) ∧ ∀ j ∈ F, ∀ s, ¬ Excludes i j s

def worlds : WorldStream (ℕ → ℚ) where
  atDay i := (stream ℚ {F | AllowedAt i F}).atDay i
  anti _ _ le := by
    rintro w ⟨cube, F, ⟨same, keep⟩, off⟩
    exact ⟨cube, F, ⟨same, fun j hj s hit => keep j hj s
      ⟨hit.1, hit.2.1.trans le, hit.2.2⟩⟩, off⟩

theorem boxes : Boxes worlds :=
  ⟨fun _ _ hw => hw.1, fun i => (Groups.boxes (R := ℚ) {F | AllowedAt i F}).fill i⟩

theorem zero (i : ℕ) : (0 : ℕ → ℚ) ∈ worlds.atDay i :=
  ⟨by simp, ∅, by simp [AllowedAt], fun _ _ => rfl⟩

theorem live (i : ℕ) : (worlds.atDay i).Nonempty := ⟨_, zero i⟩

theorem together (i : ℕ) (F : Finset ℕ) : Together worlds i F ↔ AllowedAt i F := by
  constructor
  · rintro ⟨w, ⟨_, A, ⟨same, keep⟩, off⟩, active⟩
    have sub : F ⊆ A := fun j hj => by_contradiction fun out => active j hj (off j out)
    exact ⟨fun j hj k hk => same j (sub hj) k (sub hk), fun j hj => keep j (sub hj)⟩
  intro h
  refine ⟨fun j => if j ∈ F then 1 else 0, ⟨fun j => ?_, F, h, fun j hj => ite_eq_right hj⟩, ?_⟩
  · dsimp only
    split <;> simp
  exact fun j hj => by simp [hj]

theorem sparse (i : ℕ) (F : Finset ℕ) (h : Together worlds i F) : F.card ≤ 1 :=
  Finset.card_le_one.mpr fun j hj k hk => ((together i F).mp h).1 j hj k hk

theorem base : (persistent worlds).Nonempty := persistent_nonempty.mpr live

theorem grouping : EffectiveGrouping (persistent worlds) :=
  EffectiveGrouping.of_bounded_size (K := 1) fun F h => sparse 0 F (h 0)

private def Pass (p : ℕ × List ℕ) (s : ℕ) : Prop :=
  (∀ j ∈ p.2, ∀ k ∈ p.2, j = k) ∧ ∀ j ∈ p.2, ¬ Excludes p.1 j s

private theorem pass_of_test {test : ℕ → ℕ × ℕ → Prop} (eff : PrimrecRel test) :
    PrimrecRel fun (p : ℕ × List ℕ) s =>
      (∀ j ∈ p.2, ∀ k ∈ p.2, j = k) ∧ ∀ j ∈ p.2, ¬ test j (p.1, s) := by
  have rel : PrimrecRel fun j k : ℕ => j = k := Primrec.eq
  have all : PrimrecPred fun xs : List ℕ => ∀ j ∈ xs, ∀ k ∈ xs, j = k :=
    rel.swap.forall_mem_list.swap.forall_mem_list.comp .id .id
  exact (all.comp (Primrec.snd.comp .fst)).and
    (eff.not.forall_mem_list.comp (Primrec.snd.comp .fst)
      ((Primrec.fst.comp .fst).pair .snd))

private theorem pass_prim : PrimrecRel Pass := pass_of_test excludes_prim

private theorem together_iff (p : ℕ × List ℕ) :
    Together worlds p.1 p.2.toFinset ↔ ∀ s, Pass p s := by
  simp only [together, AllowedAt, List.mem_toFinset, Pass]
  exact ⟨fun h s => ⟨h.1, fun j hj => h.2 j hj s⟩,
    fun h => ⟨(h 0).1, fun j hj s => (h s).2 j hj⟩⟩

/-- One uniform search recognizes all impossible finite supports. -/
theorem drop : REPred fun p : ℕ × List ℕ => ¬ Together worlds p.1 p.2.toFinset := by
  classical
  have test : PrimrecPred fun z : (ℕ × List ℕ) × ℕ => ¬ Pass z.1 z.2 := pass_prim.not
  have search : Partrec (fun p : ℕ × List ℕ =>
      Nat.rfind fun s => Part.some (decide (¬ Pass p s))) :=
    Partrec.rfind test.decide.to_comp.partrec
  apply search.dom_re.of_eq
  intro p
  let f : ℕ →. Bool := fun s => Part.some (decide (¬ Pass p s))
  refine (Nat.rfind_dom (p := f)).trans ?_
  simp [f, together_iff]

/-- The same evidence admits computable reconstruction of all constant targets. -/
theorem constants : ∃ ask publish, SucceedsOn worlds ask publish :=
  (succeedsOn_iff boxes (exclusions_of_daily drop)).mpr ⟨base, grouping⟩

/-- A mathematical decoder without an effectiveness requirement works
even on moving targets with the usual admissible noise. -/
theorem decoder : HasDecoder worlds :=
  boxes.possible_iff.mpr ⟨base, grouping.grouped⟩

end Rati.LogicalInduction.Universal.Groups.Program.Diagonal

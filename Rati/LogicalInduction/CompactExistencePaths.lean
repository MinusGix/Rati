/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactExistenceMenus
import Rati.LogicalInduction.CompactProfileTeam

/-!
# Existence with at most countably many price paths

A finite supply of nontrivial cells leaves at most countably many
admissible paths. Fixing a path recovers the truth conditions for a
single trader and a countable family. The remaining quantifier is a
finite or countable union, depending on the available menus.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Existence

open Profile (Bits Path Strategy quote tape)
open OpenFrontier Universal.Effective

variable {I : Type*} {T : Family I} {D : Prices}
  {u v : Bits} {P Q : Path} {i n j k : ℕ} {L : Bits → List ℕ → Prop}
variable {S : Set Bits} {a : ℕ → ℕ}

abbrev Paths (D : Prices) := {P : Path // Admits D P}

def restrict (P : Paths D) (c : Many D) : D c.val.1 c.val.2 :=
  ⟨P.val c.val.1 c.val.2, P.property _ _⟩

theorem restrict_injective : Function.Injective (restrict (D := D)) := by
  intro P Q eq
  apply Subtype.ext
  funext n j
  by_contra ne
  have hit : (n, j) ∈ Many D := ⟨_, P.property n j, _, Q.property n j, ne⟩
  exact ne (congrArg Subtype.val (congrFun eq ⟨_, hit⟩))

theorem countable_paths (few : (Many D).Finite) : Countable (Paths D) := by
  classical
  let := few.fintype
  exact (restrict_injective (D := D)).countable

theorem finite_paths (few : (Many D).Finite) (thin : FiniteMenus D) : Finite (Paths D) := by
  classical
  let := few.fintype
  let (c : Many D) : Fintype (D c.val.1 c.val.2) := (thin _ _).fintype
  exact Finite.of_injective _ (restrict_injective (D := D))

def atPath (T : Family I) (P : Path) : Set Bits :=
  {u | Protects bits bitPayoff (T u) P}

def sheet (T : Family I) (P : Path) :=
  records (fun _ : I => fun _ : Bits => bits) (fun _ => bitPayoff)
    (fun _ _ => P) (fun i x => T x i P)

theorem Local.sheet_read (h : Local T) (P : Path) : Pointwise (Existence.sheet T P) :=
  (records_daily (eval := fun _ => bitPayoff) (fun _ n j => Reads.const (P n j))
    (h.compose (f := id) (g := fun _ => P) Reads.get (fun _ _ => Reads.const _))
    (fun _ n => Reads.const (bits.atDay n))).pointwise

theorem Local.at_one {T : Family Unit} (h : Local T) (P : Path) :
    Profile.Single (atPath T P) := by
  have eq : atPath T P = Profile.Passes (sheet T P) () := by
    ext u
    rw [atPath, Set.mem_ofPred_eq, protects_iff]
    exact ⟨fun ok => ok (), fun ok _ => ok⟩
  rw [eq]
  exact Profile.single (h.sheet_read P) ()

theorem Local.at_many {T : Family ℕ} (h : Local T) (P : Path) :
    Profile.PiThree (atPath T P) := by
  have eq : atPath T P = {u | Safe (sheet T P) u} := Set.ext fun _ => protects_iff
  rw [eq]
  exact Profile.countable (h.sheet_read P)

theorem path_union (T : Family I) (D : Prices) :
    region T D = {u | ∃ P : Paths D, u ∈ atPath T P.val} := by
  ext u
  exact ⟨fun ⟨P, ok, safe⟩ => ⟨⟨P, ok⟩, safe⟩, fun ⟨P, safe⟩ => ⟨_, P.property, safe⟩⟩

theorem sequence_union (T : Family I) (live : Live D) (few : (Many D).Finite) :
    ∃ q : ℕ → Path, region T D = {u | ∃ n, u ∈ atPath T (q n)} := by
  obtain ⟨P, ok⟩ := live
  let : Nonempty (Paths D) := ⟨P, ok⟩
  let := countable_paths few
  obtain ⟨p, onto⟩ := exists_surjective_nat (Paths D)
  refine ⟨fun n => (p n).val, ?_⟩
  rw [path_union]
  ext u
  exact ⟨fun ⟨Q, safe⟩ => by obtain ⟨n, rfl⟩ := onto Q; exact ⟨n, safe⟩,
    fun ⟨n, safe⟩ => ⟨p n, safe⟩⟩

/-- A countable union of Gδ sets, equivalently the complement of
a countable intersection of Fσ sets. -/
def SigmaThree (S : Set Bits) := Profile.PiThree Sᶜ

def SigmaFour (S : Set Bits) :=
  ∃ A : ℕ → Set Bits, (∀ i, Profile.PiThree (A i)) ∧ ∀ u, u ∈ S ↔ ∃ i, u ∈ A i

theorem one_upper {T : Family Unit} (h : Local T) (live : Live D) (few : (Many D).Finite) :
    SigmaThree (region T D) := by
  obtain ⟨q, eq⟩ := sequence_union T live few
  have form : (region T D)ᶜ = {u | ∀ i, u ∈ (atPath T (q i))ᶜ} := by
    rw [eq]
    exact Set.ext fun _ => not_exists
  unfold SigmaThree
  rw [form]
  exact Profile.PiThree.all fun i => (h.at_one (q i)).both.2

theorem many_upper {T : Family ℕ} (h : Local T) (live : Live D) (few : (Many D).Finite) :
    SigmaFour (region T D) := by
  obtain ⟨q, eq⟩ := sequence_union T live few
  exact ⟨_, fun i => h.at_many (q i), fun u => Set.ext_iff.mp eq u⟩

theorem piThree_borel (h : Profile.PiThree S) : Borel S := by
  obtain ⟨A, closed, law⟩ := h
  rw [show S = {u | ∀ i, u ∈ A i} from Set.ext law]
  exact Borel.all fun i => profile_borel (closed i)

theorem SigmaThree.borel (h : SigmaThree S) : Borel S := by
  simpa only [compl_compl] using (piThree_borel (S := Sᶜ) h).compl

theorem SigmaFour.borel (h : SigmaFour S) : Borel S := by
  obtain ⟨A, closed, law⟩ := h
  rw [show S = {u | ∃ i, u ∈ A i} from Set.ext law]
  exact Borel.union fun i => piThree_borel (closed i)

end Existence

end Rati.LogicalInduction.Compact

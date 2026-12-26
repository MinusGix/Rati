/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Condensation.Approximate
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Conditioned scores and their excess over joint entropy

All nonempty contribution sets are available as slots. Upper families can
be built by inserting slots after all their strict supersets. This gives a
monotone defect and a single global equality test for modularity.
-/

@[expose] public section
noncomputable section

namespace Rati.Condensation

abbrev Family (I : Type) := Finset (Finset I)

variable {I : Type} [Fintype I] [DecidableEq I]

/-- The empty slot is unused. -/
def Upper (F : Family I) : Prop :=
  ∀ B ∈ F, B.Nonempty ∧ ∀ C, B ⊆ C → C ∈ F

def cone (B : Finset I) : Family I := Finset.univ.filter fun C => B ⊆ C

def touch (A : Finset I) : Family I := Finset.univ.filter fun B => ∃ i ∈ A, i ∈ B

@[simp] theorem mem_cone {B C : Finset I} : C ∈ cone B ↔ B ⊆ C := by simp [cone]

@[simp] theorem mem_touch {A B : Finset I} :
    B ∈ touch A ↔ ∃ i ∈ A, i ∈ B := by simp [touch]

theorem touch_one (i : I) : touch {i} = cone {i} := by ext; simp

theorem cone_insert (i : I) (A : Finset I) :
    cone (insert i A) = cone {i} ∩ cone A := by
  ext
  simp [Finset.insert_subset_iff]

theorem upper_touch (A : Finset I) : Upper (touch A) := by
  intro B hb
  obtain ⟨i, hi, hib⟩ := mem_touch.mp hb
  exact ⟨⟨i, hib⟩, fun _ h => mem_touch.mpr ⟨i, hi, h hib⟩⟩

theorem upper_cone {A : Finset I} (ha : A.Nonempty) : Upper (cone A) := by
  intro B hb
  exact ⟨ha.mono (mem_cone.mp hb), fun _ h => mem_cone.mpr ((mem_cone.mp hb).trans h)⟩

namespace Upper

variable {F G : Family I}

theorem all (h : Upper F) : F ⊆ touch Finset.univ := by
  intro B hb
  obtain ⟨i, hi⟩ := (h _ hb).1
  exact mem_touch.mpr ⟨i, Finset.mem_univ _, hi⟩

omit [Fintype I] in
theorem union (h : Upper F) (k : Upper G) : Upper (F ∪ G) := by
  intro B hb
  rcases Finset.mem_union.mp hb with b | b
  · exact ⟨(h B b).1, fun C c => Finset.mem_union_left _ ((h B b).2 C c)⟩
  · exact ⟨(k B b).1, fun C c => Finset.mem_union_right _ ((k B b).2 C c)⟩

omit [Fintype I] in
theorem inter (h : Upper F) (k : Upper G) : Upper (F ∩ G) := by
  intro B hb
  obtain ⟨b, b'⟩ := Finset.mem_inter.mp hb
  exact ⟨(h B b).1, fun C c => Finset.mem_inter.mpr ⟨(h B b).2 C c, (k B b').2 C c⟩⟩

omit [Fintype I] in
/-- Remove a minimal element outside F, preserving upward closure. -/
theorem peel (h : Upper F) (k : Upper G) (lt : F ⊂ G) :
    ∃ B ∈ G, F ⊆ G.erase B ∧ Upper (G.erase B) := by
  obtain ⟨C, hc, hn⟩ := (Finset.ssubset_iff_of_subset lt.1).mp lt
  obtain ⟨B, hb, least⟩ := Finset.exists_min_image (G \ F) Finset.card
    ⟨C, Finset.mem_sdiff.mpr ⟨hc, hn⟩⟩
  obtain ⟨bg, bf⟩ := Finset.mem_sdiff.mp hb
  refine ⟨B, bg, Finset.subset_erase.mpr ⟨lt.1, bf⟩, ?_⟩
  intro D hd
  obtain ⟨ne, dg⟩ := Finset.mem_erase.mp hd
  refine ⟨(k D dg).1, fun T sub => Finset.mem_erase.mpr ⟨?_, (k D dg).2 T sub⟩⟩
  rintro rfl
  have df : D ∉ F := fun hd => bf ((h D hd).2 _ sub)
  exact ne (Finset.eq_of_subset_of_card_le sub (least D (Finset.mem_sdiff.mpr ⟨dg, df⟩)))

theorem peel_sets (k : Upper G) {B : Finset I} (hb : B ∈ G) :
    cone B ∪ G.erase B = G ∧ cone B ∩ G.erase B = (cone B).erase B := by
  constructor
  · apply Finset.Subset.antisymm
    · exact Finset.union_subset (fun C hc => (k B hb).2 C (mem_cone.mp hc))
        (Finset.erase_subset _ _)
    · intro C hc
      by_cases e : C = B
      · subst C; exact Finset.mem_union_left _ (mem_cone.mpr (Finset.Subset.refl _))
      · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨e, hc⟩)
  · ext C
    simp only [Finset.mem_inter, Finset.mem_erase, mem_cone]
    exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, (k B hb).2 C h.2⟩⟩

end Upper

namespace Rank

variable (r : Rank (Family I))

/-- Charge a slot only for the information beyond all strict supersets. -/
def charge (B : Finset I) := r.H (cone B) - r.H ((cone B).erase B)

def cost (F : Family I) := ∑ B ∈ F, r.charge B

def defect (F : Family I) := r.cost F - r.H F

theorem cost_modular (F G : Family I) :
    r.cost (F ∪ G) + r.cost (F ∩ G) = r.cost F + r.cost G := Finset.sum_union_inter

/-- The increment of the defect is exactly a conditional dependence gap. -/
theorem step {G : Family I} (k : Upper G) {B : Finset I} (hb : B ∈ G) :
    r.defect G = r.defect (G.erase B) + r.gap (cone B) (G.erase B) := by
  obtain ⟨hu, hi⟩ := k.peel_sets hb
  have eq : r.cost (G.erase B) + r.charge B = r.cost G := Finset.sum_erase_add _ _ hb
  unfold charge at eq
  unfold defect gap
  rw [show cone B ⊔ G.erase B = G from hu,
      show cone B ⊓ G.erase B = (cone B).erase B from hi]
  linarith

theorem defect_mono {F G : Family I} (h : Upper F) (k : Upper G) (sub : F ⊆ G) :
    r.defect F ≤ r.defect G := by
  induction G using Finset.strongInductionOn with
  | _ G ih =>
    by_cases he : G ⊆ F
    · rw [Finset.Subset.antisymm sub he]
    obtain ⟨B, hb, hs, hu⟩ := h.peel k ⟨sub, he⟩
    rw [r.step k hb]
    exact (ih _ (Finset.erase_ssubset hb) hu hs).trans (le_add_of_nonneg_right (r.gap_nonneg _ _))

theorem defect_nonneg (zero : r.H ∅ = 0) {F : Family I} (h : Upper F) : 0 ≤ r.defect F := by
  have e : r.defect ∅ = 0 := by simp [defect, cost, zero]
  rw [← e]
  exact r.defect_mono (fun _ h => (Finset.notMem_empty _ h).elim) h (Finset.empty_subset _)

theorem gap_le_global (zero : r.H ∅ = 0) {F G : Family I} (h : Upper F) (k : Upper G) :
    r.gap F G ≤ r.defect (touch Finset.univ) := by
  rw [r.gap_eq_defects r.cost F G (r.cost_modular F G)]
  have bound := r.defect_mono (h.union k) (upper_touch _) (h.union k).all
  have smaller := r.defect_mono (h.inter k) h Finset.inter_subset_left
  have pos := r.defect_nonneg zero k
  unfold defect at *
  change r.cost (F ∪ G) - r.H (F ∪ G) + (r.cost (F ∩ G) - r.H (F ∩ G)) - _ - _ ≤ _
  linarith

/-- A single total-cost equality is equivalent to modularity on all upper families. -/
theorem global_zero_iff (zero : r.H ∅ = 0) :
    r.defect (touch Finset.univ) = 0 ↔
    ∀ F G, Upper F → Upper G → r.gap F G = 0 := by
  constructor
  · intro eq F G h k
    exact le_antisymm ((r.gap_le_global zero h k).trans_eq eq) (r.gap_nonneg F G)
  · intro gaps
    suffices ∀ G, Upper G → r.defect G = 0 from this _ (upper_touch _)
    intro G h
    induction G using Finset.strongInductionOn with
    | _ G ih =>
      by_cases e : G = ∅
      · subst G; simp [defect, cost, zero]
      have empty : Upper (∅ : Family I) := fun _ he => (Finset.notMem_empty _ he).elim
      obtain ⟨B, hb, _, hu⟩ := empty.peel h (Finset.empty_ssubset.mpr
        (Finset.nonempty_iff_ne_empty.mpr e))
      rw [r.step h hb, ih _ (Finset.erase_ssubset hb) hu,
        gaps _ _ (upper_cone (h B hb).1) hu, add_zero]

end Rank
end Rati.Condensation

/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.Canonical

/-!
# One conditional independence check per nonempty contribution set

The comparison family for B consists of its strict supersets and all sets
incomparable with B. Testing the cone against this maximal family suffices
even for models with many constant slots.
-/

noncomputable section
namespace Rati.Condensation

variable {I : Type} [Fintype I] [DecidableEq I]

def outside (B : Finset I) : Family I := Finset.univ.filter fun C => ¬ C ⊆ B

@[simp] theorem mem_outside {B C : Finset I} : C ∈ outside B ↔ ¬ C ⊆ B := by
  simp [outside]

theorem upper_outside (B : Finset I) : Upper (outside B) := by
  intro C hc
  have hn := mem_outside.mp hc
  exact ⟨Finset.nonempty_iff_ne_empty.mpr (fun h => hn (h ▸ Finset.empty_subset _)),
    fun _ sub => mem_outside.mpr (fun h => hn (sub.trans h))⟩

theorem cone_inter_outside (B : Finset I) :
    cone B ∩ outside B = (cone B).erase B := by
  ext C
  simp only [Finset.mem_inter, mem_cone, mem_outside, Finset.mem_erase]
  exact ⟨fun h => ⟨fun he => h.2 (he ▸ Finset.Subset.refl _), h.1⟩,
    fun h => ⟨h.2, fun he => h.1 (Finset.Subset.antisymm he h.2)⟩⟩

namespace Rank

variable (r : Rank (Family I))

/-- Moving from the earlier slots of any supersets-first ordering to the
maximal set of possible earlier slots can only increase the gap. -/
theorem step_le_local {G : Family I} (h : Upper G) {B : Finset I}
    (hb : B ∈ G) (up : Upper (G.erase B)) :
    r.gap (cone B) (G.erase B) ≤ r.gap (cone B) (outside B) := by
  have sub : G.erase B ⊆ outside B := by
    intro C hc
    exact mem_outside.mpr (fun cb => Finset.notMem_erase B G ((up C hc).2 B cb))
  have hi : G ∩ outside B = G.erase B := by
    ext C
    constructor
    · intro hc
      obtain ⟨cg, cn⟩ := Finset.mem_inter.mp hc
      exact Finset.mem_erase.mpr ⟨fun he => mem_outside.mp cn (he ▸ Finset.Subset.refl _), cg⟩
    · exact fun hc => Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase hc, sub hc⟩
  obtain ⟨hu, he⟩ := h.peel_sets hb
  have union : G ∪ outside B = cone B ∪ outside B := by
    calc
      _ = (cone B ∪ G.erase B) ∪ outside B := congrArg (· ∪ outside B) hu.symm
      _ = _ := by rw [Finset.union_assoc, Finset.union_eq_right.mpr sub]
  have sm : r.H (G ∪ outside B) + r.H (G ∩ outside B) ≤ r.H G + r.H (outside B) :=
    r.submod _ _
  rw [union, hi] at sm
  unfold gap
  simp only [show cone B ⊔ G.erase B = G from hu,
    show cone B ⊓ G.erase B = (cone B).erase B from he,
    show cone B ⊓ outside B = (cone B).erase B from cone_inter_outside B]
  change r.H _ + r.H _ - r.H _ - r.H _ ≤
    r.H _ + r.H _ - r.H (cone B ∪ outside B) - r.H _
  linarith

theorem global_zero_iff_local (zero : r.H ∅ = 0) :
    r.defect (touch Finset.univ) = 0 ↔
      ∀ B : Finset I, B.Nonempty → r.gap (cone B) (outside B) = 0 := by
  constructor
  · exact fun h B hb => (r.global_zero_iff zero).mp h _ _ (upper_cone hb) (upper_outside B)
  · intro tests
    suffices ∀ G, Upper G → r.defect G = 0 from this _ (upper_touch _)
    intro G h
    induction G using Finset.strongInductionOn with
    | _ G ih =>
      by_cases e : G = ∅
      · subst G; simp [defect, cost, zero]
      have empty : Upper (∅ : Family I) := fun _ he => (Finset.notMem_empty _ he).elim
      obtain ⟨B, hb, _, hu⟩ := empty.peel h (Finset.empty_ssubset.mpr
        (Finset.nonempty_iff_ne_empty.mpr e))
      have tight := le_antisymm ((r.step_le_local h hb hu).trans_eq (tests B (h B hb).1))
        (r.gap_nonneg _ _)
      rw [r.step h hb, ih _ (Finset.erase_ssubset hb) hu, tight, add_zero]

end Rank

/-- A product identity on each positive conditioning fibre, using only
components computed from the original observation table. -/
theorem exists_iff_local {E : Type} [Fintype E] {X : I → Type}
    {obs : (i : I) → E → X i} {μ : Law E} :
    HasPerfect obs μ ↔ ∀ B : Finset I, B.Nonempty →
      μ.Independent (block (part obs) (cone B)) (block (part obs) (outside B))
        (block (part obs) ((cone B).erase B)) := by
  rw [exists_iff_markov, orderedMarkov_iff,
    (μ.profile (part obs)).global_zero_iff_local (μ.joint_empty _)]
  refine forall_congr' fun B => imp_congr_right fun _ => ?_
  rw [← cone_inter_outside, ← (μ.joint_submod (part obs) _ _).2]
  let j := μ.joint (part obs)
  change j (cone B) + j (outside B) - j (cone B ∪ outside B) -
    j (cone B ∩ outside B) = 0 ↔ j (cone B ∪ outside B) + j (cone B ∩ outside B) =
    j (cone B) + j (outside B)
  constructor <;> intro h <;> linarith

end Rati.Condensation

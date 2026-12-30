/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalDiscount

/-!
# Finite tests for overnight financing

Keep one feasible gamble per realized positive support on the current
payoff profiles and the next quote. If a gamble violates a proposed
rate, subtract as much of its representative as possible. The violation
survives while at least one positive coordinate vanishes. Thus checking
the representatives suffices, even with infinitely many traded claims.
-/

namespace Rati.LogicalInduction.Universal

namespace Discount

open Finset

variable {Φ World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {eval : World → Φ → R} {s : Set World}

/-- A portfolio with a floor to subtract. -/
abbrev Gamble (Φ R : Type*) [Field R] := Portfolio Φ R × R

/-- Payoff above the specified floor, evaluated at a world or a quote. -/
def net (v : Φ → R) (x : Gamble Φ R) : R := value v x.1 - x.2

private noncomputable def remove (x y : Gamble Φ R) (a : R) : Gamble Φ R :=
  (x.1 - a • y.1, x.2 - a * y.2)

omit [LinearOrder R] [IsStrictOrderedRing R] in
private theorem net_remove (v : Φ → R) (x y : Gamble Φ R) (a : R) :
    net v (remove x y a) = net v x - a * net v y := by
  simp only [net, remove, sub_eq_add_neg, value_add, value_neg, value_smul]
  ring

private def active (S : Finset (Φ → R)) (x : Gamble Φ R) : Finset (Φ → R) :=
  S.filter fun v => 0 < net v x

private theorem shrink {S : Finset (Φ → R)} {x y : Gamble Φ R}
    (nnx : ∀ v ∈ S, 0 ≤ net v x) (nny : ∀ v ∈ S, 0 ≤ net v y)
    (same : active S x = active S y) (ne : (active S y).Nonempty) :
    ∃ a : R, 0 ≤ a ∧ (∀ v ∈ S, 0 ≤ net v (remove x y a)) ∧
      active S (remove x y a) ⊂ active S x := by
  obtain ⟨v, hv, best⟩ := (active S y).exists_min_image (fun z => net z x / net z y) ne
  let a := net v x / net v y
  have py := (mem_filter.mp hv).2
  have hx : v ∈ active S x := same.symm ▸ hv
  have ha : 0 ≤ a := (div_pos (mem_filter.mp hx).2 py).le
  refine ⟨a, ha, ?_, ?_⟩
  · intro z hz
    rw [net_remove, sub_nonneg]
    rcases lt_or_ge 0 (net z y) with pos | non
    · exact (le_div_iff₀ pos).mp (best z (mem_filter.mpr ⟨hz, pos⟩))
    exact (mul_nonpos_of_nonneg_of_nonpos ha non).trans (nnx z hz)
  have sub : active S (remove x y a) ⊆ active S x := by
    intro z hz
    obtain ⟨inS, pos⟩ := mem_filter.mp hz
    rw [net_remove] at pos
    exact mem_filter.mpr ⟨inS, (mul_nonneg ha (nny z inS)).trans_lt (sub_pos.mp pos)⟩
  refine (ssubset_iff_of_subset sub).mpr ⟨v, hx, ?_⟩
  intro h
  have bad := (mem_filter.mp h).2
  rw [net_remove, show a * net v y = net v x from div_mul_cancel₀ _ py.ne', sub_self] at bad
  exact lt_irrefl _ bad

/-- A single finite test family works for every admissible old quote.
Only gambles with positive value at the new quote can bind the rate. -/
theorem menu (finite : (eval '' s).Finite) (p' : Φ → R) :
    ∃ H : Finset (Gamble Φ R), H.Nonempty ∧
      (∀ h ∈ H, (∀ w ∈ s, 0 ≤ net (eval w) h) ∧ 0 < net p' h) ∧
      ∀ p, Respects s eval p → s.Nonempty → ∀ r : R, 0 ≤ r →
        (∀ h ∈ H, r * net p' h ≤ net p h) → Carries s eval p p' r := by
  classical
  let S := insert p' finite.toFinset
  have old (w) (hw : w ∈ s) : eval w ∈ S :=
    mem_insert_of_mem <| finite.mem_toFinset.mpr ⟨w, hw, rfl⟩
  let E := {x : Gamble Φ R // (∀ v ∈ S, 0 ≤ net v x) ∧ 0 < net p' x}
  let cash : E := ⟨(0, -1), by simp [net]⟩
  let supp := fun x : E => active S x.val
  let K := Set.range supp
  have finiteK : K.Finite := S.powerset.finite_toSet.subset (by
    rintro _ ⟨x, rfl⟩
    exact mem_powerset.mpr (filter_subset _ _))
  let := finiteK.fintype
  have existsrep (t : K) : ∃ x, supp x = t.val := t.property
  choose pick picked using existsrep
  let H := univ.image fun t : K => (pick t).val
  have member (t : K) : (pick t).val ∈ H := mem_image.mpr ⟨t, mem_univ _, rfl⟩
  refine ⟨H, ⟨_, member ⟨supp cash, Set.mem_range_self _⟩⟩, ?_, ?_⟩
  · intro h hh
    obtain ⟨t, _, rfl⟩ := mem_image.mp hh
    exact ⟨fun w hw => (pick t).property.1 _ (old w hw), (pick t).property.2⟩
  intro p respect live r hr works
  have paid (x) (nn : ∀ v ∈ S, 0 ≤ net v x) : 0 ≤ net p x :=
    sub_nonneg.mpr (respect x.1 x.2 (fun w hw => sub_nonneg.mp (nn _ (old w hw))) live)
  have check (t : Finset (Φ → R)) :
      ∀ x : E, supp x = t → r * net p' x.val ≤ net p x.val := by
    induction t using Finset.strongInductionOn with
    | _ t ih =>
      intro x hx
      by_contra! bad
      let k : K := ⟨t, ⟨x, hx⟩⟩
      let y := pick k
      have same : active S x.val = active S y.val := hx.trans (picked k).symm
      have ne : (active S y.val).Nonempty :=
        ⟨p', mem_filter.mpr ⟨mem_insert_self .., y.property.2⟩⟩
      obtain ⟨a, ha, nn, sub⟩ := shrink x.property.1 y.property.1 same ne
      let z := remove x.val y.val a
      have under : net p z < r * net p' z := by
        have affordable : r * net p' y.val ≤ net p y.val := works _ (member k)
        unfold z
        rw [net_remove, net_remove]
        linarith only [bad, mul_le_mul_of_nonneg_left affordable ha]
      have pos : 0 < net p' z := pos_of_mul_pos_right ((paid z nn).trans_lt under) hr
      have less : active S z ⊂ t := by
        rw [← hx]
        exact sub
      exact under.not_ge (ih _ less ⟨z, nn, pos⟩ rfl)
  refine ⟨hr, fun q b floor => ?_⟩
  let x := (q, b)
  rcases lt_or_ge 0 (net p' x) with pos | non
  · have nn (v) (hv : v ∈ S) : 0 ≤ net v x := by
      rcases mem_insert.mp hv with rfl | h
      · exact pos.le
      obtain ⟨w, hw, rfl⟩ := finite.mem_toFinset.mp h
      exact sub_nonneg.mpr (floor w hw)
    exact check _ ⟨x, nn, pos⟩ rfl
  exact (mul_nonpos_of_nonneg_of_nonpos hr non).trans (sub_nonneg.mpr (respect q b floor live))

end Discount

end Rati.LogicalInduction.Universal

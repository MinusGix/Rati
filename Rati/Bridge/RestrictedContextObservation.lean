/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Bridge.RestrictedContext

/-!
# What joint Boolean observations determine

Observe the mass of every answer pattern on at most t claims. If two such
tables still disagree on a longer panel, each has at least 2^t rows. At
equality, every column is constant or has equally many rows of each value.

The proof works with positive rational row weights, which need not be
uniform or normalized. In particular, conditioning on a bit can use raw
slices with no division. The claim type can be infinite.
-/

namespace Rati.Bridge.RestrictedContext.Observation

open Finset

/-- An exact finite law on Boolean profiles. The same profile may occur
on several rows. The support can shrink in a recursive call. -/
structure Sample (H Q : Type) where
  support : Finset H
  table : H → Q → Bool
  weight : H → ℚ
  pos : ∀ w ∈ support, 0 < weight w

variable {H K Q : Type} (s : Sample H Q) (t : Sample K Q)

/-- A panel lists the queried columns and their required answers. -/
def Matches (row : Q → Bool) (panel : List (Q × Bool)) : Prop :=
  ∀ p ∈ panel, row p.1 = p.2

noncomputable def mass (panel : List (Q × Bool)) : ℚ := by
  classical
  exact ∑ w ∈ s.support with Matches (s.table w) panel, s.weight w

/-- The observable data at order d. Repeating a question in a panel
adds no information. The sampled row is the same across all its answers. -/
def Agree (d : ℕ) : Prop := ∀ l, l.length ≤ d → mass s l = mass t l

def Same : Prop := ∀ l, mass s l = mass t l

def slice (i : Q) (b : Bool) : Sample H Q where
  support := s.support.filter fun w => s.table w i = b
  table := s.table
  weight := s.weight
  pos w hw := s.pos w (mem_filter.mp hw).1

@[simp] theorem mem_slice {w : H} {i : Q} {b : Bool} :
    w ∈ (slice s i b).support ↔ w ∈ s.support ∧ s.table w i = b := mem_filter

theorem card_split (i : Q) :
    (slice s i true).support.card + (slice s i false).support.card = s.support.card := by
  simpa only [slice, Bool.not_eq_true] using
    card_filter_add_card_filter_not (s := s.support) (fun w => s.table w i = true)

theorem mass_pos (l : List (Q × Bool)) :
    0 < mass s l ↔ ∃ w ∈ s.support, Matches (s.table w) l := by
  classical
  have eq : 0 < mass s l ↔ (s.support.filter (fun w => Matches (s.table w) l)).Nonempty := by
    unfold mass
    refine ⟨fun h => nonempty_iff_ne_empty.mpr fun e => ?_, ?_⟩
    · rw [e, sum_empty] at h
      exact (lt_irrefl _ h)
    · exact sum_pos (fun w hw => s.pos w (mem_filter.mp hw).1)
  simpa only [Finset.Nonempty, mem_filter, exists_prop] using eq

theorem mass_cons (i : Q) (b : Bool) (l : List (Q × Bool)) :
    mass s ((i, b) :: l) = mass (slice s i b) l := by
  classical
  unfold mass
  exact sum_congr (Finset.ext (by simp [slice, Matches, and_assoc])) (fun _ _ => rfl)

theorem split (i : Q) (l : List (Q × Bool)) :
    mass (slice s i true) l + mass (slice s i false) l = mass s l := by
  classical
  let good := s.support.filter fun w => Matches (s.table w) l
  have eq (b : Bool) : mass (slice s i b) l =
      ∑ w ∈ good with s.table w i = b, s.weight w := by
    unfold mass
    refine sum_congr (Finset.ext fun w => ?_) (fun _ _ => rfl)
    rw [mem_filter, mem_filter, mem_slice, show w ∈ good ↔ _ from mem_filter]
    exact and_right_comm
  have other : good.filter (fun w => s.table w i = false) =
      good.filter (fun w => ¬ s.table w i = true) := Finset.ext (by simp)
  rw [eq, eq, other]
  exact sum_filter_add_sum_filter_not good (fun w => s.table w i = true) s.weight

variable {s t} {d : ℕ}

theorem Agree.mono {e : ℕ} (h : Agree s t d) (le : e ≤ d) : Agree s t e :=
  fun l len => h l (len.trans le)

theorem Agree.symm (h : Agree s t d) : Agree t s d := fun l le => (h l le).symm

theorem Agree.restrict (h : Agree s t (d + 1)) (i : Q) (b : Bool) :
    Agree (slice s i b) (slice t i b) d := by
  intro l le
  rw [← mass_cons, ← mass_cons]
  exact h _ (Nat.succ_le_succ le)

/-- If some panel separates two laws, one of its coordinates separates
them on both slices. Otherwise agreement propagates from shorter panels. -/
private theorem fork (h : Agree s t d) (diff : ¬ Same s t) :
    ∃ i, ¬ Same (slice s i true) (slice t i true) ∧
      ¬ Same (slice s i false) (slice t i false) := by
  by_contra! no
  apply diff
  intro l
  induction l with
  | nil => exact h [] (Nat.zero_le _)
  | cons p l ih =>
    obtain ⟨i, b⟩ := p
    have eq := split s i l
    have eq' := split t i l
    by_cases all : Same (slice s i true) (slice t i true)
    · have yes := all l
      rw [mass_cons, mass_cons]
      cases b <;> linarith
    have other := no i all l
    rw [mass_cons, mass_cons]
    cases b <;> linarith

/-- An unresolved discrepancy forces at least 2 ^ d rows on either side.
No normalization, common latent indexing, or finite claim type is used. -/
theorem size_of_difference (h : Agree s t d) (diff : ¬ Same s t) :
    2 ^ d ≤ s.support.card ∧ 2 ^ d ≤ t.support.card := by
  induction d generalizing s t with
  | zero =>
    have any : s.support.Nonempty ∨ t.support.Nonempty := by
      by_contra! empty
      apply diff
      simp [Same, mass, empty.1, empty.2]
    have link : s.support.Nonempty ↔ t.support.Nonempty := by
      have eq := h [] le_rfl
      have iff : 0 < mass s [] ↔ 0 < mass t [] := eq ▸ Iff.rfl
      simpa [mass_pos, Matches, Finset.Nonempty] using iff
    rw [pow_zero]
    exact ⟨card_pos.mpr (any.elim id link.mpr), card_pos.mpr (any.elim link.mp id)⟩
  | succ d ih =>
    obtain ⟨i, yes, no⟩ := fork h diff
    obtain ⟨a, b⟩ := ih (h.restrict i true) yes
    obtain ⟨c, e⟩ := ih (h.restrict i false) no
    rw [pow_succ, mul_two, ← card_split s i, ← card_split t i]
    exact ⟨Nat.add_le_add a c, Nat.add_le_add b e⟩

/-- Below the discrepancy threshold the *entire* finite-panel law is fixed. -/
theorem same_of_small (h : Agree s t d) (small : s.support.card < 2 ^ d) :
    Same s t := by
  by_contra diff
  exact small.not_ge (size_of_difference h diff).1


def Constant (s : Sample H Q) (i : Q) (b : Bool) : Prop :=
  ∀ w ∈ s.support, s.table w i = b

def Half (s : Sample H Q) (i : Q) : Prop :=
  (slice s i true).support.card = (slice s i false).support.card

theorem Constant.transfer {i : Q} {b : Bool} (fixed : Constant s i b)
    (h : Agree s t (d + 1)) : Constant t i b := by
  intro w hw
  have hit : 0 < mass t [(i, t.table w i)] :=
    (mass_pos _ _).mpr ⟨w, hw, by simp [Matches]⟩
  rw [← h _ (by simp)] at hit
  obtain ⟨v, hv, matchV⟩ := (mass_pos _ _).mp hit
  exact (matchV _ (List.mem_singleton_self _)).symm.trans (fixed v hv)

theorem Same.symm (h : Same s t) : Same t s := fun l => (h l).symm

/-- An identical slice can be subtracted without spending a query. The
remaining slice must already carry the entire discrepancy. -/
private theorem constant_of_slice (h : Agree s t d) (diff : ¬ Same s t)
    (small : s.support.card ≤ 2 ^ d) {i : Q} {b : Bool}
    (common : Same (slice s i (!b)) (slice t i (!b))) : Constant s i b := by
  have iff (l) : mass (slice s i b) l = mass (slice t i b) l ↔ mass s l = mass t l := by
    have a := split s i l
    have e := split t i l
    have k := common l
    cases b <;> simp only [Bool.not_false, Bool.not_true] at k <;> constructor <;>
      intro eq <;> linarith
  have fewer : Agree (slice s i b) (slice t i b) d :=
    fun l hl => (iff l).mpr (h l hl)
  have still : ¬ Same (slice s i b) (slice t i b) :=
    fun all => diff fun l => (iff l).mp (all l)
  have full := (size_of_difference fewer still).1
  have both : (slice s i b).support.card + (slice s i (!b)).support.card = s.support.card := by
    cases b
    · rw [add_comm]; exact card_split s i
    exact card_split s i
  intro w hw
  have eq : ∀ a b : Bool, a ≠ (!b) → a = b := by decide
  refine eq _ _ fun e => ?_
  have nonempty : 0 < (slice s i (!b)).support.card :=
    card_pos.mpr ⟨w, (mem_slice _).mpr ⟨hw, e⟩⟩
  omega

/-- At the exact power of two, every varying column has half its
*rows* true. This conclusion is independent of the teacher weights. -/
theorem rigid (h : Agree s t (d + 1)) (diff : ¬ Same s t)
    (small : s.support.card ≤ 2 ^ (d + 1)) (i : Q) :
    Constant s i true ∨ Constant s i false ∨ Half s i := by
  by_cases no : Same (slice s i false) (slice t i false)
  · exact Or.inl (constant_of_slice h diff small (b := true) no)
  by_cases yes : Same (slice s i true) (slice t i true)
  · exact Or.inr (Or.inl (constant_of_slice h diff small (b := false) yes))
  right
  right
  have a := (size_of_difference (h.restrict i true) yes).1
  have b := (size_of_difference (h.restrict i false) no).1
  have both := card_split s i
  rw [pow_succ, mul_two] at small
  unfold Half
  omega

/-- With finite row sets, all finite panels determine the entire profile
support, even when there are infinitely many query coordinates. -/
theorem Same.support (h : Same s t) (w : H) (hw : w ∈ s.support) :
    ∃ v ∈ t.support, s.table w = t.table v := by
  by_contra! none
  have separated (v : t.support) : ∃ i, s.table w i ≠ t.table v i :=
    Function.ne_iff.mp (none v v.property)
  choose q diff using separated
  let asks := fun v : t.support => (q v, s.table w (q v))
  let panel := (univ : Finset t.support).toList.map asks
  have hit : 0 < mass s panel := by
    refine (mass_pos _ _).mpr ⟨w, hw, fun a ha => ?_⟩
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
    rfl
  rw [h] at hit
  obtain ⟨v, hv, answers⟩ := (mass_pos _ _).mp hit
  have mem : asks ⟨v, hv⟩ ∈ panel := List.mem_map.mpr ⟨_, by simp, rfl⟩
  exact diff ⟨v, hv⟩ (answers _ mem).symm

end Rati.Bridge.RestrictedContext.Observation

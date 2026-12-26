/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.EditFactors
public import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Reconstructing independent edits from minimum costs

Given a monoid of effects with positive integral, subadditive cost, derive
the elementary edits from cost alone. Cuts of their word evaluation classify
all internal direct products on which the cost is additive across factors.
Multiplication is in execution order. No cancellation law is required.
-/

@[expose] public section

namespace Rati.Physics.EditFactors

/-- Minimum cost of realizing each effect. Only doing nothing is free. -/
structure Cost (M : Type) [Monoid M] where
  price : M → ℕ
  free : ∀ x, price x = 0 ↔ x = 1
  subadd : ∀ x y, price (x * y) ≤ price x + price y

namespace Cost

variable {M : Type} [Monoid M] (C : Cost M)

/-- A nonidentity effect with no cost-preserving nontrivial factorization. -/
def Atom (x : M) : Prop :=
  x ≠ 1 ∧ ∀ y z, y * z = x → C.price x = C.price y + C.price z → y = 1 ∨ z = 1

abbrev Edit := {x // C.Atom x}

def eval (w : List C.Edit) : M := (w.map Subtype.val).prod

def bill (w : List C.Edit) : ℕ := (w.map fun i => C.price i.val).sum

@[simp] theorem eval_nil : C.eval [] = 1 := rfl

@[simp] theorem eval_one (i : C.Edit) : C.eval [i] = i.val := by simp [eval]

@[simp] theorem eval_append (u v : List C.Edit) :
    C.eval (u ++ v) = C.eval u * C.eval v := by simp [eval]

theorem lower (w : List C.Edit) : C.price (C.eval w) ≤ C.bill w := by
  induction w with
  | nil => exact ((C.free 1).mpr rfl).le
  | cons i w ih =>
    change C.price (i.val * C.eval w) ≤ C.price i.val + C.bill w
    exact (C.subadd _ _).trans (Nat.add_le_add_left ih _)

/-- Every effect has a minimum-cost implementation by the derived edits. -/
theorem generate (x : M) : ∃ w, C.eval w = x ∧ C.bill w = C.price x := by
  induction hn : C.price x using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    by_cases one : x = 1
    · exact ⟨[], one.symm, (hn.symm.trans ((C.free x).mpr one)).symm⟩
    by_cases atom : C.Atom x
    · exact ⟨[⟨x, atom⟩], C.eval_one _, by simp [bill, *]⟩
    obtain ⟨y, z, mul, sum, hy, hz⟩ : ∃ y z, y * z = x ∧
        C.price x = C.price y + C.price z ∧ y ≠ 1 ∧ z ≠ 1 := by
      simpa [Atom, one] using atom
    have py : C.price y ≠ 0 := mt (C.free y).mp hy
    have pz : C.price z ≠ 0 := mt (C.free z).mp hz
    obtain ⟨u, eu, bu⟩ := ih (C.price y) (by omega) y rfl
    obtain ⟨v, ev, bv⟩ := ih (C.price z) (by omega) z rfl
    refine ⟨u ++ v, by rw [eval_append, eu, ev, mul], ?_⟩
    have add : C.bill (u ++ v) = C.bill u + C.bill v := by simp [bill]
    rw [add, bu, bv]
    omega

/-- Internal direct product in execution order. -/
structure Direct (L R : Set M) : Prop where
  unitL : 1 ∈ L
  unitR : 1 ∈ R
  mulL : ∀ x ∈ L, ∀ y ∈ L, x * y ∈ L
  mulR : ∀ x ∈ R, ∀ y ∈ R, x * y ∈ R
  commute : ∀ x ∈ L, ∀ y ∈ R, x * y = y * x
  onto : ∀ z, ∃ x ∈ L, ∃ y ∈ R, x * y = z
  unique : ∀ x ∈ L, ∀ y ∈ R, ∀ u ∈ L, ∀ v ∈ R, x * y = u * v → x = u ∧ y = v
/-- Internal direct product of submonoids with additive cost across them. -/
structure Split (L R : Set M) : Prop extends Direct L R where
  add : ∀ x ∈ L, ∀ y ∈ R, C.price (x * y) = C.price x + C.price y

/-- Effects available using the indicated edits alone. -/
def side (A : Set C.Edit) : Set M := {x | ∃ w, C.eval (keep A w) = x}

variable {C} {A : Set C.Edit}

private theorem side_mul (x) (hx : x ∈ C.side A) (y) (hy : y ∈ C.side A) :
    x * y ∈ C.side A := by
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨v, rfl⟩ := hy
  exact ⟨u ++ v, by rw [keep_append, eval_append]⟩

private theorem combine (h : Cut C.eval A) (w : List C.Edit) :
    C.eval (keep A w) * C.eval (keep Aᶜ w) = C.eval w := by
  rw [← eval_append]
  exact (h _ _).mpr (by simp [keep_keep])

private theorem bill_split (A : Set C.Edit) (w : List C.Edit) :
    C.bill (keep A w) + C.bill (keep Aᶜ w) = C.bill w := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    by_cases hi : i ∈ A <;> simp [keep, bill, hi] at * <;> omega

private theorem add_of_cut (h : Cut C.eval A) (x) (hx : x ∈ C.side A)
    (y) (hy : y ∈ C.side Aᶜ) : C.price (x * y) = C.price x + C.price y := by
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨v, rfl⟩ := hy
  apply Nat.le_antisymm (C.subadd _ _)
  obtain ⟨w, hw, cost⟩ := C.generate (C.eval (keep A u) * C.eval (keep Aᶜ v))
  rw [← eval_append] at hw
  have eq := (h _ _).mp hw
  simp only [keep_append, keep_keep, Set.inter_self, Set.inter_compl_self,
    Set.compl_inter_self, keep_empty, List.append_nil, List.nil_append] at eq
  rw [← cost, ← bill_split A w, ← eq.1, ← eq.2]
  exact Nat.add_le_add (C.lower _) (C.lower _)

theorem split_of_cut (h : Cut C.eval A) : C.Split (C.side A) (C.side Aᶜ) where
  unitL := ⟨[], rfl⟩
  unitR := ⟨[], rfl⟩
  mulL := side_mul
  mulR := side_mul
  commute := by
    rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩
    rw [← eval_append, ← eval_append]
    exact (h _ _).mpr (by simp [keep_keep])
  onto z := by
    obtain ⟨w, rfl, _⟩ := C.generate z
    exact ⟨_, ⟨w, rfl⟩, _, ⟨w, rfl⟩, combine h w⟩
  unique := by
    rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩ _ ⟨w, rfl⟩ _ ⟨t, rfl⟩ eq
    rw [← eval_append, ← eval_append] at eq
    simpa [keep_keep] using (h _ _).mp eq
  add := add_of_cut h

variable {L R : Set M}

/-- A basic edit must live entirely on one side of an additive product. -/
theorem Split.local_edit (s : C.Split L R) (i : C.Edit) : i.val ∈ L ∨ i.val ∈ R := by
  obtain ⟨x, hx, y, hy, eq⟩ := s.onto i.val
  rcases i.property.2 x y eq (eq ▸ s.add x hx y hy) with rfl | rfl
  · rw [one_mul] at eq
    exact .inr (eq ▸ hy)
  · rw [mul_one] at eq
    exact .inl (eq ▸ hx)

private theorem separate (s : C.Split L R) (w : List C.Edit) :
    let A : Set C.Edit := {i | i.val ∈ L}
    C.eval (keep A w) ∈ L ∧ C.eval (keep Aᶜ w) ∈ R ∧
      C.eval (keep A w) * C.eval (keep Aᶜ w) = C.eval w := by
  let A : Set C.Edit := {i | i.val ∈ L}
  induction w using List.reverseRecOn with
  | nil => exact ⟨s.unitL, s.unitR, one_mul _⟩
  | append_singleton w i ih =>
    obtain ⟨hl, hr, eq⟩ := ih
    change C.eval (keep A _) ∈ L ∧ C.eval (keep Aᶜ _) ∈ R ∧
      C.eval (keep A _) * C.eval (keep Aᶜ _) = _
    by_cases hi : i ∈ A
    · rw [keep_append, keep_append, keep_one hi, drop_one (A := Aᶜ) (by simpa using hi),
        List.append_nil, eval_append, eval_append, eval_one, ← eq]
      exact ⟨s.mulL _ hl _ hi, hr, by
        rw [mul_assoc, s.commute _ hi _ hr, mul_assoc]⟩
    · have ir : i.val ∈ R := (s.local_edit i).resolve_left hi
      rw [keep_append, keep_append, drop_one hi, keep_one (A := Aᶜ) hi,
        List.append_nil, eval_append, eval_append, eval_one, ← eq]
      exact ⟨hl, s.mulR _ hr _ ir, (mul_assoc _ _ _).symm⟩

/-- Exact classification from composition and cost, without an edit alphabet
as an input. Every additive internal product arises by grouping components. -/
theorem split_iff (C : Cost M) (L R : Set M) :
    C.Split L R ↔ ∃ A : Set C.Edit, Cut C.eval A ∧ C.side A = L ∧ C.side Aᶜ = R := by
  refine ⟨fun s => ?_, ?_⟩
  · let A : Set C.Edit := {i | i.val ∈ L}
    refine ⟨A, ?_, ?_, ?_⟩
    · intro u v
      obtain ⟨lu, ru, eu⟩ := separate s u
      obtain ⟨lv, rv, ev⟩ := separate s v
      rw [← eu, ← ev]
      exact ⟨s.unique _ lu _ ru _ lv _ rv, fun h => congrArg₂ (· * ·) h.1 h.2⟩
    · ext x
      constructor
      · rintro ⟨w, rfl⟩
        exact (separate s w).1
      · intro hx
        obtain ⟨w, ew, _⟩ := C.generate x
        obtain ⟨l, r, e⟩ := separate s w
        exact ⟨w, (s.unique _ l _ r x hx 1 s.unitR (by rw [e, ew, mul_one])).1⟩
    · ext y
      constructor
      · rintro ⟨w, rfl⟩
        exact (separate s w).2.1
      · intro hy
        obtain ⟨w, ew, _⟩ := C.generate y
        obtain ⟨l, r, e⟩ := separate s w
        exact ⟨w, (s.unique _ l _ r 1 s.unitL y hy (by rw [e, ew, one_mul])).2⟩
  · rintro ⟨A, cut, rfl, rfl⟩
    exact split_of_cut cut

/-- The submonoid recovers the cut uniquely. Identity edits would spoil this. -/
theorem mem_side_iff (h : Cut C.eval A) (i : C.Edit) : i.val ∈ C.side A ↔ i ∈ A := by
  constructor
  · rintro ⟨w, eq⟩
    by_contra hi
    have e := ((h (keep A w) [i]).mp (eq.trans (C.eval_one i).symm)).2
    rw [keep_keep, Set.compl_inter_self, keep_empty, keep_one (A := Aᶜ) hi,
      eval_nil, eval_one] at e
    exact i.property.1 e.symm
  · intro hi
    exact ⟨[i], by rw [keep_one hi, eval_one]⟩

/-- All additive internal products, indexed without repetition by unions of
the canonical blocks. The indexing set consists of the atoms belonging to L. -/
theorem canonical (C : Cost M) (L R : Set M) :
    C.Split L R ↔ ∃! A : Set C.Edit,
      (∀ i ∈ A, component C.eval i ⊆ A) ∧ C.side A = L ∧ C.side Aᶜ = R := by
  rw [split_iff]
  constructor
  · rintro ⟨A, h, rfl, rfl⟩
    refine ⟨A, ⟨(cut_iff _ _).mp h, rfl, rfl⟩, ?_⟩
    rintro B ⟨closed, left, _⟩
    ext i
    rw [← mem_side_iff ((cut_iff _ _).mpr closed), left, mem_side_iff h]
  · rintro ⟨A, ⟨closed, left, right⟩, _⟩
    exact ⟨A, (cut_iff _ _).mpr closed, left, right⟩

/-- Any cost-exact generating menu must include every atom.
A word may contain free identity instructions. -/
theorem required {G : Set M} (full : ∀ x, ∃ w : List M, (∀ y ∈ w, y ∈ G) ∧
    w.prod = x ∧ (w.map C.price).sum = C.price x) (i : C.Edit) : i.val ∈ G := by
  have lowerBound (w : List M) : C.price w.prod ≤ (w.map C.price).sum := by
    induction w with
    | nil => exact ((C.free 1).mpr rfl).le
    | cons x w ih => exact (C.subadd x w.prod).trans (Nat.add_le_add_left ih _)
  obtain ⟨w, hw, prod, sum⟩ := full i.val
  induction w with
  | nil => exact (i.property.1 prod.symm).elim
  | cons y w ih =>
    rw [List.prod_cons] at prod
    rw [List.map_cons, List.sum_cons] at sum
    have tight : C.price i.val = C.price y + C.price w.prod := by
      have a := C.subadd y w.prod
      rw [prod] at a
      have b := lowerBound w
      omega
    rcases i.property.2 _ _ prod tight with rfl | rest
    · rw [one_mul] at prod
      rw [(C.free 1).mpr rfl, zero_add] at sum
      exact ih (fun z hz => hw z (List.mem_cons_of_mem _ hz)) prod sum
    · rw [rest, mul_one] at prod
      exact prod ▸ hw y List.mem_cons_self

end Cost
end Rati.Physics.EditFactors

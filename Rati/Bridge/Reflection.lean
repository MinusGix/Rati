/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Irrationality.Identifiability

/-!
# Commitments about how reflection responds to reasons

A test is a possible history of inquiry. A response assigns a signed
judgment to each test. We constrain differences between responses and
study what happens to the whole set of permitted responses under a change
of vocabulary. See `docs/REFLECTION.md`.
-/

namespace Rati.Bridge.Reflection

open Rati.Math

/-- Closed upper bounds on changes of a judgment. A negative entry
requires a decrease. The reverse entry supplies a lower bound. -/
structure Bounds (X : Type) where
  cap : X → X → ℚ
  diag : ∀ x, cap x x = 0
  triangle : ∀ x y z, cap x z ≤ cap x y + cap y z

namespace Bounds

variable {X Y Z : Type} (C : Bounds X) (D : Bounds Y) (e : X → Y)

/-- No absolute target is imposed. -/
def Allows (v : X → ℚ) : Prop := ∀ x y, v y - v x ≤ C.cap x y

/-- Every entry is tight. A single response attains all the upper
bounds from the same starting point simultaneously. -/
theorem row (i : X) : C.Allows (C.cap i) := by
  intro x y
  linarith only [C.triangle i x y]

/-- No new response violates the old constraints on translated tests. -/
theorem restrict_iff :
    (∀ w, D.Allows w → C.Allows (w ∘ e)) ↔
      ∀ x y, D.cap (e x) (e y) ≤ C.cap x y := by
  constructor
  · intro h x y
    simpa only [Function.comp_apply, D.diag, sub_zero] using h _ (D.row (e x)) x y
  · exact fun h w hw x y => (hw (e x) (e y)).trans (h x y)

section Envelope

variable [Fintype X] [Nonempty X]

/-- Upper envelope of the possible values at a new test when old values
are fixed and compatible with the new bounds. -/
def upper (D : Bounds Y) (e : X → Y) (v : X → ℚ) (z : Y) : ℚ :=
  finMin fun x => v x + D.cap (e x) z

theorem upper_allows (D : Bounds Y) (e : X → Y) (v : X → ℚ) :
    D.Allows (upper D e v) := by
  intro y z
  obtain ⟨x, hx⟩ := finMin_exists fun x => v x + D.cap (e x) y
  have hz := finMin_le (fun i => v i + D.cap (e i) z) x
  unfold upper
  rw [hx]
  linarith only [hz, D.triangle (e x) y z]

end Envelope

variable [Finite X] [Nonempty X]

/-- The original responses may be specified only up to intervals.
One joint extension suffices, even if some translated tests coincide. -/
theorem interval_iff (D : Bounds Y) (e : X → Y) (lo hi : X → ℚ) :
    (∃ w, D.Allows w ∧ ∀ x, lo x ≤ w (e x) ∧ w (e x) ≤ hi x) ↔
      ∀ x y, lo y - hi x ≤ D.cap (e x) (e y) := by
  constructor
  · rintro ⟨w, hw, close⟩ x y
    linarith only [hw (e x) (e y), (close x).2, (close y).1]
  · intro h
    let _ := Fintype.ofFinite X
    refine ⟨upper D e hi, upper_allows D e hi, fun y => ⟨?_, ?_⟩⟩
    · apply le_finMin_iff.mpr
      intro x
      linarith only [h x y]
    · have hu : upper D e hi (e y) ≤ hi y + D.cap (e y) (e y) :=
        finMin_le (fun x => hi x + D.cap (e x) (e y)) y
      simpa only [D.diag, add_zero] using hu

/-- A two-sided tolerance of ε buys exactly 2ε of slack on each difference. -/
theorem approximate_iff (D : Bounds Y) (e : X → Y) (v : X → ℚ) (ε : ℚ) :
    (∃ w, D.Allows w ∧ ∀ x, |w (e x) - v x| ≤ ε) ↔
      ∀ x y, v y - v x ≤ D.cap (e x) (e y) + 2 * ε := by
  have h := interval_iff D e (fun i => v i - ε) (fun i => v i + ε)
  constructor
  · rintro ⟨w, hw, close⟩ x y
    linarith only [hw (e x) (e y), (abs_le.mp (close x)).2, (abs_le.mp (close y)).1]
  · intro hc
    obtain ⟨w, hw, close⟩ := h.mpr (fun x y => by linarith only [hc x y])
    refine ⟨w, hw, fun x => abs_le.mpr ?_⟩
    constructor <;> linarith only [(close x).1, (close x).2]

/-- Every old response remains possible up to a uniform tolerance. -/
def Retains (ε : ℚ) : Prop :=
  ∀ v, C.Allows v → ∃ w, D.Allows w ∧ ∀ x, |w (e x) - v x| ≤ ε

theorem retains_iff (ε : ℚ) :
    C.Retains D e ε ↔ ∀ x y, C.cap x y ≤ D.cap (e x) (e y) + 2 * ε := by
  constructor
  · intro h x y
    have hr := (approximate_iff D e _ ε).mp (h _ (C.row x)) x y
    simpa only [C.diag, sub_zero] using hr
  · intro h v hv
    exact (approximate_iff D e v ε).mpr fun x y => (hv x y).trans (h x y)

/-- Exact preservation of commitments *and* open possibilities. -/
theorem same_iff :
    ((∀ w, D.Allows w → C.Allows (w ∘ e)) ∧ C.Retains D e 0) ↔
      ∀ x y, C.cap x y = D.cap (e x) (e y) := by
  rw [C.restrict_iff, C.retains_iff]
  simp only [mul_zero, add_zero]
  exact ⟨fun ⟨h, k⟩ x y => le_antisymm (k x y) (h x y),
    fun h => ⟨fun x y => (h x y).ge, fun x y => (h x y).le⟩⟩

end Bounds

namespace Bounds

variable {X Y Z : Type} {C : Bounds X} {D : Bounds Y} {F : Bounds Z}

/-- Changing the reference at each step can spend the tolerance again.
Composition guarantees the sum of the two tolerances. -/
theorem Retains.comp {e : X → Y} {g : Y → Z} {ε δ : ℚ}
    (h : C.Retains D e ε) (k : D.Retains F g δ) :
    C.Retains F (g ∘ e) (ε + δ) := by
  intro v hv
  obtain ⟨w, hw, hwv⟩ := h v hv
  obtain ⟨u, hu, huw⟩ := k w hw
  refine ⟨u, hu, fun x => ?_⟩
  rw [Function.comp_apply, add_comm ε]
  exact (abs_sub_le _ (w (e x)) _).trans (add_le_add (huw (e x)) (hwv x))

/-- The only commitment on two tests is an upper bound on the magnitude
of the response. Decreasing it can silently remove possibilities. -/
def width (d : ℚ) (hd : 0 ≤ d) : Bounds Bool where
  cap x y := if x = y then 0 else d
  diag _ := by simp
  triangle x y z := by
    cases x <;> cases y <;> cases z <;> simp <;> linarith

/-- The additive bound can be sharp, even with identity translations. -/
theorem width_retains {a b ε : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hε : 0 ≤ ε) :
    (width a ha).Retains (width b hb) id ε ↔ a ≤ b + 2 * ε := by
  rw [retains_iff]
  constructor
  · exact fun h => h false true
  · intro h x y
    change (if x = y then 0 else a) ≤ (if x = y then 0 else b) + 2 * ε
    split <;> linarith

end Bounds

namespace Reconsider

variable {I M A : Type}

/-- An instruction can leave a reason alone, retract it, or introduce it.
A set of jointly held reasons can be reconsidered in one query. -/
def edit (s : I → Bool) (q : I → Option Bool) : I → Bool :=
  fun i => (q i).getD (s i)

/-- Can we give the verdict after any proposed change to the reasons,
using only the saved record and the change itself? -/
def Supports (view : (I → Bool) → M) (verdict : (I → Bool) → A) : Prop :=
  ∃ read : M → (I → Option Bool) → A, ∀ s q, read (view s) q = verdict (edit s q)

/-- A reason can be decisive in some context, even if redundant today. -/
def Pivotal (verdict : (I → Bool) → A) (i : I) : Prop :=
  ∃ s t, (∀ j, j ≠ i → s j = t j) ∧ verdict s ≠ verdict t

variable {view : (I → Bool) → M} {verdict : (I → Bool) → A}

/-- A challenge can fix all the other reasons while leaving this one
untouched. This implication also holds for infinitely many reasons. -/
theorem Supports.agree (h : Supports view verdict) {s t : I → Bool}
    (he : view s = view t) (i : I) (hi : Pivotal verdict i) : s i = t i := by
  classical
  obtain ⟨u, v, huv, diff⟩ := hi
  obtain ⟨read, hr⟩ := h
  let q : I → Option Bool := fun j => if j = i then none else some (u j)
  have eq (x y : I → Bool) (hxy : x i = y i) (hy : ∀ j, j ≠ i → u j = y j) :
      verdict y = read (view x) q := by
    rw [hr]
    congr 1
    funext j
    by_cases hj : j = i
    · subst j
      simp [edit, q, hxy]
    · simp [edit, q, hj, hy j hj]
  by_contra hst
  have same (y : I → Bool) (hy : ∀ j, j ≠ i → u j = y j) :
      verdict y = read (view s) q := by
    have cover : s i = y i ∨ t i = y i := by
      revert hst
      generalize s i = a, t i = b, y i = c
      decide +revert
    rcases cover with hs | ht
    · exact eq s y hs hy
    · rw [he]
      exact eq t y ht hy
  exact diff ((same u (fun _ _ => rfl)).trans (same v huv).symm)

section FiniteReasons

variable [Finite I]

/-- Change the irrelevant coordinates one at a time. -/
theorem verdict_eq {s t : I → Bool} (h : ∀ i, Pivotal verdict i → s i = t i) :
    verdict s = verdict t := by
  classical
  let _ := Fintype.ofFinite I
  suffices ∀ U : Finset I, ∀ x : I → Bool, (∀ i, i ∉ U → x i = t i) →
      (∀ i, Pivotal verdict i → x i = t i) → verdict x = verdict t from
    this Finset.univ s (by simp) h
  intro U
  induction U using Finset.induction_on with
  | empty =>
    intro x hx _
    exact congrArg verdict (funext fun i => hx i (by simp))
  | @insert i U _ ih =>
    intro x hx hp
    let y : I → Bool := fun j => if j = i then t j else x j
    have same : ∀ j, j ≠ i → x j = y j := fun j hj => by simp [y, hj]
    have first : verdict x = verdict y := by
      by_contra bad
      have hi := hp i ⟨x, y, same, bad⟩
      apply bad
      apply congrArg verdict
      funext j
      by_cases hj : j = i
      · subst j
        simp [y, hi]
      · exact same j hj
    refine first.trans (ih y ?_ ?_)
    · intro j hj
      by_cases hji : j = i
      · simp [y, hji]
      · exact (same j hji).symm.trans (hx j (by simp [hji, hj]))
    · intro j hj
      simp [y, hp j hj]

theorem supports_iff :
    Supports view verdict ↔ ∀ s t, view s = view t → ∀ i, Pivotal verdict i → s i = t i := by
  constructor
  · exact fun h _ _ he => h.agree he
  · intro h
    classical
    let rep (m : M) := if hm : ∃ s, view s = m then Classical.choose hm else fun _ => false
    refine ⟨fun m q => verdict (edit (rep m) q), fun s q => ?_⟩
    have hs : view (rep (view s)) = view s := by
      have hm : ∃ t, view t = view s := ⟨s, rfl⟩
      simpa only [rep, dite_eq_left hm] using Classical.choose_spec hm
    apply verdict_eq
    intro i hi
    simp only [edit, h _ _ hs i hi]

end FiniteReasons

/-- If every reason could be decisive, exact answers to arbitrary
challenges require at least as many records as reason profiles. -/
theorem memory_bound [Fintype M] [Fintype I] (h : Supports view verdict)
    (all : ∀ i, Pivotal verdict i) : 2 ^ Fintype.card I ≤ Fintype.card M := by
  classical
  have inj : Function.Injective view := fun _ _ he => funext fun i => h.agree he i (all i)
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective view inj

end Reconsider

section Combining

open Rati.Irrationality

variable {X I : Type}

/-- Across two hearings, if every evaluator changes by at most c, require
the same upper bound of the combined response. This includes negative c. -/
def RespectsChanges (combine : X → (I → ℚ) → ℚ) : Prop :=
  ∀ x y p q c, (∀ i, q i ≤ p i + c) → combine y q ≤ combine x p + c

/-- Universal preservation of unanimous change bounds entails use of
the same rule at every hearing. The rule must be monotone and commute
with adding a common constant. -/
theorem respectsChanges_iff (combine : X → (I → ℚ) → ℚ) :
    RespectsChanges combine ↔
      (∀ x y, combine x = combine y) ∧
      ∀ x, BellmanSpec.AggMono (combine x) ∧ AggShiftEquiv (combine x) := by
  constructor
  · intro h
    constructor
    · intro x y
      funext p
      exact le_antisymm (by simpa using h y x p p 0 (by simp))
        (by simpa using h x y p p 0 (by simp))
    · intro x
      constructor
      · intro p q hpq
        simpa using h x x q p 0 (by simpa using hpq)
      · intro p c
        refine le_antisymm (h x x p _ c fun _ => le_rfl) ?_
        have ht := h x x (fun i => p i + c) p (-c) (by simp)
        linarith only [ht]
  · rintro ⟨same, rules⟩ x y p q c hc
    rw [same y x, ← (rules x).2]
    exact (rules x).1 _ _ hc

/-- With a common scale, any such combination of permitted responses
also respects the bounds. -/
theorem combine_allows (C : Bounds X) {combine : X → (I → ℚ) → ℚ}
    (h : RespectsChanges combine) (v : I → X → ℚ) (hv : ∀ i, C.Allows (v i)) :
    C.Allows (fun x => combine x (fun i => v i x)) := by
  intro x y
  exact sub_le_iff_le_add'.mpr (h x y _ _ _ fun i => sub_le_iff_le_add'.mp (hv i x y))

end Combining

end Rati.Bridge.Reflection

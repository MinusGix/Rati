/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.BooleanFrontier
import Rati.LogicalInduction.Lukasiewicz

/-!
# The frontier under Łukasiewicz connectives

Product replication is unnecessary. With negation and truncated subtraction
we can amplify any strict inequality of degrees into exact separation by a
formula, even for irrational degrees in an Archimedean field. Truncated
subtraction also keeps the entire family of peaks under one unit of payoff.
We obtain the unrestricted-market criterion on *every* stream of rational
Łukasiewicz assignments.
-/

namespace Rati.LogicalInduction.BooleanFrontier

variable {Φ R : Type*} [Field R]

variable [LinearOrder R] [IsStrictOrderedRing R] {s : Set (Φ → R)}

/-- Semantic assumptions on claims, with no syntax or density condition. -/
structure Truncated (s : Set (Φ → R)) where
  truth : Φ
  neg : Φ → Φ
  cut : Φ → Φ → Φ
  unit : ∀ v ∈ s, ∀ a, 0 ≤ v a ∧ v a ≤ 1
  top : ∀ v ∈ s, v truth = 1
  compl : ∀ v ∈ s, ∀ a, v (neg a) = 1 - v a
  sub : ∀ v ∈ s, ∀ a b, v (cut a b) = max 0 (v a - v b)

namespace Truncated

variable [Archimedean R] (m : Truncated s)

/-- If a positive number can always be doubled within a set,
that set cannot be bounded above by one. -/
private theorem no_growth (f : Φ → R) (good : Φ → Prop)
    (bound : ∀ i, f i ≤ 1)
    (step : ∀ i, good i → 0 < f i → ∃ j, good j ∧ f j = 2 * f i)
    (i : Φ) (ok : good i) (pos : 0 < f i) : False := by
  have seq (n : ℕ) : ∃ j, good j ∧ f j = 2 ^ n * f i := by
    induction n with
    | zero => exact ⟨i, ok, by simp⟩
    | succ n ih =>
      obtain ⟨j, hj, e⟩ := ih
      obtain ⟨k, hk, d⟩ := step j hj (by rw [e]; positivity)
      exact ⟨k, hk, by rw [d, e, pow_succ']; ring⟩
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one pos (show (1 : R) / 2 < 1 by norm_num)
  obtain ⟨j, _, eq⟩ := seq n
  rw [div_pow, one_pow, div_lt_iff₀' (by positivity)] at hn
  exact hn.not_ge (eq ▸ bound j)

include m

/-- Double the gap while the two values are on one side of 1/2.
Once they straddle it, a further truncation gives zero on one side,
and repeated truncated doubling saturates the other side. -/
theorem pair {x y : Φ → R} (hx : x ∈ s) (hy : y ∈ s) (hne : x ≠ y) :
    ∃ a, x a = 1 ∧ y a = 0 := by
  have orient : ∃ i, y i < x i := by
    by_contra! h
    apply hne
    funext i
    have e := h (m.neg i)
    rw [m.compl x hx, m.compl y hy] at e
    exact le_antisymm (h i) (by linarith)
  obtain ⟨a, ha⟩ := orient
  let high := fun i => m.cut i (m.neg i)
  let low := fun i => m.neg (m.cut (m.neg i) i)
  have hi v (hv : v ∈ s) i : v (high i) = max 0 (2 * v i - 1) := by
    simp only [high, m.sub v hv, m.compl v hv]
    congr 1
    ring
  have lo v (hv : v ∈ s) i : v (low i) = min 1 (2 * v i) := by
    simp only [low, m.compl v hv, m.sub v hv]
    rcases le_total 1 (2 * v i) with h | h
    · rw [max_eq_left (by linarith), min_eq_left h]
      ring
    · rw [max_eq_right (by linarith), min_eq_right h]
      ring
  by_contra missing
  have endpoint (i) (hy0 : y i = 0) (hx0 : 0 < x i) : False := by
    refine no_growth x (fun j => y j = 0) (fun j => (m.unit x hx j).2) ?_ i hy0 hx0
    intro j hj _
    have eq : y (low j) = 0 := by rw [lo y hy, hj, mul_zero, min_eq_right zero_le_one]
    refine ⟨low j, eq, ?_⟩
    rw [lo x hx]
    apply min_eq_right
    by_contra! big
    exact missing ⟨low j, (lo x hx _).trans (min_eq_left big.le), eq⟩
  refine no_growth (fun i => x i - y i) (fun _ => True)
    (fun i => (sub_le_self _ (m.unit y hy i).1).trans (m.unit x hx i).2)
    ?_ a trivial (sub_pos.mpr ha)
  intro i _ pos
  by_cases h : 2 * x i ≤ 1
  · refine ⟨low i, trivial, ?_⟩
    rw [lo x hx, lo y hy, min_eq_right h, min_eq_right (by linarith)]
    ring
  have hy' : 1 ≤ 2 * y i := by
    by_contra! h'
    apply endpoint (high i)
    · rw [hi y hy, max_eq_left (by linarith)]
    · rw [hi x hx]
      exact lt_max_of_lt_right (by linarith)
  refine ⟨high i, trivial, ?_⟩
  rw [hi x hx, hi y hy, max_eq_right (by linarith), max_eq_right (by linarith)]
  ring


theorem separate {x : Φ → R} (hx : x ∈ s) (t : Finset (Φ → R))
    (st : ↑t ⊆ s) (fresh : x ∉ t) :
    ∃ a, x a = 1 ∧ ∀ y ∈ t, y a = 0 := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨m.truth, m.top x hx, by simp⟩
  | @insert y t _ ih =>
    have hy : y ∈ s := st (Finset.mem_insert_self _ _)
    rw [Finset.mem_insert] at fresh
    obtain ⟨hne, hxt⟩ := not_or.mp fresh
    obtain ⟨a, ax, ay⟩ := m.pair hx hy hne
    obtain ⟨b, bx, bt⟩ := ih (fun _ hy => st (Finset.mem_insert_of_mem hy)) hxt
    refine ⟨m.cut a (m.neg b), ?_, fun z hz => ?_⟩
    · simp [m.sub x hx, m.compl x hx, ax, bx]
    have zmem : z ∈ s := st hz
    rw [m.sub z zmem, m.compl z zmem]
    apply max_eq_left
    rcases Finset.mem_insert.mp hz with rfl | ht
    · rw [ay]
      linarith [(m.unit z zmem b).2]
    · rw [bt z ht]
      linarith [(m.unit z zmem a).2]

/-- All unit peaks can be realized by individual terms. When adding a
new term u, replace each old a by max(0, a−u), bounded by (1−u)a. -/
theorem tickets (t : Finset (Φ → R)) (st : ↑t ⊆ s) :
    ∃ g : (Φ → R) → Φ, (∀ x ∈ t, x (g x) = 1) ∧
      ∀ z ∈ s, ∑ x ∈ t, z (g x) ≤ 1 := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨fun _ => m.truth, by simp⟩
  | @insert x t fresh ih =>
    have hx : x ∈ s := st (Finset.mem_insert_self _ _)
    have sub : ↑t ⊆ s := fun _ hy => st (Finset.mem_insert_of_mem hy)
    obtain ⟨f, peak, cap⟩ := ih sub
    obtain ⟨a, ax, at₀⟩ := m.separate hx t sub fresh
    let g := fun y => if y = x then a else m.cut (f y) a
    have gx : g x = a := ite_eq_left rfl
    have old (y) (hy : y ∈ t) : g y = m.cut (f y) a :=
      ite_eq_right (ne_of_mem_of_not_mem hy fresh)
    refine ⟨g, fun y hy => ?_, fun z hz => ?_⟩
    · rcases Finset.mem_insert.mp hy with rfl | h
      · rwa [gx]
      · rw [old y h, m.sub y (sub h), peak y h, at₀ y h, sub_zero, max_eq_right zero_le_one]
    rw [Finset.sum_insert fresh, gx]
    have ha := m.unit z hz a
    have u := sub_nonneg.mpr ha.2
    calc
      _ ≤ z a + (1 - z a) * ∑ y ∈ t, z (f y) := by
        rw [Finset.mul_sum]
        refine add_le_add_right (Finset.sum_le_sum fun y hy => ?_) _
        rw [old y hy, m.sub z hz]
        obtain ⟨lo, hi⟩ := m.unit z hz (f y)
        exact max_le (mul_nonneg u lo) (by linarith [mul_le_of_le_one_right ha.1 hi])
      _ ≤ 1 := by linarith [mul_le_mul_of_nonneg_left (cap z hz) u]

theorem packs : Packs s := by
  intro t st
  obtain ⟨g, peak, cap⟩ := m.tickets t st
  refine ⟨fun y => (0, Finsupp.single (g y) 1), ?_⟩
  simpa only [value, Finsupp.sum_single_index, zero_mul, zero_add, one_mul]
    using And.intro peak (And.intro (show ∀ y ∈ t, ∀ z ∈ s, 0 ≤ z (g y) from
      fun _ _ z hz => (m.unit z hz _).1) cap)

end Truncated

end Rati.LogicalInduction.BooleanFrontier

namespace Rati.LogicalInduction.GradedClaims.Lukasiewicz

/-- Negated implication is truncated subtraction. -/
def truncated (s : Set Assignment) : BooleanFrontier.Truncated (value '' s) where
  truth := .imp (.atom 0) (.atom 0)
  neg := .neg
  cut x y := .neg (Formula.imp x y)
  unit := by rintro _ ⟨v, _, rfl⟩; exact unit v
  top := by
    rintro _ ⟨v, _, rfl⟩
    simp [value, Formula.imp, PropExpr.fold]
  compl := by rintro _ ⟨v, _, rfl⟩ a; rfl
  sub := by
    rintro _ ⟨v, _, rfl⟩ a b
    change 1 - min 1 (1 - value v a + value v b) = _
    rcases le_total (value v a) (value v b) with h | h
    · rw [min_eq_left (by linarith), max_eq_left (by linarith)]
      ring
    · rw [min_eq_right (by linarith), max_eq_right (by linarith)]
      ring

theorem value_injective : Function.Injective value := by
  intro x y h
  exact funext fun i => Subtype.ext (congrFun h (.atom i))

theorem unrestricted_iff (W : WorldStream Assignment) :
    (∃ P, IsLogicalInductorStream W value Set.univ P) ↔ ∃ n, (W.atDay n).Finite := by
  have bounded : ∀ φ, ∃ b : ℚ, ∀ v ∈ W.atDay 0, |value v φ| ≤ b := by
    intro φ
    refine ⟨1, fun v _ => ?_⟩
    obtain ⟨lo, hi⟩ := unit v φ
    rwa [abs_of_nonneg lo]
  rw [BooleanFrontier.exists_iff bounded (fun n => (truncated (W.atDay n)).packs)]
  simp_rw [Set.finite_image_iff value_injective.injOn]

end Rati.LogicalInduction.GradedClaims.Lukasiewicz

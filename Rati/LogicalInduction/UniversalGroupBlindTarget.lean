/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalGroupUniformPrice

/-!
# Choosing consecutive groups to fit a single target

A price vector bounded by one half and tending to zero admits a grouping
into finite intervals on which it is safe. Within group `i` the price is
a scaled possible world of weight at most `1 / (2 * 4^i)`. The sum of
these weights is bounded by two thirds, leaving a uniform depth margin.

This works in particular for every dyadic code, even when there is no
restriction on its sequence of finite supports.
-/

namespace Rati.LogicalInduction.Universal.Groups

open Finset

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {block : ℕ → ℕ} {p : ℕ → R}

/-- All finite supports contained in a single class of the given partition. -/
def oneBlock (block : ℕ → ℕ) : Set (Finset ℕ) := {F | (F.image block).card ≤ 1}

theorem full_oneBlock (block : ℕ → ℕ) : Full (oneBlock block) :=
  fun j => by simp [oneBlock]

theorem grouped_oneBlock (finite : ∀ b, ∃ m, ∀ j, block j = b → j < m) :
    Grouped (oneBlock block) :=
  ⟨block, finite, 1, fun _ h => h⟩

namespace Blind

/-- Budget allocated to group `i`. -/
def weight (R : Type*) [Field R] (i : ℕ) : R := (1 / 2 : R) ^ (2 * i + 1)

theorem positive (i : ℕ) : 0 < weight R i := by unfold weight; positivity

private theorem total (n : ℕ) : ∑ i ∈ range n, weight R i ≤ 2 / 3 := by
  have eq : ∑ i ∈ range n, weight R i + 4 / 3 * weight R n = 2 / 3 := by
    induction n with
    | zero => norm_num [weight]
    | succ n ih =>
      have next : weight R (n + 1) = weight R n * (1 / 2) ^ 2 := by
        unfold weight
        rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 2 by omega, pow_add]
      rw [sum_range_succ, next]
      linarith
  exact (le_add_of_nonneg_right (mul_nonneg (by positivity) (positive n).le)).trans_eq eq

/-- Each finite portfolio needs just finitely many scaled worlds,
one for each represented block. The same lower bound works with
additional worlds as long as their negatives are also available. -/
theorem center_on {s : Set (ℕ → R)}
    (kept : (stream R (oneBlock block)).atDay 0 ⊆ s)
    (symm : ∀ w ∈ s, -w ∈ s)
    (finite : ∀ b, ∃ m, ∀ j, block j = b → j < m)
    (bound : ∀ j, |p j| ≤ weight R (block j)) :
    Centered s eval p 5 := by
  let w (i j : ℕ) := if block j = i then p j / weight R i else 0
  have mem (i : ℕ) : w i ∈ (stream R (oneBlock block)).atDay 0 := by
    obtain ⟨m, cutoff⟩ := finite i
    let F := (range m).filter (fun j => block j = i)
    have sub : F.image block ⊆ {i} := by
      intro b hb
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hb
      exact mem_singleton.mpr (mem_filter.mp hj).2
    refine ⟨fun j => ?_, F, (card_le_card sub).trans_eq (card_singleton _), fun j hj => ?_⟩
    · by_cases eq : block j = i
      · rw [show w i j = _ from ite_eq_left eq, abs_div, abs_of_pos (positive (R := R) i),
          div_le_iff₀ (positive i), one_mul, ← eq]
        exact bound j
      simp [w, eq]
    exact ite_eq_right fun eq => hj (mem_filter.mpr ⟨mem_range.mpr (cutoff j eq), eq⟩)
  rw [centered_floor_iff]
  intro q b low v hv
  have nn : b ≤ 0 := by
    simpa [eval, value_zero_left] using low _ (kept (zero (full_oneBlock block) 0))
  have high : b ≤ value ((-1 : R) • v) q := by
    rw [neg_one_smul]
    exact low _ (symm _ hv)
  rw [value_smul_left] at high
  have lower (n : ℕ) : (∑ i ∈ range n, weight R i) * b ≤
      value (∑ i ∈ range n, weight R i • w i) q := by
    induction n with
    | zero => simp [value_zero_left]
    | succ i ih =>
      rw [sum_range_succ, sum_range_succ, add_mul, value_add_left, value_smul_left]
      exact add_le_add ih (mul_le_mul_of_nonneg_left (low _ (kept (mem i))) (positive i).le)
  let n := q.support.sup (fun j => block j + 1)
  have eq : value p q = value (∑ i ∈ range n, weight R i • w i) q := by
    apply value_congr
    intro j hj
    have inside : block j ∈ range n :=
      mem_range.mpr (le_sup (f := fun j => block j + 1) hj)
    rw [Finset.sum_apply, sum_eq_single_of_mem (block j) inside]
    · simp [w, mul_div_cancel₀ _ (positive (R := R) (block j)).ne']
    intro i _ ne
    simp [w, Ne.symm ne]
  have lower' := (mul_le_mul_of_nonpos_right (total n) nn).trans (lower n)
  rw [eq]
  change value v q - b ≤ _
  linarith

theorem center (finite : ∀ b, ∃ m, ∀ j, block j = b → j < m)
    (bound : ∀ j, |p j| ≤ weight R (block j)) :
    Centered ((stream R (oneBlock block)).atDay 0) eval p 5 := by
  refine center_on Set.Subset.rfl ?_ finite bound
  intro w hw
  obtain ⟨F, hF, off⟩ := hw.2
  exact ⟨fun j => by simpa using hw.1 j, F, hF, fun j hj => by simp [off j hj]⟩

/-- Group each successive tail once every remaining quote fits inside
the next weight. The partition may depend on the whole price vector. -/
private theorem fit (small : ∀ j, |p j| ≤ 1 / 2)
    (vanish : ∀ ε : R, 0 < ε → ∃ m, ∀ j ≥ m, |p j| ≤ ε) :
    ∃ block : ℕ → ℕ, Monotone block ∧ (∀ b, ∃ m, ∀ j, block j = b → j < m) ∧
      ∀ j, |p j| ≤ weight R (block j) := by
  choose N limit using fun i => vanish _ (positive (i + 1))
  have cover (j : ℕ) : ∃ i, j < N i + i + 1 := ⟨j, by omega⟩
  let block (j : ℕ) := Nat.find (cover j)
  have upper (j : ℕ) : j < N (block j) + block j + 1 := Nat.find_spec (cover j)
  refine ⟨block, fun j k le => Nat.find_min' (cover j) (le.trans_lt (upper k)),
    fun b => ⟨N b + b + 1, fun j eq => eq ▸ upper j⟩, fun j => ?_⟩
  cases eq : block j with
  | zero => simpa [weight] using small j
  | succ i =>
    have before : i < Nat.find (cover j) := by change i < block j; omega
    have late := Nat.find_min (cover j) before
    exact limit i j (by omega)

end Blind

/-- Any uniformly half-bounded vanishing target is safe for at least
one partition into consecutive finite groups. No completeness is used. -/
theorem safe_oneBlock (small : ∀ j, |p j| ≤ 1 / 2)
    (vanish : ∀ ε : R, 0 < ε → ∃ m, ∀ j ≥ m, |p j| ≤ ε) :
    ∃ block : ℕ → ℕ, Monotone block ∧ (∀ b, ∃ m, ∀ j, block j = b → j < m) ∧
      IsLogicalInductorStream (stream R (oneBlock block)) eval Set.univ (fun _ => p) := by
  obtain ⟨block, mono, finite, fit⟩ := Blind.fit small vanish
  exact ⟨block, mono, finite, li_of_centered (Blind.center finite fit)⟩

namespace Coding

variable {S : Set (Finset ℕ)}

/-- Discarding a finite prefix of the support code leaves a tail
bound independent of the support sizes. -/
private theorem price_tail (x : Code S) {a j : ℕ} (le : a ≤ j + 1)
    (miss : ∀ t < a, j ∉ (x t).val) :
    |price R x j| ≤ (1 / 2 : R) ^ (a + 1) := by
  let term (t : ℕ) := bump R t (x t).val j
  have early : ∑ t ∈ range a, term t = 0 := by
    refine sum_eq_zero fun t ht => ?_
    simp [term, bump, miss t (mem_range.mp ht)]
  have eq : price R x j = ∑ t ∈ Ico a (j + 1), term t := by
    change ∑ t ∈ range (j + 1), term t = _
    rw [← sum_range_add_sum_Ico term le, early, zero_add]
  have bound (t : ℕ) (_ : t ∈ Ico a (j + 1)) : |term t| ≤ mass R t := by
    unfold term bump
    split
    · exact (abs_of_pos (mass_pos R t)).le
    simpa using (mass_pos R t).le
  have sum (n : ℕ) :
      ∑ t ∈ range n, mass R t + (1 / 2 : R) ^ (n + 1) = 1 / 2 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, mass, pow_succ _ (n + 1)]
      linarith
  rw [eq]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum bound).trans ?_)
  have rem : 0 ≤ (1 / 2 : R) ^ (j + 1 + 1) := by positivity
  linarith only [sum a, sum (j + 1), sum_range_add_sum_Ico (mass R) le, rem]

theorem price_small (x : Code S) (j : ℕ) : |price R x j| ≤ 1 / 2 := by
  simpa using price_tail (R := R) x (Nat.zero_le (j + 1)) (by simp)

theorem price_vanishes [Archimedean R] (x : Code S) (ε : R) (pos : 0 < ε) :
    ∃ m, ∀ j ≥ m, |price R x j| ≤ ε := by
  obtain ⟨a, _, small⟩ := (Refresh.dyadic_cost R).small 0 pos
  let n := (range a).sup (fun t => (x t).val.sup Nat.succ)
  refine ⟨max a n, fun j hj => ?_⟩
  obtain ⟨early, late⟩ := max_le_iff.mp hj
  refine (price_tail x (early.trans (Nat.le_succ _)) ?_).trans (small _ (Nat.le_succ _))
  intro t ht mem
  have lt : j < (x t).val.sup Nat.succ := le_sup (f := Nat.succ) mem
  exact lt.not_ge ((le_sup (f := fun t => (x t).val.sup Nat.succ)
    (mem_range.mpr ht)).trans late)

theorem safe_oneBlock [Archimedean R] (x : Code S) :
    ∃ block : ℕ → ℕ, Monotone block ∧ (∀ b, ∃ m, ∀ j, block j = b → j < m) ∧
      IsLogicalInductorStream (stream R (oneBlock block)) eval Set.univ
        (fun _ => price R x) :=
  Groups.safe_oneBlock (price_small x) (price_vanishes x)

end Coding
end Rati.LogicalInduction.Universal.Groups

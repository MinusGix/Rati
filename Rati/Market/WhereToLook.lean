/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Market.MissingIdea
import Mathlib.Data.ZMod.Basic

/-!
# Where to Look

`MissingIdea` leaves the search for what one overlooks to watchers, and each of them has to know
where to look. Is there a good order in which to try the features of a situation, and does one
discovery say where to look next? A look at some features is worth as much as it takes away from
the average surprise at the outcome (`leftover`).

* **`no_good_order`**: before the first discovery there is no good order. Whatever rule one follows,
  and however it uses what one has seen, all one sees is noise, and some truth is found late.
* **`leftover_together`**: some truths are *hidden together*. As long as one does not look at all
  their features at once, they show nothing, and then they show everything. **`search_together`**:
  so one has to try the groups of features one after the other.
* **`stairs`**: other truths have stairs. Each step needs only a few further features at once, and
  pays. Then each discovery shows where to look next, and a search that always takes a step that
  pays arrives. **`together_stairs`**: for what is hidden together, the only step has the height of
  the whole group.
* **`conditions_come_second`**: an idea that is right only under a condition can be such a case. If
  the condition does not change what happens on average, it shows nothing alone
  (`condition_hidden`). In the example it shows once the idea has been found. So a natural place to
  look next is what decides when the last discovery is right.

With `N` features, a step of height `l` takes at most `(N + 1) ^ l` looks (`card_looks_le`). So the
highest step matters, and hardly the number of steps.

## Background

The height of the highest step is close to the *leap complexity* of Abbe, Boix-Adserà and
Misiakiewicz, *SGD Learning on Neural Networks: Leap Complexity and Saddle-to-Saddle Dynamics*. That
parities are invisible to partial looks is well known.

## What is not covered

The list of features is given. The laws are known to whoever looks, so this is not about how much
data a look needs. `search_together` limits how much one looks at, and not how long one thinks.
Whoever records all features at once can look for what is hidden together later, in the same data.
-/

namespace Rati.Market

open scoped BigOperators

/-! ## §1. What a look can show -/

section Look

variable {X Y C D : Type*} [Fintype X] [Fintype Y] [Fintype C] [DecidableEq C] [Fintype D]
  [DecidableEq D]

/-- `r x y` is the chance that the situation is `x` and the outcome is `y`. -/
structure IsLaw (r : X → Y → ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ r x y
  sum_one : ∑ x, ∑ y, r x y = 1

/-- The chance that a look `f` at the situation shows `c` and the outcome is `y`. -/
def shows (r : X → Y → ℝ) (f : X → C) (c : C) (y : Y) : ℝ := ∑ x with f x = c, r x y

/-- What to expect after a look has shown `c`. -/
noncomputable def expects (r : X → Y → ℝ) (f : X → C) (c : C) (y : Y) : ℝ :=
  shows r f c y / ∑ z, shows r f c z

/-- How surprising the outcome still is, on average, for somebody who looks at the situation through
`f` and knows all about what they see. -/
noncomputable def leftover (r : X → Y → ℝ) (f : X → C) : ℝ :=
  ∑ x, ∑ y, r x y * Real.log (1 / expects r f (f x) y)

variable {r : X → Y → ℝ}

omit [Fintype Y] [Fintype C] in
theorem shows_nonneg (hr : ∀ x y, 0 ≤ r x y) (f : X → C) (c : C) (y : Y) : 0 ≤ shows r f c y :=
  Finset.sum_nonneg fun x _ => hr x y

omit [Fintype Y] in
/-- Averages of what depends only on the look. -/
theorem sum_look (r : X → Y → ℝ) (f : X → C) (G : C → ℝ) (y : Y) :
    ∑ x, r x y * G (f x) = ∑ c, shows r f c y * G c := by
  rw [← Finset.sum_fiberwise _ f]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [shows, Finset.sum_mul]
  exact Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2]

theorem leftover_eq (r : X → Y → ℝ) (f : X → C) :
    leftover r f = ∑ y, ∑ c, shows r f c y * Real.log (1 / expects r f c y) := by
  rw [leftover, Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => sum_look r f (fun c => Real.log (1 / expects r f c y)) y

omit [Fintype Y] [Fintype C] in
private theorem shows_pos (hr : ∀ x y, 0 ≤ r x y) (f : X → C) {x : X} {y : Y} (h : 0 < r x y) :
    0 < shows r f (f x) y :=
  Finset.sum_pos' (fun x _ => hr x y) ⟨x, by simp, h⟩

omit [Fintype C] in
theorem expects_pos (hr : ∀ x y, 0 ≤ r x y) (f : X → C) {x : X} {y : Y} (h : 0 < r x y) :
    0 < expects r f (f x) y :=
  div_pos (shows_pos hr f h) (Finset.sum_pos' (fun z _ => shows_nonneg hr f _ z)
    ⟨y, Finset.mem_univ y, shows_pos hr f h⟩)

omit [Fintype C] in
theorem expects_nonneg (hr : ∀ x y, 0 ≤ r x y) (f : X → C) (c : C) (y : Y) :
    0 ≤ expects r f c y :=
  div_nonneg (shows_nonneg hr f c y) (Finset.sum_nonneg fun z _ => shows_nonneg hr f c z)

omit [Fintype C] in
theorem expects_sum_le (r : X → Y → ℝ) (f : X → C) (c : C) : ∑ y, expects r f c y ≤ 1 := by
  simp only [expects]
  rw [← Finset.sum_div]
  exact div_self_le_one _

omit [Fintype C] in
/-- **The Best Idea for a Look**: no idea that sees only what `f` shows is less surprised on average
than `expects r f`. -/
theorem leftover_le [Finite C] (hr : IsLaw r) (f : X → C) {q : C → Y → ℝ} (h0 : ∀ c y, 0 ≤ q c y)
    (h1 : ∀ c, ∑ y, q c y ≤ 1) (hq : ∀ x y, 0 < r x y → 0 < q (f x) y) :
    leftover r f ≤ ∑ x, ∑ y, r x y * Real.log (1 / q (f x) y) := by
  have := Fintype.ofFinite C
  have hterm : ∀ x y, r x y * Real.log (1 / expects r f (f x) y) -
      r x y * Real.log (1 / q (f x) y) ≤ r x y * (q (f x) y / expects r f (f x) y) - r x y := by
    intro x y
    rcases (hr.nonneg x y).eq_or_lt with h | h
    · simp [← h]
    · have h2 := expects_pos hr.nonneg f h
      have h3 := Real.log_le_sub_one_of_pos (div_pos (hq x y h) h2)
      rw [Real.log_div (hq x y h).ne' h2.ne'] at h3
      rw [one_div, one_div, Real.log_inv, Real.log_inv, ← mul_sub, ← mul_sub_one]
      exact mul_le_mul_of_nonneg_left (by linarith) h.le
  have hsum : ∑ x, ∑ y, r x y * (q (f x) y / expects r f (f x) y) ≤ 1 := by
    have h2 : ∀ c y, shows r f c y * (q c y / expects r f c y) ≤
        (∑ z, shows r f c z) * q c y := fun c y => by
      have h3 := shows_nonneg hr.nonneg f c
      have h4 : 0 ≤ ∑ z, shows r f c z := Finset.sum_nonneg fun z _ => h3 z
      rcases (h3 y).eq_or_lt with h | h
      · rw [← h, zero_mul]
        exact mul_nonneg h4 (h0 c y)
      · refine le_of_eq ?_
        have h5 : ∑ z, shows r f c z ≠ 0 := (h.trans_le
          (Finset.single_le_sum (fun z _ => h3 z) (Finset.mem_univ y))).ne'
        have h6 := h.ne'
        rw [expects]
        field_simp
    calc _ = ∑ y, ∑ c, shows r f c y * (q c y / expects r f c y) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun y _ =>
            sum_look r f (fun c => q c y / expects r f c y) y
      _ ≤ ∑ y, ∑ c, (∑ z, shows r f c z) * q c y :=
          Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun c _ => h2 c y
      _ = ∑ c, (∑ z, shows r f c z) * ∑ y, q c y := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun c _ => (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ c, ∑ z, shows r f c z := Finset.sum_le_sum fun c _ => mul_le_of_le_one_right
          (Finset.sum_nonneg fun z _ => shows_nonneg hr.nonneg f c z) (h1 c)
      _ = 1 := by
          rw [Finset.sum_comm, ← hr.sum_one, Finset.sum_comm (s := Finset.univ (α := X))]
          exact Finset.sum_congr rfl fun y _ => Finset.sum_fiberwise _ f _
  have h2 := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) =>
    Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => hterm x y
  simp only [Finset.sum_sub_distrib, hr.sum_one] at h2
  rw [leftover]
  linarith

omit [Fintype C] [Fintype D] in
/-- Whoever sees more is not more surprised. -/
theorem leftover_mono [Finite C] (hr : IsLaw r) (f : X → C) (g : C → D) :
    leftover r f ≤ leftover r fun x => g (f x) :=
  leftover_le hr f (q := fun c y => expects r (fun x => g (f x)) (g c) y)
    (fun _ _ => expects_nonneg hr.nonneg _ _ _) (fun _ => expects_sum_le r _ _)
    fun _ _ h => expects_pos hr.nonneg _ h

omit [Fintype C] in
theorem leftover_nonneg (hr : IsLaw r) (f : X → C) : 0 ≤ leftover r f :=
  Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => by
    rcases (hr.nonneg x y).eq_or_lt with h | h
    · simp [← h]
    · refine mul_nonneg h.le (Real.log_nonneg ((one_le_div (expects_pos hr.nonneg f h)).mpr ?_))
      exact (Finset.single_le_sum (fun z _ => expects_nonneg hr.nonneg f _ z)
        (Finset.mem_univ y)).trans (expects_sum_le r f _)

omit [Fintype C] in
theorem leftover_le_log [Finite C] (hr : IsLaw r) (f : X → C) :
    leftover r f ≤ Real.log (Fintype.card Y) := by
  have hY : (0 : ℝ) < Fintype.card Y := by
    by_contra h
    have h1 : IsEmpty Y := Fintype.card_eq_zero_iff.mp (by
      exact_mod_cast le_antisymm (not_lt.mp h) (Nat.cast_nonneg _))
    exact zero_ne_one ((by simp : (0 : ℝ) = ∑ x, ∑ y, r x y).trans hr.sum_one)
  refine (leftover_le hr f (q := fun _ _ => 1 / Fintype.card Y) (fun _ _ => by positivity)
    (fun _ => by simp [hY.ne']) fun _ _ _ => by positivity).trans (le_of_eq ?_)
  simp only [one_div_one_div, ← Finset.sum_mul, hr.sum_one, one_mul]

end Look

/-! ## §2. Climbing -/

section Climb

variable {F A Y : Type*} [Fintype F] [DecidableEq F] [Fintype A] [DecidableEq A] [Fintype Y]

/-- A look at the features in `S` and at nothing else. -/
def glance (S : Finset F) (x : F → A) (i : F) : Option A := if i ∈ S then some (x i) else none

/-- One looks at the features in `S`, and then `n` times at up to `l` further ones together, each
time because this takes away at least `g` of the surprise. So one comes to look at `S'`. -/
def Climbs (r : (F → A) → Y → ℝ) (l : ℕ) (g : ℝ) : ℕ → Finset F → Finset F → Prop
  | 0, S, S' => S' = S
  | n + 1, S, S' => ∃ T : Finset F, T.card ≤ l ∧
      leftover r (glance (S ∪ T)) + g ≤ leftover r (glance S) ∧ Climbs r l g n (S ∪ T) S'

variable {r : (F → A) → Y → ℝ} {l : ℕ} {g : ℝ}

theorem leftover_glance_mono (hr : IsLaw r) {S S' : Finset F} (h : S ⊆ S') :
    leftover r (glance S') ≤ leftover r (glance S) := by
  let cut : (F → Option A) → F → Option A := fun c i => if i ∈ S then c i else none
  have h1 : (fun x => cut (glance S' x)) = glance S := by
    funext x i
    by_cases hi : i ∈ S
    · simp [cut, glance, hi, h hi]
    · simp [cut, glance, hi]
  have h2 := leftover_mono hr (glance S') cut
  rwa [h1] at h2

theorem Climbs.gain {n : ℕ} {S S' : Finset F} (h : Climbs r l g n S S') :
    leftover r (glance S') + g * n ≤ leftover r (glance S) := by
  induction n generalizing S with
  | zero =>
    obtain rfl : S' = S := h
    simp
  | succ n ih =>
    obtain ⟨T, -, h1, h2⟩ := h
    have := ih h2
    push_cast
    linarith

theorem climb_ends (hr : IsLaw r) (hg : 0 < g) (l : ℕ) (S : Finset F) :
    ∃ n S', Climbs r l g n S S' ∧ ∀ T : Finset F, T.card ≤ l →
      leftover r (glance S') < leftover r (glance (S' ∪ T)) + g := by
  have key : ∀ (N : ℕ) (S : Finset F), leftover r (glance S) < g * N →
      ∃ n S', Climbs r l g n S S' ∧ ∀ T : Finset F, T.card ≤ l →
        leftover r (glance S') < leftover r (glance (S' ∪ T)) + g := fun N => by
    induction N with
    | zero =>
      intro S h
      rw [Nat.cast_zero, mul_zero] at h
      exact absurd (leftover_nonneg hr _) (not_le.mpr h)
    | succ N ih =>
      intro S h
      by_cases h1 : ∃ T : Finset F, T.card ≤ l ∧
          leftover r (glance (S ∪ T)) + g ≤ leftover r (glance S)
      · obtain ⟨T, hT, h2⟩ := h1
        obtain ⟨n, S', h3, h4⟩ := ih (S ∪ T) (by push_cast at h; linarith)
        exact ⟨n + 1, S', ⟨T, hT, h2, h3⟩, h4⟩
      · push Not at h1
        exact ⟨0, S, rfl, h1⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (leftover r (glance S) / g)
  exact key N S (by rwa [div_lt_iff₀ hg, mul_comm] at hN)

/-- The truth **has stairs** of height at most `l`: whatever one looks at, either at most `δ` is
left that the features could explain, or up to `l` further features together take away at least
`g`. -/
def HasStairs (r : (F → A) → Y → ℝ) (l : ℕ) (g δ : ℝ) : Prop :=
  ∀ S : Finset F, leftover r (glance S) ≤ leftover r (glance Finset.univ) + δ ∨
    ∃ T : Finset F, T.card ≤ l ∧ leftover r (glance (S ∪ T)) + g ≤ leftover r (glance S)

/-- **Each Discovery Shows Where to Look Next**: if the truth has stairs of height at most `l`, one
can start from nothing and add up to `l` features at a time, each time because it pays, until hardly
anything is left to explain. The number of steps is at most `log (number of outcomes) / g`. -/
theorem stairs (hr : IsLaw r) (hg : 0 < g) {δ : ℝ} (h : HasStairs r l g δ) :
    ∃ n S, Climbs r l g n ∅ S ∧ leftover r (glance S) ≤ leftover r (glance Finset.univ) + δ ∧
      g * n ≤ Real.log (Fintype.card Y) := by
  obtain ⟨n, S, h1, h2⟩ := climb_ends hr hg l ∅
  refine ⟨n, S, h1, (h S).resolve_right ?_, ?_⟩
  · rintro ⟨T, hT, h3⟩
    exact absurd h3 (not_le.mpr (h2 T hT))
  · have h3 := h1.gain
    have h4 := leftover_nonneg hr (glance S)
    have h5 := leftover_le_log hr (glance (∅ : Finset F))
    linarith

omit [DecidableEq F] in
/-- How many looks one step takes at most. -/
theorem card_looks_le (l : ℕ) : (Finset.univ.filter fun T : Finset F => T.card ≤ l).card ≤
    (Fintype.card F + 1) ^ l := by
  classical
  have h1 : Finset.univ.filter (fun T : Finset F => T.card ≤ l) ⊆
      Finset.univ.image fun u : Fin l → Option F =>
        Finset.univ.filter fun i => ∃ j, u j = some i := by
    intro T hT
    have hT := (Finset.mem_filter.mp hT).2
    refine Finset.mem_image.mpr ⟨fun j => if h : j.1 < T.card then
      some (T.equivFin.symm ⟨j.1, h⟩).1 else none, Finset.mem_univ _, ?_⟩
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, hj⟩
      split_ifs at hj with h
      exact Option.some_injective _ hj ▸ (T.equivFin.symm ⟨j.1, h⟩).2
    · intro hi
      refine ⟨⟨(T.equivFin ⟨i, hi⟩).1, (T.equivFin ⟨i, hi⟩).2.trans_le hT⟩, ?_⟩
      simp [(T.equivFin ⟨i, hi⟩).2]
  refine (Finset.card_le_card h1).trans (Finset.card_image_le.trans (le_of_eq ?_))
  simp

end Climb

/-! ## §3. Hidden together -/

section Parity

variable {F : Type*} [Fintype F] [DecidableEq F]

/-- Features are fair coins, and the outcome says whether an odd number of those in `K` are `1`. -/
noncomputable def together (K : Finset F) (x : F → ZMod 2) (y : ZMod 2) : ℝ :=
  if ∑ i ∈ K, x i = y then 1 / Fintype.card (F → ZMod 2) else 0

/-- What a look at `S` shows if the outcome is a fair coin that has nothing to do with the
features. -/
noncomputable def noise (S : Finset F) (c : F → Option (ZMod 2)) (_ : ZMod 2) : ℝ :=
  (∑ x : F → ZMod 2 with glance S x = c, (1 : ℝ) / Fintype.card (F → ZMod 2)) / 2

theorem together_law (K : Finset F) : IsLaw (together K) where
  nonneg x y := by
    unfold together
    split_ifs <;> positivity
  sum_one := by simp [together]

/-- **Hidden Together**: a look that misses one of the features in `K` shows nothing but noise. -/
theorem shows_together {K S : Finset F} (h : ¬K ⊆ S) (c : F → Option (ZMod 2)) (y : ZMod 2) :
    shows (together K) (glance S) c y = noise S c y := by
  obtain ⟨i, hiK, hiS⟩ := Finset.not_subset.mp h
  -- Flipping the missed feature changes the outcome, but not what is seen.
  have hflip : ∀ y, shows (together K) (glance S) c y =
      shows (together K) (glance S) c (y + 1) := fun y => by
      rw [shows, shows, Finset.sum_filter, Finset.sum_filter,
        ← Equiv.sum_comp (Equiv.addRight (Pi.single i (1 : ZMod 2)))]
      refine Finset.sum_congr rfl fun x _ => ?_
      have h1 : glance S (x + Pi.single i 1) = glance S x := by
        funext j
        by_cases hj : j ∈ S
        · have hij : j ≠ i := fun h => hiS (h ▸ hj)
          simp [glance, hj, hij]
        · simp [glance, hj]
      have h2 : ∑ j ∈ K, (x + Pi.single i 1 : F → ZMod 2) j = ∑ j ∈ K, x j + 1 := by
        simp [Finset.sum_add_distrib, hiK]
      have h3 : (∑ j ∈ K, x j + 1 = y) ↔ (∑ j ∈ K, x j = y + 1) := by
        generalize ∑ j ∈ K, x j = z
        revert z y
        decide
      simp only [Equiv.coe_addRight, h1, together, h2, h3]
  have hsum : shows (together K) (glance S) c y + shows (together K) (glance S) c (y + 1) =
      ∑ x : F → ZMod 2 with glance S x = c, (1 : ℝ) / Fintype.card (F → ZMod 2) := by
    rw [shows, shows, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    have h3 : ∀ z : ZMod 2, (z = y + 1) ↔ ¬z = y := by
      revert y
      decide
    simp only [together, h3]
    split_ifs <;> simp
  rw [noise, ← hsum, ← hflip]
  ring

/-- So all or nothing: before one looks at the last feature in `K`, the outcome is as surprising as
a fair coin, and then not at all. -/
theorem leftover_together (K S : Finset F) :
    leftover (together K) (glance S) = if K ⊆ S then 0 else Real.log 2 := by
  have hL := together_law K
  split_ifs with h
  · refine le_antisymm ((leftover_le hL (glance S) (q := fun c y =>
      if ∑ i ∈ K, (c i).getD 0 = y then 1 else 0) (fun c y => by split_ifs <;> simp)
      (fun c => by simp) fun x y hxy => ?_).trans (le_of_eq ?_)) (leftover_nonneg hL _)
    all_goals
      have h1 : ∀ x : F → ZMod 2, ∑ i ∈ K, (glance S x i).getD 0 = ∑ i ∈ K, x i := fun x =>
        Finset.sum_congr rfl fun i hi => by simp [glance, h hi]
    · rw [h1]
      unfold together at hxy
      split_ifs at hxy ⊢
      · exact one_pos
      · exact absurd hxy (lt_irrefl 0)
    · refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
      rw [h1, together]
      split_ifs <;> simp
  · have h1 : ∀ x y, together K x y *
        Real.log (1 / expects (together K) (glance S) (glance S x) y) =
          together K x y * Real.log 2 := fun x y => by
      have h2 : expects (together K) (glance S) (glance S x) y = 1 / 2 := by
        have h3 : 0 < noise S (glance S x) y := by
          refine div_pos (Finset.sum_pos (fun x _ => by positivity) ⟨x, by simp⟩) two_pos
        rw [expects]
        simp only [shows_together h]
        have h4 : ∑ z : ZMod 2, noise S (glance S x) z = 2 * noise S (glance S x) y := by
          change ∑ _z : ZMod 2, noise S (glance S x) y = _
          simp
        rw [h4]
        field_simp
      rw [h2, one_div_one_div]
    rw [leftover]
    simp only [h1, ← Finset.sum_mul, hL.sum_one, one_mul]

/-- So such a truth has stairs only if one may look at as many features at once as it has, and one
step that is high enough takes one all the way. -/
theorem together_stairs {K : Finset F} {l : ℕ} {g δ : ℝ} (hg : 0 < g) (hg1 : g ≤ Real.log 2)
    (h0 : 0 ≤ δ) (h1 : δ < Real.log 2) : HasStairs (together K) l g δ ↔ K.card ≤ l := by
  constructor
  · intro h
    rcases K.eq_empty_or_nonempty with rfl | hK
    · simp
    rcases h ∅ with h2 | ⟨T, hT, h2⟩
    · rw [leftover_together, leftover_together, ite_eq_right (by simpa using hK.ne_empty),
        ite_eq_left (Finset.subset_univ K)] at h2
      linarith
    · rw [leftover_together, leftover_together, Finset.empty_union] at h2
      split_ifs at h2 with h3 h4 h4
      · linarith
      · exact (Finset.card_le_card h3).trans hT
      · have := Real.log_pos one_lt_two
        linarith
      · linarith
  · intro h S
    by_cases hS : K ⊆ S
    · left
      rw [leftover_together, leftover_together, ite_eq_left hS, ite_eq_left (Finset.subset_univ K)]
      linarith
    · right
      refine ⟨K, h, ?_⟩
      rw [leftover_together, leftover_together, ite_eq_right hS,
        ite_eq_left Finset.subset_union_right]
      linarith

end Parity

/-! ## §4. Before the first discovery -/

section Blank

variable {O J : Type*} [Fintype O] [Fintype J] [DecidableEq J]

private theorem sum_probability_one {r : Chances O} (h1 : ∀ t h, ∑ o, r t h o = 1) (T : ℕ) :
    ∑ h, probability r T h = 1 := by
  induction T with
  | zero => simp [probability]
  | succ T ih =>
    have h := sum_probability_succ r T fun _ => 1
    simp only [mul_one, h1, ih] at h
    exact h

/-- In one of the first `T` rounds somebody looked where `j` shows. -/
def Found (look : (t : ℕ) → (Fin t → O) → Finset J) (j : J) : (T : ℕ) → (Fin T → O) → Prop
  | 0, _ => False
  | T + 1, h => Found look j T (Fin.init h) ∨ j ∈ look T (Fin.init h)

omit [DecidableEq J] in
open Classical in
/-- **No Order Is Good for All**: one of the truths in `J` holds. In each round one looks somewhere,
depending in any way on all that one has seen, and `look` are the truths that would show there. As
long as the actual one does not, one sees only noise `q`. If each look covers at most `m` truths,
then the chances to find the actual truth within `T` rounds add up to at most `T * m` over `J`. -/
theorem no_good_order {q : Chances O} (hq0 : ∀ t h o, 0 ≤ q t h o) (hq1 : ∀ t h, ∑ o, q t h o = 1)
    {r : J → Chances O} (hr1 : ∀ j t h, ∑ o, r j t h o = 1)
    (look : (t : ℕ) → (Fin t → O) → Finset J)
    (hlook : ∀ j t h, j ∉ look t h → r j t h = q t h) {m : ℕ} (hm : ∀ t h, (look t h).card ≤ m)
    (T : ℕ) :
    ∑ j, ∑ h ∈ Finset.univ.filter (fun h : Fin T → O => Found look j T h),
      probability (r j) T h ≤ T * m := by
  classical
  have hQ : ∀ T h, 0 ≤ probability q T h := fun T => by
    induction T with
    | zero => exact fun _ => zero_le_one
    | succ T ih => exact fun h => mul_nonneg (ih _) (hq0 _ _ _)
  -- Until it is found, a truth cannot be told from noise.
  have hsame : ∀ j T (h : Fin T → O), ¬Found look j T h →
      probability (r j) T h = probability q T h := fun j T => by
    induction T with
    | zero => exact fun _ _ => rfl
    | succ T ih =>
      intro h hn
      rw [Found, not_or] at hn
      rw [probability, probability, ih _ hn.1, hlook j T _ hn.2]
  have hswap : ∀ j, ∑ h ∈ Finset.univ.filter (fun h : Fin T → O => Found look j T h),
      probability (r j) T h = ∑ h ∈ Finset.univ.filter (fun h : Fin T → O => Found look j T h),
        probability q T h := fun j => by
    have h1 := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun h : Fin T → O => Found look j T h) (probability (r j) T)
    have h2 := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun h : Fin T → O => Found look j T h) (probability q T)
    rw [sum_probability_one (hr1 j)] at h1
    rw [sum_probability_one hq1] at h2
    have h3 := Finset.sum_congr (rfl : Finset.univ.filter (fun h : Fin T → O =>
      ¬Found look j T h) = _) fun h hh => hsame j T h (Finset.mem_filter.mp hh).2
    linarith
  simp only [hswap]
  clear hswap
  have hcount : ∀ T (h : Fin T → O), (Finset.univ.filter fun j => Found look j T h).card ≤
      T * m := fun T => by
    induction T with
    | zero =>
      intro h
      have h1 : (Finset.univ.filter fun j => Found look j 0 h) = ∅ :=
        Finset.eq_empty_of_forall_notMem fun j hj => (Finset.mem_filter.mp hj).2
      rw [h1, Finset.card_empty]
      exact Nat.zero_le _
    | succ T ih =>
      intro h
      have h1 : (Finset.univ.filter fun j => Found look j (T + 1) h) ⊆
          (Finset.univ.filter fun j => Found look j T (Fin.init h)) ∪ look T (Fin.init h) := by
        intro j hj
        rcases (Finset.mem_filter.mp hj).2 with h2 | h2
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h2⟩)
        · exact Finset.mem_union_right _ h2
      refine (Finset.card_le_card h1).trans ((Finset.card_union_le _ _).trans ?_)
      rw [Nat.succ_mul]
      exact Nat.add_le_add (ih _) (hm _ _)
  calc _ = ∑ h : Fin T → O, (Finset.univ.filter fun j => Found look j T h).card *
        probability q T h := by
        simp only [Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ h : Fin T → O, (T * m : ℝ) * probability q T h := Finset.sum_le_sum fun h _ =>
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcount T h) (hQ T h)
    _ = _ := by rw [← Finset.mul_sum, sum_probability_one hq1, mul_one]

variable {F : Type*} [Fintype F] [DecidableEq F]

private theorem sum_noise (S : Finset F) :
    ∑ o : (F → Option (ZMod 2)) × ZMod 2, noise S o.1 o.2 = 1 := by
  rw [Fintype.sum_prod_type]
  have h1 : ∀ c : F → Option (ZMod 2), ∑ y, noise S c y =
      ∑ x : F → ZMod 2 with glance S x = c, (1 : ℝ) / Fintype.card (F → ZMod 2) := fun c => by
    change ∑ _y : ZMod 2, noise S c 0 = _
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, noise]
    push_cast
    ring
  simp only [h1]
  rw [Finset.sum_fiberwise Finset.univ (glance S) fun _ => (1 : ℝ) / Fintype.card (F → ZMod 2)]
  simp

private theorem sum_shows_together (K S : Finset F) :
    ∑ o : (F → Option (ZMod 2)) × ZMod 2, shows (together K) (glance S) o.1 o.2 = 1 := by
  rw [Fintype.sum_prod_type, Finset.sum_comm, ← (together_law K).sum_one,
    Finset.sum_comm (s := Finset.univ (α := F → ZMod 2))]
  exact Finset.sum_congr rfl fun y _ =>
    Finset.sum_fiberwise Finset.univ (glance S) fun x => together K x y

/-- The rule `σ` says at which features to look next, after all that one has seen. These are the
chances of what one sees next if the features in `K` decide the outcome together. -/
noncomputable def whatShows (σ : (t : ℕ) → (Fin t → (F → Option (ZMod 2)) × ZMod 2) → Finset F)
    (K : Finset F) : Chances ((F → Option (ZMod 2)) × ZMod 2) :=
  fun t h o => shows (together K) (glance (σ t h)) o.1 o.2

/-- The groups of `k` features at which one looks all at once in the next round. -/
def covered (σ : (t : ℕ) → (Fin t → (F → Option (ZMod 2)) × ZMod 2) → Finset F) (k t : ℕ)
    (h : Fin t → (F → Option (ZMod 2)) × ZMod 2) : Finset {K : Finset F // K.card = k} :=
  Finset.univ.filter fun K => K.1 ⊆ σ t h

open Classical in
/-- **Searching for What Is Hidden Together**: in each round one looks at up to `m` of `N` features,
chosen in any way by what one has seen. Some `k` features decide the outcome together. On average
over which ones they are, the chance to have looked at all of them at once within `T` rounds is at
most `T * (m choose k) / (N choose k)`. -/
theorem search_together (σ : (t : ℕ) → (Fin t → (F → Option (ZMod 2)) × ZMod 2) → Finset F)
    {m : ℕ} (hσ : ∀ t h, (σ t h).card ≤ m) (k T : ℕ) :
    (∑ K : {K : Finset F // K.card = k}, ∑ h ∈ Finset.univ.filter (Found (covered σ k) K T),
      probability (whatShows σ K.1) T h) / (Fintype.card F).choose k ≤
        T * (m.choose k : ℝ) / (Fintype.card F).choose k := by
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hq : ∀ S c y, 0 ≤ noise (F := F) S c y := fun S c y =>
    div_nonneg (Finset.sum_nonneg fun _ _ => by positivity) zero_le_two
  have hsame : ∀ (K : {K : Finset F // K.card = k}) t h, K ∉ covered σ k t h →
      whatShows σ K.1 t h = fun o => noise (σ t h) o.1 o.2 := fun K t h hK => funext fun o =>
    shows_together (fun h1 => hK (Finset.mem_filter.mpr ⟨Finset.mem_univ K, h1⟩)) _ _
  have hcard : ∀ t h, (covered σ k t h).card ≤ m.choose k := fun t h => by
    refine le_trans ?_ (Nat.choose_le_choose k (hσ t h))
    rw [← Finset.card_powersetCard]
    exact Finset.card_le_card_of_injOn Subtype.val (fun K hK => Finset.mem_coe.mpr
      (Finset.mem_powersetCard.mpr ⟨(Finset.mem_filter.mp (Finset.mem_coe.mp hK)).2, K.2⟩))
      Subtype.val_injective.injOn
  exact no_good_order (r := fun K : {K : Finset F // K.card = k} => whatShows σ K.1)
    (fun t h o => hq (σ t h) o.1 o.2) (fun t h => sum_noise _)
    (fun K t h => sum_shows_together K.1 _) (covered σ k) hsame hcard T

end Blank

/-! ## §5. Conditions come second -/

section Condition

variable {X Z Y : Type*} [Fintype X] [Fintype Z] [DecidableEq Z] [Fintype Y]

/-- The idea `e` says what to expect in the situation `x`. It is right only under the condition
`z ∈ W`. Otherwise the outcome has the same chances `u` in every situation. -/
noncomputable def underCondition (μ : X → ℝ) (ν : Z → ℝ) (W : Finset Z) (e : X → Y → ℝ)
    (u : Y → ℝ) (s : X × Z) (y : Y) : ℝ := μ s.1 * ν s.2 * if s.2 ∈ W then e s.1 y else u y

/-- **A Condition Is Invisible without the Idea It Belongs to**: if `u` is what the idea says on
average, so that the condition does not change what happens on average, then whoever looks only at
the condition is exactly as surprised as somebody who looks at nothing. -/
theorem condition_hidden {μ : X → ℝ} {ν : Z → ℝ} (W : Finset Z) {e : X → Y → ℝ} {u : Y → ℝ}
    (hμ : ∑ x, μ x = 1) (hν : ∑ z, ν z = 1) (hu : ∀ y, u y = ∑ x, μ x * e x y)
    (hu1 : ∑ y, u y = 1) :
    leftover (underCondition μ ν W e u) Prod.snd =
      leftover (underCondition μ ν W e u) fun _ => () := by
  have h1 : ∀ z y, shows (underCondition μ ν W e u) Prod.snd z y = ν z * u y := fun z y => by
    rw [shows, Finset.sum_filter, Fintype.sum_prod_type]
    have h2 : ∀ x, ∑ z', (if z' = z then underCondition μ ν W e u (x, z') y else 0) =
        μ x * ν z * if z ∈ W then e x y else u y := fun x => by
      rw [Finset.sum_ite_eq' Finset.univ z, ite_eq_left (Finset.mem_univ z)]
      rfl
    simp only [h2]
    split_ifs
    · rw [hu, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    · rw [← Finset.sum_mul, ← Finset.sum_mul, hμ, one_mul]
  have h3 : ∀ y, shows (underCondition μ ν W e u) (fun _ => ()) () y = u y := fun y => by
    have h4 : shows (underCondition μ ν W e u) (fun _ => ()) () y =
        ∑ z, shows (underCondition μ ν W e u) Prod.snd z y := by
      simp only [shows, Finset.filter_true]
      exact (Finset.sum_fiberwise _ _ _).symm
    rw [h4]
    simp only [h1]
    rw [← Finset.sum_mul, hν, one_mul]
  rw [leftover_eq, leftover_eq]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Finset.univ_unique, Finset.sum_singleton, expects, h1]
  simp only [PUnit.default_eq_unit, h3, ← Finset.mul_sum, hu1, mul_one, div_one]
  have h5 : ∀ z, ν z * u y * Real.log (1 / (ν z * u y / ν z)) = ν z * (u y * Real.log (1 / u y)) :=
    fun z => by
      by_cases hz : ν z = 0
      · simp [hz]
      · rw [mul_div_cancel_left₀ _ hz, mul_assoc]
  simp only [h5, ← Finset.sum_mul, hν, one_mul]

/-- The smallest example: the idea names the outcome, and half of the time it is right for sure and
otherwise the outcome is a fair coin. -/
noncomputable def halfTheTime : Bool × Bool → Bool → ℝ :=
  underCondition (fun _ => 1 / 2) (fun _ => 1 / 2) {true} (fun x y => if x = y then 1 else 0)
    fun _ => 1 / 2

/-- **Conditions Come Second**: the condition alone shows nothing. The idea alone shows something,
and after it has been found, the condition shows something, too. -/
theorem conditions_come_second :
    leftover halfTheTime Prod.snd = leftover halfTheTime (fun _ => ()) ∧
    leftover halfTheTime Prod.fst < leftover halfTheTime (fun _ => ()) ∧
    leftover halfTheTime id < leftover halfTheTime Prod.fst := by
  have h0 : leftover halfTheTime (fun _ => ()) = Real.log 2 := by
    rw [leftover_eq]
    simp [expects, shows, halfTheTime, underCondition, Fintype.sum_prod_type]
    norm_num
    ring
  have h1 : leftover halfTheTime Prod.fst = 2 * Real.log 2 - 3 / 4 * Real.log 3 := by
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    have h43 : Real.log (4 / 3) = 2 * Real.log 2 - Real.log 3 := by
      rw [Real.log_div (by norm_num) (by norm_num), h4]
    rw [leftover_eq]
    simp [expects, shows, halfTheTime, underCondition, Fintype.sum_prod_type, Finset.sum_filter]
    norm_num [h4, h43]
    ring
  have h2 : leftover halfTheTime id = 1 / 2 * Real.log 2 := by
    rw [leftover_eq]
    simp [expects, shows, halfTheTime, underCondition, Fintype.sum_prod_type, Finset.sum_filter]
    norm_num
    ring
  refine ⟨condition_hidden _ (by simp) (by simp) (fun y => by cases y <;> simp) (by simp), ?_, ?_⟩
  · rw [h0, h1]
    have h3 : Real.log ((2 : ℝ) ^ 4) < Real.log ((3 : ℝ) ^ 3) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    rw [Real.log_pow, Real.log_pow] at h3
    push_cast at h3
    linarith
  · rw [h1, h2]
    have h3 : Real.log 3 < Real.log ((2 : ℝ) ^ 2) := Real.log_lt_log (by norm_num) (by norm_num)
    rw [Real.log_pow] at h3
    push_cast at h3
    linarith

end Condition

end Rati.Market

/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Bargaining.Geometric

/-!
# Which results were about money?

The questions of `Splitting`, `History` and `Gladness`, when nobody can pay anybody.

* `temptation`: wanting something else can still win everything the other would put up with.
* `temptations_at_most_whole`: but as parts of what each could hope for, the two temptations now add
  up to *at most* one. With money they add up to exactly one (`money_is_worst`). A geometric rule
  keeps each below one minus the weight (`geometric_temptation`).
* `split_pays_without_payments`: if the parts of a split party may each refuse, some split pays, and
  no memory helps. With money, one part could be paid by the other.
-/

namespace Rati.Bargaining.NoPayments

open Finset

/-! ### Changing what one wants -/

/-- A rule for two people who choose from `X` and stay at `start` if either refuses. They may want
anything. The choice is never worse than `start` for either, and nothing else is at least as good for
both and better for one. -/
structure Rule (X : Type*) where
  start : X
  choose : (X → ℝ) → (X → ℝ) → X
  safe₁ : ∀ a b : X → ℝ, a start ≤ a (choose a b)
  safe₂ : ∀ a b : X → ℝ, b start ≤ b (choose a b)
  best : ∀ (a b : X → ℝ) (x : X), a (choose a b) ≤ a x → b (choose a b) ≤ b x →
    a x = a (choose a b) ∧ b x = b (choose a b)

/-- **The temptation.** Let `m` be the most the first person could have if the other only had to be
no worse off than at the start. By coming to want something else, or claiming to, the first can gain
exactly what is missing to `m`, judged by their first wants. This holds for every rule. -/
theorem temptation {X : Type*} (R : Rule X) (a b : X → ℝ) {m : ℝ}
    (hm : IsGreatest (a '' {x | b R.start ≤ b x}) m) :
    IsGreatest {g | ∃ a', g = a (R.choose a' b) - a (R.choose a b)} (m - a (R.choose a b)) := by
  classical
  obtain ⟨⟨x, hx, rfl⟩, hmax⟩ := hm
  refine ⟨⟨fun y => if y = x then 1 else if y = R.start then 0 else -1, ?_⟩, ?_⟩
  · set a' : X → ℝ := fun y => if y = x then 1 else if y = R.start then 0 else -1 with ha'
    have hv : ∀ y, a' y = if y = x then 1 else if y = R.start then 0 else -1 := fun _ => rfl
    have hc : R.choose a' b = x := by
      by_contra hne
      have h1 := R.safe₁ a' b
      have hs : R.choose a' b = R.start := by
        by_contra hs
        have h2 : a' (R.choose a' b) = -1 := by
          rw [hv, ite_eq_right hne, ite_eq_right hs]
        have h3 : 0 ≤ a' R.start := by
          simp only [ha']; split_ifs <;> norm_num
        linarith
      have h4 : a' (R.choose a' b) = 0 := by
        rw [hv, ite_eq_right hne, ite_eq_left hs]
      have h5 : a' x = 1 := by simp [ha']
      have := (R.best a' b x (by rw [h4, h5]; norm_num) (by rw [hs]; exact hx)).1
      rw [h4, h5] at this
      norm_num at this
    rw [hc]
  · rintro g ⟨a', rfl⟩
    linarith [hmax ⟨_, R.safe₂ a' b, rfl⟩]

/-- **Without money, less to fight over.** `D` holds what the two can have, counted from the start.
The first could hope for `A`, the second for `B`, each without leaving the other below the start. If
mixtures are possible and `(x, y)` cannot be improved for both, then what is missing to `A` and to
`B`, as parts of `A` and `B`, adds up to at most one. -/
theorem temptations_at_most_whole {D : Set (ℝ × ℝ)} (hD : Convex ℝ D) {A B a₀ b₀ x y : ℝ}
    (hA : 0 < A) (hB : 0 < B) (h1 : (A, b₀) ∈ D) (h2 : (a₀, B) ∈ D) (ha : 0 ≤ a₀) (hb : 0 ≤ b₀)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hbest : ∀ p ∈ D, p.1 ≤ x ∨ p.2 ≤ y) :
    (A - x) / A + (B - y) / B ≤ 1 := by
  have e1 : (A - x) / A = 1 - x / A := by field_simp
  have e2 : (B - y) / B = 1 - y / B := by field_simp
  rw [e1, e2]
  by_contra h
  push Not at h
  have hx' : 0 ≤ x / A := by positivity
  have hy' : 0 ≤ y / B := by positivity
  set l := (x / A + (1 - y / B)) / 2 with hl
  have l1 : x / A < l := by linarith
  have l2 : y / B < 1 - l := by linarith
  have := hbest _ (hD h1 h2 (a := l) (b := 1 - l) (by linarith) (by linarith) (by ring))
  rw [div_lt_iff₀ hA] at l1
  rw [div_lt_iff₀ hB] at l2
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at this
  rcases this with h | h
  · nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - l) ha]
  · nlinarith [mul_nonneg (by linarith : 0 ≤ l) hb]

/-- With money to divide, the two parts always add up to exactly one, which is the worst case. -/
theorem money_is_worst {T x y : ℝ} (hT : 0 < T) (h : x + y = T) :
    (T - x) / T + (T - y) / T = 1 := by
  field_simp
  linarith

/-- **A geometric rule limits every temptation**, for any number of people. If somebody could hope
for `v i`, what is missing to it is at most the part `1 - w i` of it. -/
theorem geometric_temptation {ι : Type*} [Fintype ι] {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    {F : Set (ι → ℝ)} (h0 : ∀ v ∈ F, ∀ i, 0 ≤ v i) {u v : ι → ℝ} (hu : Geometric.Balanced w F u)
    (hv : v ∈ F) (i : ι) : v i - u i ≤ (1 - w i) * v i := by
  obtain ⟨j, hj, h⟩ := Geometric.no_team_objects hw h0 hu (singleton_nonempty i) hv
  obtain rfl := mem_singleton.mp hj
  rw [sum_singleton] at h
  linarith

/-! ### Splitting up -/

/-- Two projects may be started, or nothing. A plan gives the chance of each. -/
def Plan (p : ℝ × ℝ) : Prop := 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1

/-- What a plan is worth to somebody who gets `u.1` from the first project and `u.2` from the
second, and `0` from neither. -/
def worth (u p : ℝ × ℝ) : ℝ := u.1 * p.1 + u.2 * p.2

/-- Nobody would rather refuse, and nothing is at least as good for all and better for some. -/
def Acceptable {ι : Type} (wants : ι → ℝ × ℝ) (p : ℝ × ℝ) : Prop :=
  Plan p ∧ (∀ i, 0 ≤ worth (wants i) p) ∧
    ∀ q, Plan q → (∀ i, worth (wants i) p ≤ worth (wants i) q) →
      ∀ i, worth (wants i) q = worth (wants i) p

/-- The first party prefers the second project, the other the first. -/
def together : Fin 2 → ℝ × ℝ := ![(1, 2), (2, 1)]

/-- The first party has split into two, one of whom is harmed by the first project. -/
noncomputable def firstSplit : Fin 3 → ℝ × ℝ := ![(-1, 1 / 3), (2, 5 / 3), (2, 1)]

/-- The second party has split into two, one of whom is harmed by the second project. -/
noncomputable def secondSplit : Fin 3 → ℝ × ℝ := ![(1, 2), (1 / 3, -1), (5 / 3, 2)]

/-- **Without payments some split pays, and no memory helps.** Whatever acceptable plans are chosen
in the three situations, one of the two parties gains at least `1/4` in all by splitting, if its
parts may each refuse. The plans may depend on anything, so also on the past. -/
theorem split_pays_without_payments {p p₁ p₂ : ℝ × ℝ} (h : Acceptable together p)
    (h₁ : Acceptable firstSplit p₁) (h₂ : Acceptable secondSplit p₂) :
    worth (1, 2) p + 1 / 4 ≤ worth (-1, 1 / 3) p₁ + worth (2, 5 / 3) p₁ ∨
      worth (2, 1) p + 1 / 4 ≤ worth (1 / 3, -1) p₂ + worth (5 / 3, 2) p₂ := by
  obtain ⟨⟨a0, a1, a2⟩, -, -⟩ := h
  obtain ⟨⟨b0, b1, b2⟩, b3, b4⟩ := h₁
  obtain ⟨⟨c0, c1, c2⟩, c3, c4⟩ := h₂
  have hb := b4 (p₁.1, 1 - p₁.1) ⟨b0, by dsimp only; linarith, by dsimp only; linarith⟩
    (fun i => by fin_cases i <;> simp [firstSplit, worth] <;> linarith) 2
  have hc := c4 (1 - p₂.2, p₂.2) ⟨by dsimp only; linarith, c1, by dsimp only; linarith⟩
    (fun i => by fin_cases i <;> simp [secondSplit, worth] <;> linarith) 0
  have b := b3 0
  have c := c3 1
  simp [firstSplit, secondSplit, worth] at b c hb hc ⊢
  rcases le_total p.2 p.1 with h | h
  · left; linarith
  · right; linarith

/-- Acceptable plans exist in all three situations. -/
theorem acceptable_exists : Acceptable together (1 / 2, 1 / 2) ∧ Acceptable firstSplit (0, 1) ∧
    Acceptable secondSplit (1, 0) := by
  refine ⟨⟨by norm_num [Plan], fun i => by fin_cases i <;> norm_num [together, worth], ?_⟩,
    ⟨by norm_num [Plan], fun i => by fin_cases i <;> norm_num [firstSplit, worth], ?_⟩,
    ⟨by norm_num [Plan], fun i => by fin_cases i <;> norm_num [secondSplit, worth], ?_⟩⟩
  · rintro ⟨q₁, q₂⟩ ⟨h0, h1, h2⟩ h i
    have e0 := h 0
    have e1 := h 1
    simp [together, worth] at e0 e1 h0 h1 h2
    fin_cases i <;> simp [together, worth] <;> linarith
  · rintro ⟨q₁, q₂⟩ ⟨h0, h1, h2⟩ h i
    have e0 := h 0
    simp [firstSplit, worth] at e0 h0 h1 h2
    obtain rfl : q₁ = 0 := by linarith
    obtain rfl : q₂ = 1 := by linarith
    rfl
  · rintro ⟨q₁, q₂⟩ ⟨h0, h1, h2⟩ h i
    have e1 := h 1
    simp [secondSplit, worth] at e1 h0 h1 h2
    obtain rfl : q₂ = 0 := by linarith
    obtain rfl : q₁ = 1 := by linarith
    rfl

/-- **A hair of dislike is a full veto.** If somebody who may refuse is harmed by the first project,
however little, and gets nothing from the second, the first is never chosen. -/
theorem hair_veto {ι : Type} {wants : ι → ℝ × ℝ} {p : ℝ × ℝ} (h : Acceptable wants p) {i : ι}
    {e : ℝ} (he : 0 < e) (hi : wants i = (-e, 0)) : p.1 = 0 := by
  have := h.2.1 i
  simp only [hi, worth] at this
  nlinarith [h.1.1]

/-- **A split can make somebody to be harmed.** Any party, even one that gains from both projects,
can be cut in two so that one half would refuse every plan that uses the first project. -/
theorem cut_refuses (u : ℝ × ℝ) : ∃ h h' : ℝ × ℝ, h + h' = u ∧ ∀ p, 0 < p.1 → worth h p < 0 :=
  ⟨(-1, 0), u - (-1, 0), by abel, fun p hp => by simp only [worth]; linarith⟩

end Rati.Bargaining.NoPayments

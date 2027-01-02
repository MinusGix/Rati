/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Market.WhatRecordsShow

/-!
# Worlds That Change

`WhatRecordsShow.lean` finds out how much a record can show about who knows the world: as much as
blends of the possible worlds differ from all possible worlds. If one unknown law holds for ever,
this tends to everything. If the chances may depend on the past in any way, it is nothing. This file
is about what lies between: worlds whose law changes.

One might think that change hides ignorance. It does not. What hides ignorance is **response**.
Somebody who does not know the world has beliefs, and these move with what happens. So a belief that
learns looks exactly like a world whose chances respond to the past.

* **`exists_learner`**: every blend of worlds is itself a world, in which the chances are always
  what one believes after the past.
* **`responding_shows_nothing`**: so if the chances may respond to the past in any way within a set
  of laws that contains its blends, then no record shows anything.
* **`not_responding_shows`**: if the law may change in *any* way from round to round, but does not
  respond to what happened, then a record shows everything in the end.
* **`nothing_or_everything`**: there is no third case for worlds that can start afresh at any time.
  Either no record shows anything, however long it is, or everything shows in the end.
* **`responding_iff`**: for chances that respond freely within a closed set of laws it is nothing,
  if the set contains its blends, and everything in the end, if it does not.
* **`blocks_show`** is the reason. Where a blend differs from all worlds a little, one can repeat
  this as often as one likes, and small differences multiply.

## What was known

That what two laws have in common is multiplied over rounds, when measured by square roots as
`alike` does, also for sets of laws and their blends, is an old tool of Le Cam and Birgé. That a
blend is a world whose chances are the beliefs is how Bayesian learning works. Families of worlds
which one may leave for each other at any time are known as *rectangular* or *fork-convex* (Epstein
and Schneider, Ramdas, Ruf, Larsson and Koolen), if they contain their blends. For records without
an end Pomatto (*Testable forecasts*, 2021) shows that worlds in which the past matters less and
less can be tested, which nearly contains `not_responding_shows`. We have not seen the alternative
of `nothing_or_everything` stated.
-/

namespace Rati.Market

open scoped BigOperators
open Convexity Set

/-! ## §1. Worlds in time -/

section Time

variable {O : Type*}

/-- A world gives the chances of the next outcome after every past. The latest outcome comes
first. -/
abbrev World (O : Type*) := List O → StdSimplex ℝ O

/-- The chance that the world `W` gives to a whole past. -/
noncomputable def chance (W : World O) : List O → ℝ
  | [] => 1
  | o :: h => chance W h * (W h).weights o

/-- What is left of a world after the past `h`. -/
def remains (W : World O) (h : List O) : World O := fun g => W (g ++ h)

/-- The world that is `R` for `n` rounds, and then starts as `V`. -/
def glue (n : ℕ) (R V : World O) : World O := fun h =>
  if h.length < n then R h else V (h.take (h.length - n))

theorem chance_nonneg (W : World O) : ∀ h, 0 ≤ chance W h
  | [] => zero_le_one
  | o :: h => mul_nonneg (chance_nonneg W h) ((W h).weights_nonneg o)

theorem chance_append (W : World O) (h : List O) :
    ∀ g, chance W (g ++ h) = chance W h * chance (remains W h) g
  | [] => (mul_one _).symm
  | o :: g => by rw [List.cons_append, chance, chance, chance_append W h g, mul_assoc]; rfl

theorem chance_congr {W V : World O} {n : ℕ} (hWV : ∀ h, h.length < n → W h = V h) :
    ∀ h, h.length ≤ n → chance W h = chance V h
  | [], _ => rfl
  | o :: h, hn => by
    simp only [List.length_cons] at hn
    rw [chance, chance, chance_congr hWV h (by omega), hWV h (by omega)]

theorem glue_of_lt {n : ℕ} (R V : World O) {h : List O} (hn : h.length < n) :
    glue n R V h = R h := ite_eq_left hn

theorem remains_glue {n : ℕ} (R V : World O) {h : List O} (hn : h.length = n) :
    remains (glue n R V) h = V := funext fun g => by
  have h1 : ¬ (g ++ h).length < n := by rw [List.length_append]; omega
  rw [remains, glue, ite_eq_right h1, List.length_append, hn, Nat.add_sub_cancel, List.take_left]

theorem chance_glue {n : ℕ} (R V : World O) {h : List O} (hn : h.length = n) (g : List O) :
    chance (glue n R V) (g ++ h) = chance R h * chance V g := by
  rw [chance_append, remains_glue R V hn,
    chance_congr (fun h' hh => glue_of_lt R V hh) h hn.le]

variable [Fintype O]

/-- The sum over everything that can happen in `n` rounds. -/
noncomputable def overall : ℕ → (List O → ℝ) → ℝ
  | 0, f => f []
  | n + 1, f => overall n fun h => ∑ o, f (o :: h)

theorem overall_mono : ∀ {n : ℕ} {f g : List O → ℝ}, (∀ h, h.length = n → f h ≤ g h) →
    overall n f ≤ overall n g
  | 0, _, _, h => h [] rfl
  | n + 1, _, _, h => overall_mono (n := n) fun h' hn =>
      Finset.sum_le_sum fun o _ => h (o :: h') (by rw [List.length_cons, hn])

theorem overall_congr {n : ℕ} {f g : List O → ℝ} (h : ∀ h, h.length = n → f h = g h) :
    overall n f = overall n g :=
  (overall_mono fun h' hn => (h h' hn).le).antisymm (overall_mono fun h' hn => (h h' hn).ge)

theorem overall_add : ∀ (n : ℕ) (f g : List O → ℝ),
    overall n (fun h => f h + g h) = overall n f + overall n g
  | 0, _, _ => rfl
  | n + 1, f, g => by simp only [overall, Finset.sum_add_distrib, overall_add n]

theorem overall_mul_left : ∀ (n : ℕ) (c : ℝ) (f : List O → ℝ),
    overall n (fun h => c * f h) = c * overall n f
  | 0, _, _ => rfl
  | n + 1, c, f => by simp only [overall, ← Finset.mul_sum, overall_mul_left n]

theorem overall_mul_right (n : ℕ) (f : List O → ℝ) (c : ℝ) :
    overall n (fun h => f h * c) = overall n f * c := by
  simp only [mul_comm _ c, overall_mul_left]

theorem overall_nonneg {n : ℕ} {f : List O → ℝ} (h : ∀ h, h.length = n → 0 ≤ f h) :
    0 ≤ overall n f := by
  have h1 := overall_mono (n := n) (f := fun _ => 0 * (0 : ℝ)) (g := f) fun h' hn => by
    rw [zero_mul]; exact h h' hn
  rwa [overall_mul_left, zero_mul] at h1

/-- First come `n` rounds and then `k` more. -/
theorem overall_append (n : ℕ) : ∀ (k : ℕ) (f : List O → ℝ),
    overall (n + k) f = overall n fun h => overall k fun g => f (g ++ h)
  | 0, _ => rfl
  | k + 1, f => by
    rw [← Nat.add_assoc, overall, overall_append n k]
    rfl

theorem overall_expected {X : Type*} (m : StdSimplex ℝ X) : ∀ (n : ℕ) (f : X → List O → ℝ),
    overall n (fun h => expected m fun x => f x h) = expected m fun x => overall n (f x)
  | 0, _ => rfl
  | n + 1, f => by
    simp only [overall, ← expected_sum]
    exact overall_expected m n fun x h => ∑ o, f x (o :: h)

theorem overall_chance (W : World O) : ∀ n, overall n (chance W) = 1
  | 0 => rfl
  | n + 1 => by
    simp only [overall, chance, ← Finset.mul_sum, StdSimplex.total_of_fintype, mul_one,
      overall_chance W n]

/-- Nothing is lost if one looks at a sum over whole pasts. -/
theorem sum_vector : ∀ (n : ℕ) (f : List O → ℝ), ∑ v : List.Vector O n, f v.1 = overall n f
  | 0, f => by
    rw [Fintype.sum_eq_single List.Vector.nil fun v hv => (hv (Subsingleton.elim _ _)).elim]
    rfl
  | n + 1, f => by
    let e : O × List.Vector O n ≃ List.Vector O (n + 1) :=
      { toFun := fun x => List.Vector.cons x.1 x.2
        invFun := fun v => (v.head, v.tail)
        left_inv := fun x => by simp
        right_inv := fun v => by simp }
    rw [← e.sum_comp, Fintype.sum_prod_type_right, overall, ← sum_vector n]
    exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun o _ => by
      simp only [e, Equiv.coe_fn_mk, List.Vector.cons_val]

/-- If only the pasts in `s` count, the sum is a sum over `s`. -/
theorem overall_eq_sum (n : ℕ) (f : List O → ℝ) (s : Finset (List O))
    (hs : ∀ h ∈ s, h.length = n) (hf : ∀ h, h.length = n → h ∉ s → f h = 0) :
    overall n f = ∑ h ∈ s, f h := by
  classical
  rw [← sum_vector, ← Finset.sum_subset (Finset.subset_univ
    (Finset.univ.filter fun v : List.Vector O n => v.1 ∈ s)) fun v _ hv => hf v.1 v.2 (by
      simpa using hv)]
  refine Finset.sum_bij (fun v _ => v.1) (fun v hv => (Finset.mem_filter.mp hv).2)
    (fun v _ w _ h => Subtype.ext h)
    (fun h hh => ⟨⟨h, hs h hh⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩, rfl⟩)
    fun v _ => rfl

/-- The chances that a world gives to what happens in `n` rounds. -/
noncomputable def run (W : World O) (n : ℕ) : StdSimplex ℝ (List.Vector O n) where
  weights := Finsupp.equivFunOnFinite.symm fun v => chance W v.1
  nonneg v := chance_nonneg W v.1
  total := by
    rw [Finsupp.sum_fintype _ _ fun _ => rfl]
    exact (sum_vector n (chance W)).trans (overall_chance W n)

theorem run_apply (W : World O) (n : ℕ) (v : List.Vector O n) :
    (run W n).weights v = chance W v.1 := rfl

end Time

/-! ## §2. A belief that learns is a world that responds -/

section Learning

variable {X : Type*}

theorem expected_map {Y : Type*} (g : X → Y) (m : StdSimplex ℝ X) (v : Y → ℝ) :
    expected (m.map g) v = expected m fun x => v (g x) := by
  rw [expected, expected, StdSimplex.map]
  exact Finsupp.sum_mapDomain_index (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _

/-- Something that is never negative and zero on average is zero wherever it counts. -/
theorem expected_mul_eq_zero (m : StdSimplex ℝ X) {c : X → ℝ} (hc : ∀ x, 0 ≤ c x)
    (h0 : expected m c = 0) (v : X → ℝ) : expected m (fun x => c x * v x) = 0 := by
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun x _ =>
    mul_nonneg (m.weights_nonneg x) (hc x)).mp h0
  exact Finset.sum_eq_zero fun x hx => by
    change m.weights x * (c x * v x) = 0
    rw [← mul_assoc, h1 x hx, zero_mul]

/-- What was thought likely with the chances `m` is weighed by how well it did. -/
theorem exists_reweigh (m : StdSimplex ℝ X) {c : X → ℝ} (hc : ∀ x, 0 ≤ c x) :
    ∃ π : StdSimplex ℝ X, ∀ v, expected m c * expected π v = expected m fun x => c x * v x := by
  classical
  by_cases h0 : expected m c = 0
  · exact ⟨m, fun v => by rw [h0, zero_mul, expected_mul_eq_zero m hc h0]⟩
  have hpos : 0 < expected m c := (le_expected m hc).lt_of_ne' h0
  have hsupp : ∀ x, m.weights x * c x / expected m c ≠ 0 → x ∈ m.weights.support := fun x h => by
    rw [Finsupp.mem_support_iff]
    rintro h1
    simp [h1] at h
  refine ⟨⟨Finsupp.onFinset m.weights.support (fun x => m.weights x * c x / expected m c) hsupp,
    fun x => div_nonneg (mul_nonneg (m.weights_nonneg x) (hc x)) hpos.le, ?_⟩, fun v => ?_⟩
  · rw [Finsupp.onFinset_sum _ fun _ => rfl, ← Finset.sum_div]
    exact div_self h0
  · change expected m c * (Finsupp.onFinset m.weights.support _ hsupp).sum (fun x a => a * v x) =
      ∑ x ∈ m.weights.support, m.weights x * (c x * v x)
    rw [Finsupp.onFinset_sum _ fun _ => zero_mul _, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    field_simp

variable {O Θ : Type*} [Fintype O]

/-- The chance of a past for somebody who thinks that the world was drawn with the chances `m`. -/
noncomputable def believed (w : Θ → World O) (m : StdSimplex ℝ Θ) (h : List O) : ℝ :=
  expected m fun θ => chance (w θ) h

omit [Fintype O] in
theorem believed_nonneg (w : Θ → World O) (m : StdSimplex ℝ Θ) (h : List O) : 0 ≤ believed w m h :=
  le_expected m fun θ => chance_nonneg (w θ) h

/-- What one thinks of the worlds after the past `h`, by Bayes' rule. -/
noncomputable def updated (w : Θ → World O) (m : StdSimplex ℝ Θ) (h : List O) : StdSimplex ℝ Θ :=
  (exists_reweigh m fun θ => chance_nonneg (w θ) h).choose

omit [Fintype O] in
theorem expected_updated (w : Θ → World O) (m : StdSimplex ℝ Θ) (h : List O) (v : Θ → ℝ) :
    believed w m h * expected (updated w m h) v = expected m fun θ => chance (w θ) h * v θ :=
  (exists_reweigh m fun θ => chance_nonneg (w θ) h).choose_spec v

/-- The world in which the chances are always what one believes after the past. -/
noncomputable def learner (w : Θ → World O) (m : StdSimplex ℝ Θ) : World O := fun h =>
  blend (fun θ => w θ h) (updated w m h)

theorem chance_learner (w : Θ → World O) (m : StdSimplex ℝ Θ) :
    ∀ h, chance (learner w m) h = believed w m h
  | [] => (expected_const m 1).symm
  | o :: h => by
    rw [chance, chance_learner w m h, learner, blend_apply, expected_updated]
    rfl

theorem run_learner (w : Θ → World O) (m : StdSimplex ℝ Θ) (n : ℕ) :
    run (learner w m) n = blend (fun θ => run (w θ) n) m :=
  StdSimplex.ext (Finsupp.ext fun v => chance_learner w m v.1)

/-- **Learning Looks Like Responding**: if the world is drawn by lot, then what happens is the same
as in a single world, in which the chances are always what one believes after the past: some blend
of the chances in the worlds. -/
theorem exists_learner (w : Θ → World O) (m : StdSimplex ℝ Θ) :
    ∃ B : World O, (∀ n, run B n = blend (fun θ => run (w θ) n) m) ∧
      ∀ h, ∃ π : StdSimplex ℝ Θ, B h = blend (fun θ => w θ h) π :=
  ⟨learner w m, run_learner w m, fun _ => ⟨_, rfl⟩⟩

end Learning

/-! ## §3. The margin as a number -/

section Number

variable {Ω Θ : Type*} [Fintype Ω]

/-- What a record can show: the largest distance from a blend of worlds to the nearest world. By
`margin_is_exact` it is the largest margin of a fair test. -/
noncomputable def margin (law : Θ → StdSimplex ℝ Ω) : ℝ :=
  ⨆ m : StdSimplex ℝ Θ, ⨅ θ, apart (blend law m) (law θ)

theorem apart_le_one (P Q : StdSimplex ℝ Ω) : apart P Q ≤ 1 := by
  have h1 : 0 ≤ common P Q :=
    Finset.sum_nonneg fun ω _ => le_min (P.weights_nonneg ω) (Q.weights_nonneg ω)
  linarith [apart_add_common P Q]

theorem apart_self (P : StdSimplex ℝ Ω) : apart P P = 0 := by simp [apart]

theorem bddBelow_apart (P : StdSimplex ℝ Ω) (law : Θ → StdSimplex ℝ Ω) :
    BddBelow (range fun θ => apart P (law θ)) :=
  ⟨0, by rintro _ ⟨θ, rfl⟩; exact apart_nonneg _ _⟩

theorem iInf_apart_le_one [Nonempty Θ] (P : StdSimplex ℝ Ω) (law : Θ → StdSimplex ℝ Ω) :
    ⨅ θ, apart P (law θ) ≤ 1 :=
  (ciInf_le (bddBelow_apart P law) (Classical.arbitrary Θ)).trans (apart_le_one _ _)

theorem bddAbove_margin [Nonempty Θ] (law : Θ → StdSimplex ℝ Ω) :
    BddAbove (range fun m : StdSimplex ℝ Θ => ⨅ θ, apart (blend law m) (law θ)) :=
  ⟨1, by rintro _ ⟨m, rfl⟩; exact iInf_apart_le_one _ _⟩

theorem le_margin [Nonempty Θ] {law : Θ → StdSimplex ℝ Ω} {d : ℝ} (m : StdSimplex ℝ Θ)
    (hd : ∀ θ, d ≤ apart (blend law m) (law θ)) : d ≤ margin law :=
  (le_ciInf hd).trans (le_ciSup (bddAbove_margin law) m)

theorem margin_le [Nonempty Θ] {law : Θ → StdSimplex ℝ Ω} {d : ℝ}
    (hd : ∀ m : StdSimplex ℝ Θ, ∃ θ, apart (blend law m) (law θ) ≤ d) : margin law ≤ d :=
  ciSup_le fun m => (hd m).elim fun θ hθ => (ciInf_le (bddBelow_apart _ _) θ).trans hθ

theorem margin_nonneg [Nonempty Θ] (law : Θ → StdSimplex ℝ Ω) : 0 ≤ margin law :=
  le_margin (.single (Classical.arbitrary Θ)) fun _ => apart_nonneg _ _

theorem margin_le_one [Nonempty Θ] (law : Θ → StdSimplex ℝ Ω) : margin law ≤ 1 :=
  ciSup_le fun _ => iInf_apart_le_one _ _

theorem exists_far [Nonempty Θ] {law : Θ → StdSimplex ℝ Ω} {d : ℝ} (hd : d < margin law) :
    ∃ m : StdSimplex ℝ Θ, ∀ θ, d ≤ apart (blend law m) (law θ) := by
  obtain ⟨m, hm⟩ := exists_lt_of_lt_ciSup hd
  exact ⟨m, fun θ => hm.le.trans (ciInf_le (bddBelow_apart _ _) θ)⟩

/-- **The Margin Is Exact**: on every fair test, somebody who does not know the world can keep their
average loss down to the margin in every world. And some fair test takes the margin from everybody
who does not know the world. Both are up to any `ε`. -/
theorem margin_is_exact [Nonempty Θ] (law : Θ → StdSimplex ℝ Ω) {ε : ℝ} (hε : 0 < ε) :
    (∀ f, FairTest law f → ∃ μ : StdSimplex ℝ Θ, ∀ θ,
        expected (law θ) (fun ω => expected μ fun θ' => f θ' ω) ≤ margin law + ε) ∧
      ∃ f, FairTest law f ∧ ∀ μ : StdSimplex ℝ Θ, ∃ θ,
        margin law - ε ≤ expected (law θ) fun ω => expected μ fun θ' => f θ' ω := by
  refine ⟨fun f hf => (margin_iff law (margin law)).mpr (fun m ε hε => ?_) f hf ε hε, ?_⟩
  · by_contra! h
    linarith [le_margin m fun θ => (h θ).le]
  · obtain ⟨m, hm⟩ := exists_far (show margin law - ε < margin law by linarith)
    exact ⟨_, challenge_fair law m, challenge_catches law m hm⟩

end Number

/-! ## §4. What two worlds have in common over time -/

section Alike

variable {Ω : Type*} [Fintype Ω]

/-- How much alike two laws are, measured by square roots. Unlike `common`, this is multiplied when
rounds are added. -/
noncomputable def alike (P Q : StdSimplex ℝ Ω) : ℝ := ∑ ω, √(P.weights ω) * √(Q.weights ω)

theorem alike_nonneg (P Q : StdSimplex ℝ Ω) : 0 ≤ alike P Q :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem alike_le (P Q : StdSimplex ℝ Ω) : alike P Q ≤ √(1 - apart P Q ^ 2) := by
  refine Real.le_sqrt_of_sq_le ?_
  have h2 : ∀ o, √(P.weights o) * √(Q.weights o) =
      √(min (P.weights o) (Q.weights o)) * √(max (P.weights o) (Q.weights o)) := fun o => by
    rcases le_total (P.weights o) (Q.weights o) with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h, mul_comm]
  have h3 : ∑ o, max (P.weights o) (Q.weights o) = 1 + apart P Q := by
    rw [apart, ← Q.total_of_fintype, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun o _ => by
      rw [← max_add_add_left, add_sub_cancel, add_zero]
  have h4 : ∑ o, min (P.weights o) (Q.weights o) = 1 - apart P Q := by
    have h := apart_add_common P Q
    rw [common] at h
    linarith
  simp only [alike, h2]
  refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans_eq ?_
  simp only [Real.sq_sqrt (le_min (P.weights_nonneg _) (Q.weights_nonneg _)),
    Real.sq_sqrt ((P.weights_nonneg _).trans (le_max_left _ _))]
  rw [h3, h4]
  ring

theorem alike_le_one (P Q : StdSimplex ℝ Ω) : alike P Q ≤ 1 :=
  (alike_le P Q).trans (Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg (apart P Q)]))

theorem min_le_sqrt_mul {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : min x y ≤ √x * √y := by
  rw [← Real.sqrt_mul hx]
  refine Real.le_sqrt_of_sq_le ?_
  rcases le_total x y with h | h
  · rw [min_eq_left h]; nlinarith
  · rw [min_eq_right h]; nlinarith

theorem one_sub_alike_le (P Q : StdSimplex ℝ Ω) : 1 - alike P Q ≤ apart P Q := by
  have h1 : common P Q ≤ alike P Q := Finset.sum_le_sum fun ω _ =>
    min_le_sqrt_mul (P.weights_nonneg ω) (Q.weights_nonneg ω)
  linarith [apart_add_common P Q]

variable {O : Type*} [Fintype O]

theorem alike_run (W V : World O) (n : ℕ) :
    alike (run W n) (run V n) = overall n fun h => √(chance W h) * √(chance V h) :=
  sum_vector n fun h => √(chance W h) * √(chance V h)

theorem apart_run (W V : World O) (n : ℕ) :
    apart (run W n) (run V n) = overall n fun h => max (chance W h - chance V h) 0 :=
  sum_vector n fun h => max (chance W h - chance V h) 0

theorem common_run (W V : World O) (n : ℕ) :
    common (run W n) (run V n) = overall n fun h => min (chance W h) (chance V h) :=
  sum_vector n fun h => min (chance W h) (chance V h)

/-- **Small Differences Multiply**: if two worlds are at most `ρ` alike in the next `k` rounds,
whatever happened in the first `n` rounds, then these rounds take the factor `ρ`. -/
theorem alike_append_le {W V : World O} {n k : ℕ} {ρ : ℝ}
    (hρ : ∀ h, h.length = n → alike (run (remains W h) k) (run (remains V h) k) ≤ ρ) :
    alike (run W (n + k)) (run V (n + k)) ≤ alike (run W n) (run V n) * ρ := by
  rw [alike_run, alike_run, overall_append, ← overall_mul_right]
  refine overall_mono fun h hn => ?_
  have h1 := hρ h hn
  rw [alike_run] at h1
  calc _ = overall k (fun g => √(chance W h) * √(chance V h) *
        (√(chance (remains W h) g) * √(chance (remains V h) g))) := overall_congr fun g _ => by
          rw [chance_append, chance_append, Real.sqrt_mul (chance_nonneg W h),
            Real.sqrt_mul (chance_nonneg V h)]
          ring
    _ = √(chance W h) * √(chance V h) * _ := overall_mul_left _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)

theorem alike_mono (W V : World O) (n k : ℕ) :
    alike (run W (n + k)) (run V (n + k)) ≤ alike (run W n) (run V n) :=
  (alike_append_le fun _ _ => alike_le_one _ _).trans_eq (mul_one _)

/-- Longer records tell worlds apart at least as well. -/
theorem apart_mono (W V : World O) (n k : ℕ) :
    apart (run W n) (run V n) ≤ apart (run W (n + k)) (run V (n + k)) := by
  rw [apart_run, apart_run, overall_append]
  refine overall_mono fun h _ => max_le ?_ (overall_nonneg fun _ _ => le_max_right _ _)
  have h1 : ∀ W : World O, overall k (fun g => chance W (g ++ h)) = chance W h := fun W => by
    simp only [chance_append W h, overall_mul_left, overall_chance, mul_one]
  rw [← h1 W, ← h1 V, sub_le_iff_le_add, ← overall_add]
  exact overall_mono fun g _ => by linarith [le_max_left (chance W (g ++ h) - chance V (g ++ h)) 0]

end Alike

/-! ## §5. Nothing or everything -/

section Shown

variable {O : Type*} [Fintype O]

/-- What a record of `n` rounds can show, if the world is one of `𝒲`. -/
noncomputable def canShow (𝒲 : Set (World O)) (n : ℕ) : ℝ := margin fun W : 𝒲 => run W.1 n

variable {𝒲 𝒱 : Set (World O)}

theorem canShow_nonneg (h𝒲 : 𝒲.Nonempty) (n : ℕ) : 0 ≤ canShow 𝒲 n :=
  have := h𝒲.to_subtype
  margin_nonneg _

theorem canShow_le_one (h𝒲 : 𝒲.Nonempty) (n : ℕ) : canShow 𝒲 n ≤ 1 :=
  have := h𝒲.to_subtype
  margin_le_one _

/-- A longer record shows at least as much. -/
theorem canShow_mono (h𝒲 : 𝒲.Nonempty) : Monotone (canShow 𝒲) := monotone_nat_of_le_succ fun n => by
  have := h𝒲.to_subtype
  refine ciSup_mono (bddAbove_margin _) fun m => ciInf_mono (bddBelow_apart _ _) fun W => ?_
  rw [← run_learner, ← run_learner]
  exact apart_mono _ _ n 1

/-- **Blocks**: suppose that what is left of a world in `𝒲` is in `𝒲`. And suppose that each world
in `𝒰` can be led within `r` rounds to a place from which it can go on as any world in `𝒱`, in such
a way that one cannot see in these rounds which one it will be. If some blend of `𝒱` is at most `ρ`
alike to every world in `𝒲` in `L` rounds, then some blend of `𝒰` is at most `ρ ^ k` alike to every
world in `𝒲` in `k` times `r + L` rounds. -/
theorem blocks_show {𝒰 : Set (World O)} {r L : ℕ} {ρ : ℝ} (h𝒰 : 𝒰.Nonempty)
    (hremains : ∀ W ∈ 𝒲, ∀ h, remains W h ∈ 𝒲)
    (hlead : ∀ W ∈ 𝒰, ∀ n, ∃ R : World O, (∀ h, h.length < n → R h = W h) ∧
      ∀ V ∈ 𝒱, glue (n + r) R V ∈ 𝒰)
    (m : StdSimplex ℝ 𝒱) (hρ : 0 ≤ ρ)
    (hm : ∀ Q ∈ 𝒲, alike (run (learner (fun V : 𝒱 => V.1) m) L) (run Q L) ≤ ρ) (k : ℕ) :
    ∃ M : StdSimplex ℝ 𝒰, ∀ Q ∈ 𝒲,
      alike (run (learner (fun W : 𝒰 => W.1) M) (k * (r + L))) (run Q (k * (r + L))) ≤ ρ ^ k := by
  obtain ⟨W₀, hW₀⟩ := h𝒰
  induction k with
  | zero => exact ⟨.single ⟨W₀, hW₀⟩, fun Q _ => (alike_le_one _ _).trans_eq (pow_zero _).symm⟩
  | succ k ih =>
    obtain ⟨M, hM⟩ := ih
    set n := k * (r + L) with hn
    choose R hR1 hR2 using fun W : 𝒰 => hlead W.1 W.2 n
    let M' : StdSimplex ℝ 𝒰 :=
      (M.map fun W => m.map fun V => ⟨glue (n + r) (R W) V.1, hR2 W V.1 V.2⟩).join
    -- The blend leads every world home, and then draws how it goes on.
    have hM' : ∀ h g, h.length = n + r → chance (learner (fun W : 𝒰 => W.1) M') (g ++ h) =
        chance (learner R M) h * chance (learner (fun V : 𝒱 => V.1) m) g := fun h g hh => by
      rw [chance_learner, chance_learner, chance_learner, believed, believed, believed,
        expected_join, expected_map]
      simp only [expected_map, chance_glue _ _ hh, expected_mul]
      simp only [mul_comm _ (expected m _), expected_mul]
    refine ⟨M', fun Q hQ => ?_⟩
    have h1 : (k + 1) * (r + L) = n + r + L := by rw [hn]; ring
    rw [h1, alike_run, overall_append]
    calc _ = overall (n + r) (fun h => √(chance (learner R M) h) * √(chance Q h) *
          alike (run (learner (fun V : 𝒱 => V.1) m) L) (run (remains Q h) L)) :=
          overall_congr fun h hh => by
            rw [alike_run, ← overall_mul_left]
            refine overall_congr fun g _ => ?_
            rw [hM' h g hh, chance_append, Real.sqrt_mul (chance_nonneg _ h),
              Real.sqrt_mul (chance_nonneg _ h)]
            ring
      _ ≤ overall (n + r) (fun h => √(chance (learner R M) h) * √(chance Q h) * ρ) :=
          overall_mono fun h _ =>
            mul_le_mul_of_nonneg_left (hm _ (hremains Q hQ h)) (by positivity)
      _ = alike (run (learner R M) (n + r)) (run Q (n + r)) * ρ := by
          rw [overall_mul_right, alike_run]
      _ ≤ alike (run (learner R M) n) (run Q n) * ρ :=
          mul_le_mul_of_nonneg_right (alike_mono _ _ _ _) hρ
      _ = alike (run (learner (fun W : 𝒰 => W.1) M) n) (run Q n) * ρ := by
          rw [alike_run, alike_run]
          congr 1
          refine overall_congr fun h hh => ?_
          rw [chance_learner, chance_learner, believed, believed]
          simp only [chance_congr (hR1 _) h hh.le]
      _ ≤ ρ ^ k * ρ := mul_le_mul_of_nonneg_right (hM Q hQ) hρ
      _ = ρ ^ (k + 1) := (pow_succ _ _).symm

/-- If a blend of some of the possible worlds is far from all of them, then a record shows it. -/
theorem le_canShow {𝒰 𝒵 : Set (World O)} (h𝒰 : 𝒰 ⊆ 𝒵) (h𝒵 : 𝒵.Nonempty) {n k : ℕ} {d : ℝ}
    (hn : k ≤ n) (M : StdSimplex ℝ 𝒰)
    (hM : ∀ Q ∈ 𝒵, d ≤ apart (run (learner (fun W : 𝒰 => W.1) M) k) (run Q k)) :
    d ≤ canShow 𝒵 n := by
  have := h𝒵.to_subtype
  refine le_trans (le_margin (M.map fun W => ⟨W.1, h𝒰 W.2⟩) fun W => ?_) (canShow_mono h𝒵 hn)
  convert hM W.1 W.2 using 2
  rw [run_learner]
  exact StdSimplex.ext (Finsupp.ext fun v => by rw [blend_apply, blend_apply, expected_map])

/-- So the margin of a long record is at least `1 - ρ ^ k`. -/
theorem blocks_canShow {𝒰 𝒵 : Set (World O)} {r L : ℕ} {ρ : ℝ} (h𝒰 : 𝒰.Nonempty)
    (hremains : ∀ W ∈ 𝒲, ∀ h, remains W h ∈ 𝒲)
    (hlead : ∀ W ∈ 𝒰, ∀ n, ∃ R : World O, (∀ h, h.length < n → R h = W h) ∧
      ∀ V ∈ 𝒱, glue (n + r) R V ∈ 𝒰)
    (m : StdSimplex ℝ 𝒱) (hρ : 0 ≤ ρ)
    (hm : ∀ Q ∈ 𝒲, alike (run (learner (fun V : 𝒱 => V.1) m) L) (run Q L) ≤ ρ)
    (h1 : 𝒰 ⊆ 𝒵) (h2 : 𝒵 ⊆ 𝒲) {k n : ℕ} (hn : k * (r + L) ≤ n) :
    1 - ρ ^ k ≤ canShow 𝒵 n := by
  obtain ⟨M, hM⟩ := blocks_show h𝒰 hremains hlead m hρ hm k
  exact le_canShow h1 (h𝒰.mono h1) hn M fun Q hQ => by
    linarith [hM Q (h2 hQ), one_sub_alike_le
      (run (learner (fun W : 𝒰 => W.1) M) (k * (r + L))) (run Q (k * (r + L)))]

open Filter Topology in
theorem tendsto_canShow (h𝒲 : 𝒲.Nonempty) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < 1) {N : ℕ}
    (h : ∀ k, 1 - ρ ^ k ≤ canShow 𝒲 (k * N)) : Tendsto (canShow 𝒲) atTop (𝓝 1) := by
  refine tendsto_atTop_isLUB (canShow_mono h𝒲) ⟨?_, fun b hb => ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact canShow_le_one h𝒲 n
  · have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ).const_sub 1
    rw [sub_zero] at h1
    exact le_of_tendsto' h1 fun k => (h k).trans (hb (mem_range_self _))

open Filter Topology in
/-- **Nothing or Everything**: let the possible worlds be such that what is left of one is one, and
that one can go over from each to each at any time. Then either no record shows anything about who
knows the world, however long it is, or everything shows in the end. -/
theorem nothing_or_everything (h𝒲 : 𝒲.Nonempty) (hremains : ∀ W ∈ 𝒲, ∀ h, remains W h ∈ 𝒲)
    (hglue : ∀ W ∈ 𝒲, ∀ V ∈ 𝒲, ∀ n, glue n W V ∈ 𝒲) :
    (∀ n, canShow 𝒲 n = 0) ∨ Tendsto (canShow 𝒲) atTop (𝓝 1) := by
  refine or_iff_not_imp_left.mpr fun h => ?_
  obtain ⟨L, hL⟩ := not_forall.mp h
  have hpos : 0 < canShow 𝒲 L := (canShow_nonneg h𝒲 L).lt_of_ne' hL
  have := h𝒲.to_subtype
  obtain ⟨m, hm⟩ := exists_far (half_lt_self hpos)
  refine tendsto_canShow h𝒲 (ρ := √(1 - (canShow 𝒲 L / 2) ^ 2)) (N := 0 + L) (Real.sqrt_nonneg _) ?_
    fun k => blocks_canShow h𝒲 hremains (fun W hW n => ⟨W, fun _ _ => rfl, fun V hV =>
      hglue W hW V hV _⟩) m (Real.sqrt_nonneg _)
      (fun Q hQ => (alike_le _ _).trans (Real.sqrt_le_sqrt ?_)) subset_rfl subset_rfl le_rfl
  · rw [Real.sqrt_lt' one_pos]
    nlinarith
  · have h1 : canShow 𝒲 L / 2 ≤ _ := hm ⟨Q, hQ⟩
    rw [← run_learner] at h1
    nlinarith

end Shown

/-! ## §6. Changing and responding -/

section Responding

variable {O : Type*}

/-- The chances are in `K` in each round, and may depend on all that happened. -/
def Responding (K : Set (StdSimplex ℝ O)) : Set (World O) := {W | ∀ h, W h ∈ K}

/-- The chances are in `K` in each round. They may change from round to round in any way, but they
do not depend on what happened. -/
def NotResponding (K : Set (StdSimplex ℝ O)) : Set (World O) :=
  {W | (∀ h, W h ∈ K) ∧ ∀ h h' : List O, h.length = h'.length → W h = W h'}

theorem glue_mem_responding {K : Set (StdSimplex ℝ O)} {W V : World O} (hW : W ∈ Responding K)
    (hV : V ∈ Responding K) (n : ℕ) : glue n W V ∈ Responding K := fun h => by
  unfold glue
  split_ifs
  exacts [hW h, hV _]

theorem glue_mem_notResponding {K : Set (StdSimplex ℝ O)} {W V : World O}
    (hW : W ∈ NotResponding K) (hV : V ∈ NotResponding K) (n : ℕ) :
    glue n W V ∈ NotResponding K :=
  ⟨glue_mem_responding hW.1 hV.1 n, fun h h' hh => by
    unfold glue
    rw [hh]
    split_ifs
    · exact hW.2 h h' hh
    · exact hV.2 _ _ (by simp only [List.length_take, hh])⟩

theorem remains_mem_notResponding {K : Set (StdSimplex ℝ O)} {W : World O}
    (hW : W ∈ NotResponding K) (h : List O) : remains W h ∈ NotResponding K :=
  ⟨fun g => hW.1 _, fun g g' hg => hW.2 _ _ (by simp only [List.length_append, hg])⟩

theorem const_mem_notResponding {K : Set (StdSimplex ℝ O)} {P : StdSimplex ℝ O} (hP : P ∈ K) :
    (fun _ => P) ∈ NotResponding K := ⟨fun _ => hP, fun _ _ _ => rfl⟩

variable [Fintype O]

/-- **Response Hides Everything**: if the chances may respond to what happened in any way, within a
set of laws that contains its blends, then no record shows anything, however long it is. -/
theorem responding_shows_nothing {K : Set (StdSimplex ℝ O)} (hK : K.Nonempty)
    (hblend : ∀ m : StdSimplex ℝ K, blend (fun P : K => P.1) m ∈ K) (n : ℕ) :
    canShow (Responding K) n = 0 := by
  obtain ⟨P, hP⟩ := hK
  have h𝒲 : (Responding K).Nonempty := ⟨fun _ => P, fun _ => hP⟩
  have := h𝒲.to_subtype
  refine le_antisymm (margin_le fun m => ?_) (canShow_nonneg h𝒲 n)
  refine ⟨⟨learner (fun W : Responding K => W.1) m, fun h => ?_⟩, ?_⟩
  · have h1 := hblend ((updated (fun W : Responding K => W.1) m h).map
      fun W => ⟨W.1 h, W.2 h⟩)
    convert h1 using 1
    exact StdSimplex.ext (Finsupp.ext fun o => by rw [learner, blend_apply, blend_apply,
      expected_map])
  · rw [← run_learner, apart_self]

/-- In one round only the first law counts. -/
theorem apart_run_one (W V : World O) : apart (run W 1) (run V 1) = apart (W []) (V []) := by
  rw [apart_run]
  simp only [overall, chance, one_mul, apart]

open Filter Topology in
/-- **When Response Hides**: let the chances respond to what happened in any way within a closed set
`K` of laws. If `K` contains its blends, then no record shows anything. If it does not, for example
because there are finitely many laws and more than one, then everything shows in the end. -/
theorem responding_iff {K : Set (StdSimplex ℝ O)} (hK : K.Nonempty) (hclosed : IsClosed K) :
    ((∀ n, canShow (Responding K) n = 0) ↔ ∀ m : StdSimplex ℝ K, blend (fun P : K => P.1) m ∈ K) ∧
      ((¬ ∀ m : StdSimplex ℝ K, blend (fun P : K => P.1) m ∈ K) →
        Tendsto (canShow (Responding K)) atTop (𝓝 1)) := by
  have h𝒲 : (Responding K).Nonempty := hK.elim fun P hP => ⟨fun _ => P, fun _ => hP⟩
  have key : (∀ n, canShow (Responding K) n = 0) ↔
      ∀ m : StdSimplex ℝ K, blend (fun P : K => P.1) m ∈ K := by
    refine ⟨fun h m => ?_, responding_shows_nothing hK⟩
    have := h𝒲.to_subtype
    obtain ⟨P, hP, hmin⟩ := hclosed.isCompact.exists_isMinOn hK
      (continuous_apart (blend (fun P : K => P.1) m)).continuousOn
    suffices h0 : apart (blend (fun P : K => P.1) m) P = 0 by rwa [apart_eq_zero h0]
    refine le_antisymm ?_ (apart_nonneg _ _)
    rw [← h 1]
    refine le_margin (m.map fun P => ⟨fun _ => P.1, fun _ => P.2⟩) fun W => ?_
    rw [← run_learner, apart_run_one]
    have h1 : learner (fun W : Responding K => W.1)
        (m.map fun P => ⟨fun _ => P.1, fun _ => P.2⟩) [] = blend (fun P : K => P.1) m := by
      refine StdSimplex.ext (Finsupp.ext fun o => ?_)
      have h2 := chance_learner (fun W : Responding K => W.1)
        (m.map fun P => ⟨fun _ => P.1, fun _ => P.2⟩) [o]
      rw [believed, expected_map] at h2
      rw [blend_apply]
      simpa only [chance, one_mul] using h2
    rw [h1]
    exact hmin (W.2 [])
  exact ⟨key, fun h => (nothing_or_everything h𝒲 (fun W hW h g => hW _) fun W hW V hV n =>
    glue_mem_responding hW hV n).resolve_left fun h1 => h (key.mp h1)⟩

/-- A blend of two laws, each of which holds for ever, has the outcomes depend on each other. So it
is not a world in which the chances do not respond. -/
theorem apart_blend_notResponding {P Q : StdSimplex ℝ O} {K : Set (StdSimplex ℝ O)}
    (hP : P ∈ K) (hQ : Q ∈ K) : apart P Q ^ 2 / 12 ≤ canShow (NotResponding K) 2 := by
  classical
  let p : NotResponding K := ⟨_, const_mem_notResponding hP⟩
  let q : NotResponding K := ⟨_, const_mem_notResponding hQ⟩
  have : Nonempty (NotResponding K) := ⟨p⟩
  obtain ⟨m, hm⟩ := exists_mix (.single p) (.single q) (a := 1 / 2) (b := 1 / 2) (by norm_num)
    (by norm_num) (by norm_num)
  refine le_margin m fun W => ?_
  obtain ⟨W, hW⟩ := W
  rw [← run_learner]
  set B := learner (fun W : NotResponding K => W.1) m
  set t := apart (run B 2) (run W 2)
  let e : O → ℝ := fun o => if Q.weights o < P.weights o then 1 else 0
  have he0 : ∀ o, 0 ≤ e o := fun o => by simp only [e]; split_ifs <;> norm_num
  have he1 : ∀ o, e o ≤ 1 := fun o => by simp only [e]; split_ifs <;> norm_num
  -- Averages over two rounds.
  have havg : ∀ (V : World O) (f : List O → ℝ),
      expected (run V 2) (fun v => f v.1) = ∑ x, ∑ y, (V []).weights x * (V [x]).weights y *
        f [y, x] := fun V f => by
    rw [expected_eq_sum]
    refine (sum_vector 2 fun h => chance V h * f h).trans ?_
    simp only [overall, chance, one_mul]
  have hB : ∀ f : List O → ℝ, expected (run B 2) (fun v => f v.1) =
      1 / 2 * expected (run (fun _ => P) 2) (fun v => f v.1) +
        1 / 2 * expected (run (fun _ => Q) 2) (fun v => f v.1) := fun f => by
    rw [run_learner, expected_blend, hm, expected_single, expected_single]
  have hclose : ∀ f : List O → ℝ, (∀ h, 0 ≤ f h) → (∀ h, f h ≤ 1) →
      |1 / 2 * (∑ x, ∑ y, P.weights x * P.weights y * f [y, x]) +
        1 / 2 * (∑ x, ∑ y, Q.weights x * Q.weights y * f [y, x]) -
          ∑ x, ∑ y, (W []).weights x * (W [x]).weights y * f [y, x]| ≤ t := by
    intro f h0 h1
    rw [← havg W, ← havg (fun _ => P), ← havg (fun _ => Q), ← hB]
    refine abs_sub_le_iff.mpr ⟨expected_sub_le_apart _ _ fun v w => ?_, ?_⟩
    · linarith [h0 w.1, h1 v.1]
    · rw [show t = apart (run W 2) (run B 2) from apart_comm _ _]
      exact expected_sub_le_apart _ _ fun v w => by linarith [h0 w.1, h1 v.1]
  rcases isEmpty_or_nonempty O with hO | ⟨⟨o₀⟩⟩
  · exact (P.nonempty.elim fun o => (hO.elim o))
  have hW2 : ∀ x, W [x] = W [o₀] := fun x => hW.2 _ _ rfl
  -- What is expected of the first, the second, and both.
  have c1 := hclose (fun h => e (h.getD 1 o₀)) (fun _ => he0 _) fun _ => he1 _
  have c2 := hclose (fun h => e (h.getD 0 o₀)) (fun _ => he0 _) fun _ => he1 _
  have c3 := hclose (fun h => e (h.getD 1 o₀) * e (h.getD 0 o₀))
    (fun _ => mul_nonneg (he0 _) (he0 _)) fun _ =>
      (mul_le_mul (he1 _) (he1 _) (he0 _) zero_le_one).trans_eq (one_mul 1)
  have hfst : ∀ (a b : StdSimplex ℝ O), ∑ x, ∑ y, a.weights x * b.weights y * e x =
      expected a e := fun a b => by
    rw [expected_eq_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    calc _ = ∑ y, b.weights y * (a.weights x * e x) :=
          Finset.sum_congr rfl fun y _ => by ring
      _ = _ := by rw [← Finset.sum_mul, StdSimplex.total_of_fintype, one_mul]
  have hboth : ∀ (a b : StdSimplex ℝ O), ∑ x, ∑ y, a.weights x * b.weights y * (e x * e y) =
      expected a e * expected b e := fun a b => by
    rw [expected_eq_sum, expected_eq_sum, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  have hsec : ∀ (a b : StdSimplex ℝ O), ∑ x, ∑ y, a.weights x * b.weights y * e y =
      expected b e := fun a b => by
    rw [Finset.sum_comm]
    simpa only [mul_comm] using hfst b a
  simp only [List.getD_cons_zero, List.getD_cons_succ, hW2, hfst, hsec, hboth] at c1 c2 c3
  have hd : expected P e - expected Q e = apart P Q := by
    rw [expected_eq_sum, expected_eq_sum, ← Finset.sum_sub_distrib, apart]
    refine Finset.sum_congr rfl fun o _ => ?_
    simp only [e]
    split_ifs with h
    · rw [max_eq_left (sub_nonneg.mpr h.le), mul_one, mul_one]
    · rw [max_eq_right (sub_nonpos.mpr (not_lt.mp h)), mul_zero, mul_zero, sub_zero]
  have hr : ∀ a : StdSimplex ℝ O, 0 ≤ expected a e ∧ expected a e ≤ 1 := fun a =>
    ⟨le_expected a he0, expected_le a he1⟩
  obtain ⟨p0, p1⟩ := hr P
  obtain ⟨q0, q1⟩ := hr Q
  obtain ⟨a0, a1⟩ := hr (W [])
  obtain ⟨b0, b1⟩ := hr (W [o₀])
  rw [← hd]
  generalize expected P e = p' at *
  generalize expected Q e = q' at *
  generalize expected (W []) e = a at *
  generalize expected (W [o₀]) e = b at *
  rw [abs_le] at c1 c2 c3
  obtain ⟨c1l, c1r⟩ := c1
  obtain ⟨c2l, c2r⟩ := c2
  obtain ⟨c3l, c3r⟩ := c3
  have ht : 0 ≤ t := apart_nonneg _ _
  -- `a b` is close to the square of the mean, and the blend is not.
  have h1 : a * b - ((p' + q') / 2) ^ 2 ≤ 2 * t := by
    have h2 : a * b - ((p' + q') / 2) ^ 2 =
      (a - (p' + q') / 2) * b + (p' + q') / 2 * (b - (p' + q') / 2) := by ring
    have h3 : (a - (p' + q') / 2) * b ≤ t * 1 :=
      mul_le_mul (by linarith) b1 b0 ht
    have h4 : (p' + q') / 2 * (b - (p' + q') / 2) ≤ 1 * t := by
      refine (mul_le_mul_of_nonneg_left (show b - (p' + q') / 2 ≤ t by linarith)
        (by linarith)).trans (mul_le_mul_of_nonneg_right (by linarith) ht)
    linarith
  nlinarith

open Filter Topology in
/-- **Change Does Not Hide**: if the chances do not respond to what happened, then everything shows
in the end, in whatever way they change from round to round. There only have to be two laws. -/
theorem not_responding_shows {K : Set (StdSimplex ℝ O)} (hK : K.Nontrivial) :
    Tendsto (canShow (NotResponding K)) atTop (𝓝 1) := by
  obtain ⟨P, hP, Q, hQ, hne⟩ := hK
  refine (nothing_or_everything ⟨_, const_mem_notResponding hP⟩
    (fun W hW h => remains_mem_notResponding hW h)
    fun W hW V hV n => glue_mem_notResponding hW hV n).resolve_left fun h => ?_
  have h1 := apart_blend_notResponding hP hQ
  have h2 : 0 < apart P Q := (apart_nonneg _ _).lt_of_ne' fun h0 => hne (apart_eq_zero h0)
  rw [h 2] at h1
  nlinarith

end Responding

end Rati.Market

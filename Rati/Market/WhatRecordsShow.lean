/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Mathlib.Analysis.Convex.Quasiconvex
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Sion
import Rati.Market.EveryProperty

/-!
# What a Record Can Show

Somebody claims to know the chances of things, and has a record of forecasts and outcomes. What does
the record show? One may test it in any way. A test is fair to those who know if it does not fail
them on average, whichever world is the real one. This file asks how hard such a test can be for
somebody who knows nothing but the list of possible worlds, and who may use chance in secret.

The answer depends on the worlds alone. A **blend** of worlds is what one believes if one of them
was drawn by lot and one has not seen which. Not to know the world is, for every test, the same as
to know that it was drawn in the worst possible way. So a test can only make use of one thing: that
the blend is not itself one of the worlds.

* **`promise_iff`**: without knowing the world, one can promise exactly what one could promise for
  every blend of the worlds if one knew the blend.
* **`margin_iff`**: the largest margin by which a test, with one unit at stake, can tell those who
  know from those who do not is *exactly* how far blends can be from all worlds. Here the distance
  of two worlds is the largest difference between the chances that they give to an event.
* **`challenge`** is the best test. It lets a blend of the worlds bet against whatever one claims.
* **`shows_nothing_iff`**: so if there are finitely many worlds or they form a closed set, all tests
  are empty if and only if every blend of worlds is a world.
* **`blends_show_nothing`**: so if one may also claim that the world was drawn by lot, and with
  which chances, then no test shows anything. Only definite claims can be tested.
* **`any_record_can_be_faked`**: in particular, if the chances may change in any way from round to
  round, then somebody who knows nothing passes every test that the honest and informed pass.
  The test need not be continuous, and the outcomes may react to all that was said before.
* **`repetition_shows`**, **`knowledge_shows_in_the_end`**: if the same unknown law holds in every
  round, and there are infinitely many candidates for it, then the margin comes as close to `1` as
  one likes. A blend of laws that are repeated is not a law that is repeated.

So it is not the length of a record alone that shows knowledge. One also has to know something about
the world, and this knowledge cannot come from the same record: among all worlds whatever, no record
shows anything. What one has to know is not that the law stays the same. It is enough that it does
not respond to what happens, or not too fast (`ChangingWorlds.lean`, `SlowWorlds.lean`).

## What is not covered

There are finitely many outcomes, and a record has an end. For records without an end things are
different. Sandroni and Shmaya (*A prequential test for exchangeable theories*, 2013) give a test
that nobody passes without knowledge, for worlds in which the order of the outcomes does not
matter, although every blend of such worlds is one of them. The forecaster who knows nothing knows
the test. Nothing is said about how hard it is to compute what to say, which can be very hard. And
tests are judged by what is lost on average, where one unit is at stake.

## What was known

That any test which the truth passes can be passed without knowledge is due to Sandroni (*The
reproducible properties of correct forecasts*, 2003), after Foster and Vohra had shown it for
calibration. Olszewski and Sandroni extended it to all closed classes of worlds that contain their
blends. They also remark that it fails for two worlds that are far apart, where one can do no better
than to guess, and they use a test that compares a claim with a fair coin, as `challenge` compares
it with a blend.

The main idea here is due to Pomatto (*Testable forecasts*, 2021), a paper that we found only after
this file was written. It measures a family of worlds by how far its blends can be from all its
members. This is as large as possible iff somebody without knowledge can be caught almost surely,
and likelihoods against a blend are the best test. New here is at most that the same number is the
exact margin also where it is not near `1`, if one unit is at stake, for records of a given length.
-/

namespace Rati.Market

open scoped BigOperators
open Convexity Set

/-! ## §1. Not knowing the world is like the worst blend of worlds -/

section Promise

variable {X Y Ω Θ : Type*}

/-- Two draws that have nothing to do with each other can be averaged in either order. -/
theorem expected_comm (p : StdSimplex ℝ X) (q : StdSimplex ℝ Y) (v : X → Y → ℝ) :
    expected p (fun x => expected q (v x)) = expected q fun y => expected p fun x => v x y := by
  simp only [expected, Finsupp.sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring

theorem expected_single (x : X) (v : X → ℝ) : expected (.single x) v = v x := by
  simp [expected]

theorem exists_mix (μ ν : StdSimplex ℝ X) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ∃ κ : StdSimplex ℝ X, ∀ v, expected κ v = a * expected μ v + b * expected ν v := by
  have h1 : ∀ f : X → ℝ → ℝ, (∀ x, f x 0 = 0) → (∀ x r s, f x (r + s) = f x r + f x s) →
      (∀ x c r, f x (c * r) = c * f x r) →
      (a • μ.weights + b • ν.weights).sum f = a * μ.weights.sum f + b * ν.weights.sum f :=
    fun f h0 hadd hmul => by
      rw [Finsupp.sum_add_index' h0 hadd, Finsupp.sum_smul_index' h0, Finsupp.sum_smul_index' h0]
      simp only [smul_eq_mul, hmul, Finsupp.sum, Finset.mul_sum]
  refine ⟨⟨a • μ.weights + b • ν.weights, fun x => ?_, ?_⟩, fun v => ?_⟩
  · exact add_nonneg (mul_nonneg ha (μ.weights_nonneg x)) (mul_nonneg hb (ν.weights_nonneg x))
  · rw [h1 (fun _ r => r) (fun _ => rfl) (fun _ _ _ => rfl) fun _ _ _ => rfl, μ.total, ν.total,
      mul_one, mul_one, hab]
  · exact h1 (fun x r => r * v x) (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)
      fun _ _ _ => mul_assoc _ _ _

variable [Fintype Ω]

/-- The chances of the outcomes, if the world was drawn with the chances `m`. -/
noncomputable def blend (law : Θ → StdSimplex ℝ Ω) (m : StdSimplex ℝ Θ) : StdSimplex ℝ Ω where
  weights := Finsupp.equivFunOnFinite.symm fun ω => expected m fun θ => (law θ).weights ω
  nonneg ω := le_expected m fun θ => (law θ).weights_nonneg ω
  total := by
    rw [Finsupp.sum_fintype _ _ fun _ => rfl]
    change ∑ ω, expected m (fun θ => (law θ).weights ω) = 1
    rw [← expected_sum]
    simp only [StdSimplex.total_of_fintype, expected_const]

theorem blend_apply (law : Θ → StdSimplex ℝ Ω) (m : StdSimplex ℝ Θ) (ω : Ω) :
    (blend law m).weights ω = expected m fun θ => (law θ).weights ω := rfl

/-- To draw a world and then an outcome is to draw an outcome from the blend. -/
theorem expected_blend (law : Θ → StdSimplex ℝ Ω) (m : StdSimplex ℝ Θ) (v : Ω → ℝ) :
    expected (blend law m) v = expected m fun θ => expected (law θ) v := by
  simp only [expected_eq_sum, blend_apply]
  rw [expected_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [mul_comm, ← expected_mul]
  simp only [mul_comm]

/-- **Ignorance Is the Worst Blend**: one of the worlds `θ` is the real one, and gives the chances
`law θ` to the outcomes. One chooses `x`, perhaps by lot, and then loses `v x ω` at the outcome `ω`.
Without knowing the world one can promise an average loss of `c`, if and only if one could do so for
every blend of worlds if one knew the blend. All this is up to any `ε`. -/
theorem promise_iff [Nonempty X] (law : Θ → StdSimplex ℝ Ω) {v : X → Ω → ℝ} {B : ℝ}
    (hv : ∀ x ω, |v x ω| ≤ B) (c : ℝ) :
    (∀ ε > 0, ∃ μ : StdSimplex ℝ X, ∀ θ,
        expected (law θ) (fun ω => expected μ fun x => v x ω) ≤ c + ε) ↔
      ∀ m : StdSimplex ℝ Θ, ∀ ε > 0, ∃ x, expected (blend law m) (v x) ≤ c + ε := by
  constructor
  · intro h m ε hε
    obtain ⟨μ, hμ⟩ := h ε hε
    obtain ⟨x, hx⟩ := exists_le_expected μ fun x => expected (blend law m) (v x)
    refine ⟨x, hx.trans ?_⟩
    rw [← expected_comm, expected_blend]
    exact expected_le m hμ
  · intro h ε hε
    rcases isEmpty_or_nonempty Θ with hΘ | hΘ
    · exact ⟨Classical.arbitrary _, fun θ => hΘ.elim θ⟩
    let pair : (Ω → ℝ) → (Ω → ℝ) → ℝ := fun P y => ∑ ω, P ω * y ω
    have hpair : ∀ (P : StdSimplex ℝ Ω) y, pair P.weights y = expected P y := fun P y =>
      (expected_eq_sum P y).symm
    have hcont : Continuous fun z : (Ω → ℝ) × (Ω → ℝ) => pair z.1 z.2 := by
      simp only [pair]
      fun_prop
    -- All blends, and their limits.
    let S : Set (Ω → ℝ) := range fun m => ⇑(blend law m).weights
    let Y : Set (Ω → ℝ) := range fun (μ : StdSimplex ℝ X) ω => expected μ fun x => v x ω
    have hSconv : Convex ℝ S := by
      rintro _ ⟨m, rfl⟩ _ ⟨m', rfl⟩ a b ha hb hab
      obtain ⟨κ, hκ⟩ := exists_mix m m' ha hb hab
      exact ⟨κ, funext fun ω => hκ _⟩
    have hYconv : Convex ℝ Y := by
      rintro _ ⟨m, rfl⟩ _ ⟨m', rfl⟩ a b ha hb hab
      obtain ⟨κ, hκ⟩ := exists_mix m m' ha hb hab
      exact ⟨κ, funext fun ω => hκ _⟩
    have hScomp : IsCompact (closure S) := by
      have h1 : IsCompact (range fun p : StdSimplex ℝ Ω => ⇑p.weights) :=
        isCompact_range (continuous_pi fun ω => StdSimplex.continuous_weights_apply _ ω)
      exact h1.of_isClosed_subset isClosed_closure
        (closure_minimal (range_subset_iff.mpr fun m => mem_range_self _) h1.isClosed)
    -- At each limit of blends some choice is good enough, and finitely many choices suffice.
    have hlocal : ∀ P ∈ closure S, ∃ x, pair P (v x) < c + ε := fun P hP => by
      have hB : 0 ≤ B := by
        obtain ⟨m⟩ : Nonempty (StdSimplex ℝ Θ) := inferInstance
        obtain ⟨ω⟩ := (blend law m).nonempty
        exact (abs_nonneg _).trans (hv (Classical.arbitrary X) ω)
      have hη : 0 < ε / 3 / ((Fintype.card Ω : ℝ) * B + 1) := by positivity
      obtain ⟨_, ⟨m, rfl⟩, hm⟩ := Metric.mem_closure_iff.mp hP _ hη
      obtain ⟨x, hx⟩ := h m (ε / 3) (by positivity)
      refine ⟨x, ?_⟩
      rw [← hpair] at hx
      have h1 : pair P (v x) - pair (blend law m).weights (v x) ≤
          ∑ _ω : Ω, ε / 3 / ((Fintype.card Ω : ℝ) * B + 1) * B := by
        simp only [pair, ← Finset.sum_sub_distrib, ← sub_mul]
        refine Finset.sum_le_sum fun ω _ => (le_abs_self _).trans ?_
        rw [abs_mul]
        exact mul_le_mul (((dist_pi_lt_iff hη).mp hm ω).le) (hv x ω) (abs_nonneg _) hη.le
      have h2 : ∑ _ω : Ω, ε / 3 / ((Fintype.card Ω : ℝ) * B + 1) * B ≤ ε / 3 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have h3 : (0 : ℝ) < Fintype.card Ω * B + 1 := by positivity
        calc _ = ε / 3 * ((Fintype.card Ω * B) / (Fintype.card Ω * B + 1)) := by ring
          _ ≤ ε / 3 * 1 := mul_le_mul_of_nonneg_left
              ((div_le_one h3).mpr (by linarith)) (by positivity)
          _ = ε / 3 := mul_one _
      linarith
    obtain ⟨t, ht⟩ := hScomp.elim_finite_subcover (fun x => {P | pair P (v x) < c + ε})
      (fun x => isOpen_lt (hcont.comp (continuous_id.prodMk continuous_const)) continuous_const)
      fun P hP => mem_iUnion.mpr (hlocal P hP)
    have hlin1 : ∀ y, IsLinearMap ℝ fun P => -pair P y := fun y =>
      ⟨fun P Q => by simp only [pair, Pi.add_apply, add_mul, Finset.sum_add_distrib, neg_add],
        fun a P => by simp only [pair, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum,
          mul_neg]⟩
    have hlin2 : ∀ P, IsLinearMap ℝ fun y => -pair P y := fun P =>
      ⟨fun y z => by simp only [pair, Pi.add_apply, mul_add, Finset.sum_add_distrib, neg_add],
        fun a y => by simp only [pair, Pi.smul_apply, smul_eq_mul, mul_left_comm _ a,
          ← Finset.mul_sum, mul_neg]⟩
    have hc1 : ∀ y, Continuous fun P => -pair P y := fun y =>
      (hcont.comp (continuous_id.prodMk continuous_const)).neg
    have hc2 : ∀ P, Continuous fun y => -pair P y := fun P =>
      (hcont.comp (continuous_const.prodMk continuous_id)).neg
    obtain ⟨_, ⟨μ, rfl⟩, hμ⟩ := Sion.exists_lt_iInf_of_lt_iInf_of_finite
      (X := closure S) (Y := Y) (f := fun P y => -pair P y)
      (ne_X := (range_nonempty _).closure) (cX := hSconv.closure) (cY := hYconv) (kX := hScomp)
      (hfx := fun P _ => (hc2 P).upperSemicontinuous.upperSemicontinuousOn _)
      (hfx' := fun P _ => ((hlin2 P).mk'.concaveOn hYconv).quasiconcaveOn)
      (hfy := fun y _ => (hc1 y).lowerSemicontinuous.lowerSemicontinuousOn _)
      (hfy' := fun y _ => ((hlin1 y).mk'.convexOn hSconv.closure).quasiconvexOn)
      (s := (fun x => v x) '' t) (t := -(c + ε)) (t.finite_toSet.image _)
      (by
        rintro _ ⟨x, -, rfl⟩
        exact ⟨.single x, funext fun ω => expected_single x _⟩)
      fun P hP => by
        obtain ⟨x, hx, hP⟩ := mem_iUnion₂.mp (ht hP)
        exact ⟨v x, ⟨x, hx, rfl⟩, neg_lt_neg hP⟩
    refine ⟨μ, fun θ => ?_⟩
    have h1 := hμ (law θ).weights (subset_closure ⟨.single θ, funext fun ω => by
      simp only [blend_apply, expected_single]⟩)
    rw [hpair, neg_lt_neg_iff] at h1
    exact h1.le

end Promise

/-! ## §2. How far two worlds are apart -/

section Apart

variable {Ω Θ : Type*} [Fintype Ω]

/-- The largest difference between the chances that `P` and `Q` give to an event. -/
noncomputable def apart (P Q : StdSimplex ℝ Ω) : ℝ := ∑ ω, max (P.weights ω - Q.weights ω) 0

/-- What two worlds have in common. -/
noncomputable def common (P Q : StdSimplex ℝ Ω) : ℝ := ∑ ω, min (P.weights ω) (Q.weights ω)

theorem apart_add_common (P Q : StdSimplex ℝ Ω) : apart P Q + common P Q = 1 := by
  rw [apart, common, ← Finset.sum_add_distrib, ← P.total_of_fintype]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rcases le_total (P.weights ω) (Q.weights ω) with h | h
  · rw [max_eq_right (sub_nonpos.mpr h), min_eq_left h, zero_add]
  · rw [max_eq_left (sub_nonneg.mpr h), min_eq_right h, sub_add_cancel]

theorem apart_nonneg (P Q : StdSimplex ℝ Ω) : 0 ≤ apart P Q :=
  Finset.sum_nonneg fun _ _ => le_max_right _ _

theorem apart_comm (P Q : StdSimplex ℝ Ω) : apart P Q = apart Q P := by
  have h1 := apart_add_common P Q
  have h2 := apart_add_common Q P
  have h3 : common P Q = common Q P := Finset.sum_congr rfl fun _ _ => min_comm _ _
  linarith

theorem apart_triangle (P Q R : StdSimplex ℝ Ω) : apart P R ≤ apart P Q + apart Q R := by
  rw [apart, apart, apart, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ω _ => max_le ?_ (add_nonneg (le_max_right _ _) (le_max_right _ _))
  linarith [le_max_left (P.weights ω - Q.weights ω) 0, le_max_left (Q.weights ω - R.weights ω) 0]

theorem apart_eq_zero {P Q : StdSimplex ℝ Ω} (h : apart P Q = 0) : P = Q := by
  have h1 : ∀ P Q : StdSimplex ℝ Ω, apart P Q = 0 → ∀ ω, P.weights ω ≤ Q.weights ω :=
    fun P Q h ω => by
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => le_max_right _ _).mp h ω
        (Finset.mem_univ ω)
      exact sub_nonpos.mp (max_eq_right_iff.mp h2)
  exact StdSimplex.ext (Finsupp.ext fun ω =>
    (h1 P Q h ω).antisymm (h1 Q P (by rw [apart_comm, h]) ω))

/-- If one unit is at stake, two worlds differ on average at most by how far they are apart. -/
theorem expected_sub_le_apart (P Q : StdSimplex ℝ Ω) {f : Ω → ℝ} (hf : ∀ ω ω', f ω - f ω' ≤ 1) :
    expected P f - expected Q f ≤ apart P Q := by
  have := P.nonempty
  obtain ⟨ω₀, h0⟩ := Finite.exists_min f
  have h1 : expected P f - expected Q f = ∑ ω, (P.weights ω - Q.weights ω) * (f ω - f ω₀) := by
    have h2 := expected_sub P f fun _ => f ω₀
    have h3 := expected_sub Q f fun _ => f ω₀
    rw [expected_const] at h2 h3
    simp only [sub_mul, Finset.sum_sub_distrib, ← expected_eq_sum]
    linarith
  rw [h1]
  refine Finset.sum_le_sum fun ω _ => ?_
  have h4 := sub_nonneg.mpr (h0 ω)
  calc _ ≤ max (P.weights ω - Q.weights ω) 0 * (f ω - f ω₀) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) h4
    _ ≤ max (P.weights ω - Q.weights ω) 0 * 1 :=
        mul_le_mul_of_nonneg_left (hf ω ω₀) (le_max_right _ _)
    _ = _ := mul_one _

open Classical in
/-- The bet of `P` against `Q`: one unit on the event that `P` thinks more likely than `Q` does, at
the price that `Q` says is fair. -/
noncomputable def against (P Q : StdSimplex ℝ Ω) (ω : Ω) : ℝ :=
  (if Q.weights ω < P.weights ω then 1 else 0) -
    expected Q fun ω => if Q.weights ω < P.weights ω then 1 else 0

omit [Fintype Ω] in
theorem against_fair (P Q : StdSimplex ℝ Ω) : expected Q (against P Q) = 0 := by
  unfold against
  rw [expected_sub, expected_const, sub_self]

/-- By this bet `P` expects to win exactly how far the two are apart. -/
theorem expected_against (P Q : StdSimplex ℝ Ω) : expected P (against P Q) = apart P Q := by
  classical
  unfold against
  rw [expected_sub, expected_const, expected_eq_sum, expected_eq_sum, ← Finset.sum_sub_distrib,
    apart]
  refine Finset.sum_congr rfl fun ω _ => ?_
  split_ifs with h
  · rw [max_eq_left (sub_nonneg.mpr h.le), mul_one, mul_one]
  · rw [max_eq_right (sub_nonpos.mpr (not_lt.mp h)), mul_zero, mul_zero, sub_zero]

omit [Fintype Ω] in
theorem against_unit (P Q : StdSimplex ℝ Ω) (ω ω' : Ω) : against P Q ω - against P Q ω' ≤ 1 := by
  unfold against
  split_ifs <;> linarith

end Apart

/-! ## §3. The exact margin -/

section Margin

variable {Ω Θ : Type*} [Fintype Ω]

/-- A **fair test** of the claim to know which world is the real one. Whoever claims that it is `θ`
loses `f θ ω` at the outcome `ω`. At most one unit is at stake, and those who say the truth lose
nothing on average. -/
structure FairTest (law : Θ → StdSimplex ℝ Ω) (f : Θ → Ω → ℝ) : Prop where
  unit : ∀ θ ω ω', f θ ω - f θ ω' ≤ 1
  fair : ∀ θ, expected (law θ) (f θ) ≤ 0

/-- **The Best Test**: a blend of the worlds bets against whatever one claims. -/
noncomputable def challenge (law : Θ → StdSimplex ℝ Ω) (m : StdSimplex ℝ Θ) (θ : Θ) : Ω → ℝ :=
  against (blend law m) (law θ)

theorem challenge_fair (law : Θ → StdSimplex ℝ Ω) (m : StdSimplex ℝ Θ) :
    FairTest law (challenge law m) where
  unit _ := against_unit _ _
  fair _ := (against_fair _ _).le

/-- **Whoever Does Not Know Is Caught**: if the blend is at least `d` apart from every world, then
whoever claims to know the world without knowing it loses at least `d` on average in some world,
however they choose what to claim. -/
theorem challenge_catches (law : Θ → StdSimplex ℝ Ω) (m : StdSimplex ℝ Θ) {d : ℝ}
    (hd : ∀ θ, d ≤ apart (blend law m) (law θ)) (μ : StdSimplex ℝ Θ) :
    ∃ θ, d ≤ expected (law θ) fun ω => expected μ fun θ' => challenge law m θ' ω := by
  by_contra! h
  obtain ⟨θ, hθ⟩ := exists_le_expected m fun θ =>
    -expected (law θ) fun ω => expected μ fun θ' => challenge law m θ' ω
  have h1 : expected m (fun θ => expected (law θ) fun ω =>
      expected μ fun θ' => challenge law m θ' ω) < d := by
    have h2 : ∑ θ ∈ m.weights.support, m.weights θ * (expected (law θ) fun ω =>
        expected μ fun θ' => challenge law m θ' ω) < ∑ θ ∈ m.weights.support, m.weights θ * d :=
      Finset.sum_lt_sum_of_nonempty m.support_weights_nonempty fun θ hθ =>
        mul_lt_mul_of_pos_left (h θ)
          ((m.weights_nonneg θ).lt_of_ne' (Finsupp.mem_support_iff.mp hθ))
    exact h2.trans_eq (expected_const m d)
  rw [← expected_blend, expected_comm] at h1
  simp only [challenge, expected_against] at h1
  exact h1.not_ge (le_expected μ hd)

/-- **What a Test Can Show, Exactly**: let `d` be a number. For every fair test, somebody who does
not know the world can choose what to claim so that they lose at most `d` on average in every world,
if and only if every blend of worlds is at most `d` apart from some world. Both are up to any `ε`.
So the largest margin of a test is how far blends of worlds can be from being worlds. -/
theorem margin_iff [Nonempty Θ] (law : Θ → StdSimplex ℝ Ω) (d : ℝ) :
    (∀ f, FairTest law f → ∀ ε > 0, ∃ μ : StdSimplex ℝ Θ, ∀ θ,
        expected (law θ) (fun ω => expected μ fun θ' => f θ' ω) ≤ d + ε) ↔
      ∀ m : StdSimplex ℝ Θ, ∀ ε > 0, ∃ θ, apart (blend law m) (law θ) ≤ d + ε := by
  constructor
  · intro h m ε hε
    by_contra! hfar
    obtain ⟨μ, hμ⟩ := h _ (challenge_fair law m) (ε / 2) (by positivity)
    obtain ⟨θ, hθ⟩ := challenge_catches law m (fun θ => (hfar θ).le) μ
    linarith [hμ θ]
  · intro h f hf
    -- Charge everybody what they expect to lose if they are right.
    let g : Θ → Ω → ℝ := fun θ ω => f θ ω - expected (law θ) (f θ)
    have hg0 : ∀ θ, expected (law θ) (g θ) = 0 := fun θ => by
      simp only [g]
      rw [expected_sub, expected_const, sub_self]
    have hg1 : ∀ θ ω ω', g θ ω - g θ ω' ≤ 1 := fun θ ω ω' => by
      simpa only [g, sub_sub_sub_cancel_right] using hf.unit θ ω ω'
    have hgB : ∀ θ ω, |g θ ω| ≤ 1 := fun θ ω => by
      have h1 := expected_mono (law θ) fun ω' => hg1 θ ω ω'
      have h2 := expected_mono (law θ) fun ω' => hg1 θ ω' ω
      rw [expected_sub, expected_const, expected_const, hg0, sub_zero] at h1
      rw [expected_sub, expected_const, expected_const, hg0, zero_sub] at h2
      exact abs_le.mpr ⟨by linarith, h1⟩
    have key := (promise_iff law hgB d).mpr fun m ε hε => by
      obtain ⟨θ, hθ⟩ := h m ε hε
      refine ⟨θ, ?_⟩
      have h1 := expected_sub_le_apart (blend law m) (law θ) (hg1 θ)
      rw [hg0, sub_zero] at h1
      exact h1.trans hθ
    intro ε hε
    obtain ⟨μ, hμ⟩ := key ε hε
    refine ⟨μ, fun θ => (expected_mono _ fun ω => expected_mono _ fun θ' => ?_).trans (hμ θ)⟩
    simp only [g]
    linarith [hf.fair θ']

theorem expected_join (M : StdSimplex ℝ (StdSimplex ℝ Θ)) (v : Θ → ℝ) :
    expected M.join v = expected M fun m => expected m v := by
  simp only [expected, StdSimplex.weights_join]
  rw [Finsupp.sum_sum_index (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _]
  refine Finsupp.sum_congr fun m _ => ?_
  rw [Finsupp.sum_smul_index fun _ => zero_mul _, Finsupp.mul_sum]
  simp only [mul_assoc]

/-- **Only Definite Claims Can Be Tested**: if one may claim any blend of the worlds, then somebody
who knows nothing can pass every fair test, up to any `ε`. -/
theorem blends_show_nothing [Nonempty Θ] (law : Θ → StdSimplex ℝ Ω)
    {f : StdSimplex ℝ Θ → Ω → ℝ} (hf : FairTest (blend law) f) {ε : ℝ} (hε : 0 < ε) :
    ∃ μ : StdSimplex ℝ (StdSimplex ℝ Θ), ∀ m,
      expected (blend law m) (fun ω => expected μ fun m' => f m' ω) ≤ ε := by
  have h := (margin_iff (blend law) 0).mpr (fun M ε hε => ⟨M.join, ?_⟩) f hf ε hε
  · simpa only [zero_add] using h
  · have h1 : blend (blend law) M = blend law M.join := StdSimplex.ext (Finsupp.ext fun ω => by
      simp only [blend_apply, expected_join])
    have h2 : apart (blend law M.join) (blend law M.join) = 0 := by simp [apart]
    rw [h1, h2]
    linarith

theorem continuous_apart (P : StdSimplex ℝ Ω) : Continuous (apart P) := by
  unfold apart
  exact continuous_finsetSum _ fun ω _ =>
    (continuous_const.sub (StdSimplex.continuous_weights_apply _ ω)).max continuous_const

/-- **When Tests Show Nothing**: suppose that the worlds form a closed set, for example because
there are finitely many of them. Then somebody who does not know the world can pass every fair test,
up to any `ε`, if and only if every blend of worlds is a world. -/
theorem shows_nothing_iff [Nonempty Θ] {law : Θ → StdSimplex ℝ Ω} (hlaw : IsClosed (range law)) :
    (∀ f, FairTest law f → ∀ ε > 0, ∃ μ : StdSimplex ℝ Θ, ∀ θ,
        expected (law θ) (fun ω => expected μ fun θ' => f θ' ω) ≤ ε) ↔
      ∀ m : StdSimplex ℝ Θ, ∃ θ, law θ = blend law m := by
  have h1 := margin_iff law 0
  simp only [zero_add] at h1
  rw [h1]
  refine forall_congr' fun m => ⟨fun h => ?_, fun ⟨θ, hθ⟩ ε hε => ⟨θ, ?_⟩⟩
  · obtain ⟨_, ⟨θ, rfl⟩, hmin⟩ := hlaw.isCompact.exists_isMinOn (range_nonempty law)
      (continuous_apart (blend law m)).continuousOn
    refine ⟨θ, (apart_eq_zero (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_)
      (apart_nonneg _ _))).symm⟩
    obtain ⟨θ', hθ'⟩ := h ε hε
    exact (hmin (mem_range_self θ')).trans (hθ'.trans_eq (zero_add ε).symm)
  · rw [hθ]
    have h2 := apart_add_common (blend law m) (blend law m)
    have h3 : common (blend law m) (blend law m) = 1 := by
      simp only [common, min_self, StdSimplex.total_of_fintype]
    linarith

end Margin

/-! ## §4. If anything may happen, anything can be faked -/

section Faking

variable {O : Type*}

/-- The average of `F` after `n` more rounds, if what is said is drawn by lot with the chances
`say h`, and the next outcome is `next h`. So the outcome may react to all that was said and all
that happened in earlier rounds, but not to the lot that has just been drawn. -/
noncomputable def hedged (say : Record O → StdSimplex ℝ (StdSimplex ℝ O)) (next : Record O → O)
    (F : Record O → ℝ) : ℕ → Record O → ℝ
  | 0, h => F h
  | n + 1, h => expected (say h) fun p => hedged say next F n ((p, next h) :: h)

/-- **Any Record Can Be Faked**: let `F` be any bounded number that can be computed from what was
said and what happened. If the honest and informed have `F ≤ c` on average in every world, then
somebody who knows nothing has `F ≤ c + ε` on average, whatever happens, by drawing what to say by
lot. -/
theorem any_record_can_be_faked [Finite O] [Nonempty O] {F : Record O → ℝ} {T : ℕ} {B c : ℝ}
    (hB : ∀ h, h.length = T → |F h| ≤ B) (hc : ∀ W, honest W F T [] ≤ c) {ε : ℝ} (hε : 0 < ε) :
    ∃ say, ∀ next, hedged say next F T [] ≤ c + ε := by
  cases nonempty_fintype O
  have hδ : 0 < ε / (T + 1) := by positivity
  set δ := ε / (T + 1) with hδdef
  have hM : ∀ h : Record O, h.length = T → F h ≤ B := fun h hT => (abs_le.mp (hB h hT)).2
  have hL : ∀ h : Record O, h.length = T → -B ≤ F h := fun h hT => (abs_le.mp (hB h hT)).1
  have hF := tame_of_le hM
  have hpick : ∀ h : Record O, ∃ μ : StdSimplex ℝ (StdSimplex ℝ O), h.length < T → ∀ o,
      expected μ (fun p => hardest F (T - h.length - 1) ((p, o) :: h)) ≤
        hardest F (T - h.length) h + δ := fun h => by
    by_cases hT : h.length < T
    · obtain ⟨μ, hμ⟩ := (promise_iff (Θ := StdSimplex ℝ O) id
        (v := fun p o => hardest F (T - h.length - 1) ((p, o) :: h)) (B := B)
        (fun p o => abs_le.mpr
          ⟨le_hardest hF hL _ _ (by simp only [List.length_cons]; omega),
            hardest_le hM _ _ (by simp only [List.length_cons]; omega)⟩)
        (hardest F (T - h.length) h)).mpr (fun m ε hε => ⟨blend id m, by
          have h1 := hF.expected_le_hardest (n := T - h.length - 1) (h := h) (by omega) (blend id m)
          rw [show T - h.length - 1 + 1 = T - h.length by omega] at h1
          linarith⟩) δ hδ
      refine ⟨μ, fun _ o => ?_⟩
      have h1 := hμ (.single o)
      rwa [id, expected_single] at h1
    · exact ⟨.single (.single (Classical.arbitrary O)), fun h1 => absurd h1 hT⟩
  choose say hsay using hpick
  have hall : ∀ next n (h : Record O), n + h.length = T →
      hedged say next F n h ≤ hardest F n h + n * δ := fun next n => by
    induction n with
    | zero => exact fun h _ => by simp [hedged, hardest]
    | succ n ih =>
      intro h hT
      have h1 := expected_mono (say h) fun p => ih ((p, next h) :: h)
        (by simp only [List.length_cons]; omega)
      have h2 := hsay h (by omega) (next h)
      rw [show T - h.length - 1 = n by omega, show T - h.length = n + 1 by omega] at h2
      rw [expected_add, expected_const] at h1
      rw [hedged]
      push_cast
      linarith
  refine ⟨say, fun next => (hall next T [] (by simp)).trans
    (add_le_add (hardest_le_of_honest hc) ?_)⟩
  rw [hδdef, mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith

end Faking

/-! ## §5. The same law again and again -/

section Repetition

variable {O Θ : Type*} [Fintype O]

/-- The world in which the law `P` holds in each of `n` rounds. -/
noncomputable def repeated (P : StdSimplex ℝ O) (n : ℕ) : StdSimplex ℝ (Fin n → O) where
  weights := Finsupp.equivFunOnFinite.symm fun ω => ∏ i, P.weights (ω i)
  nonneg ω := Finset.prod_nonneg fun i _ => P.weights_nonneg (ω i)
  total := by
    rw [Finsupp.sum_fintype _ _ fun _ => rfl]
    change ∑ ω : Fin n → O, ∏ i, P.weights (ω i) = 1
    rw [← Fintype.sum_pow, P.total_of_fintype, one_pow]

theorem repeated_apply (P : StdSimplex ℝ O) (n : ℕ) (ω : Fin n → O) :
    (repeated P n).weights ω = ∏ i, P.weights (ω i) := rfl

/-- What two laws have in common dies out if they are repeated. -/
theorem common_repeated_le (P Q : StdSimplex ℝ O) (n : ℕ) :
    common (repeated P n) (repeated Q n) ≤ √(1 - apart P Q ^ 2) ^ n := by
  have h1 : ∑ o, √(P.weights o) * √(Q.weights o) ≤ √(1 - apart P Q ^ 2) := by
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
    simp only [h2]
    refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans_eq ?_
    simp only [Real.sq_sqrt (le_min (P.weights_nonneg _) (Q.weights_nonneg _)),
      Real.sq_sqrt ((P.weights_nonneg _).trans (le_max_left _ _))]
    rw [h3, h4]
    ring
  refine le_trans ?_ (pow_le_pow_left₀ (Finset.sum_nonneg fun o _ => by positivity) h1 n)
  rw [Fintype.sum_pow, common]
  refine Finset.sum_le_sum fun ω _ => ?_
  rw [repeated_apply, repeated_apply, Finset.prod_mul_distrib]
  have h5 : ∀ P : StdSimplex ℝ O,
      ∏ i, P.weights (ω i) = (∏ i, √(P.weights (ω i))) ^ 2 := fun P => by
    rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl fun i _ => (Real.sq_sqrt (P.weights_nonneg _)).symm
  rw [h5 P, h5 Q]
  have h6 : 0 ≤ ∏ i, √(P.weights (ω i)) := Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _
  have h7 : 0 ≤ ∏ i, √(Q.weights (ω i)) := Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _
  rcases le_total (∏ i, √(P.weights (ω i))) (∏ i, √(Q.weights (ω i))) with h | h
  · exact (min_le_left _ _).trans (by nlinarith)
  · exact (min_le_right _ _).trans (by nlinarith)

open Classical in
/-- Every `θ` in `s` has the same chance. -/
noncomputable def evenly (s : Finset Θ) (hs : s.Nonempty) : StdSimplex ℝ Θ where
  weights := Finsupp.onFinset s (fun θ => if θ ∈ s then 1 / (s.card : ℝ) else 0) fun θ h => by
    by_contra h1
    simp [h1] at h
  nonneg θ := by
    simp only [Finsupp.onFinset_apply, Finsupp.coe_zero, Pi.zero_apply]
    split_ifs <;> positivity
  total := by
    rw [Finsupp.onFinset_sum _ fun _ => rfl, Finset.sum_congr rfl fun θ hθ => ite_eq_left hθ,
      Finset.sum_const, nsmul_eq_mul, mul_one_div, div_self]
    exact Nat.cast_ne_zero.mpr hs.card_ne_zero

theorem expected_evenly (s : Finset Θ) (hs : s.Nonempty) (v : Θ → ℝ) :
    expected (evenly s hs) v = ∑ θ ∈ s, 1 / (s.card : ℝ) * v θ := by
  rw [expected, evenly, Finsupp.onFinset_sum _ fun _ => zero_mul _]
  exact Finset.sum_congr rfl fun θ hθ => by rw [ite_eq_left hθ]

/-- **Guessing**: if there are only `k` possible worlds, every blend is at most `1 - 1 / k` apart
from some world. So no test has a larger margin. -/
theorem guessing [Fintype Θ] [Nonempty Θ] (law : Θ → StdSimplex ℝ O) (m : StdSimplex ℝ Θ) :
    ∃ θ, apart (blend law m) (law θ) ≤ 1 - 1 / Fintype.card Θ := by
  obtain ⟨θ, hθ⟩ : ∃ θ, 1 / (Fintype.card Θ : ℝ) ≤ m.weights θ := by
    by_contra! h
    have h1 := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun θ (_ : θ ∈ Finset.univ) => h θ
    rw [m.total_of_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div,
      div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)] at h1
    exact lt_irrefl _ h1
  refine ⟨θ, ?_⟩
  have h2 : m.weights θ ≤ common (blend law m) (law θ) := by
    calc m.weights θ = ∑ o, m.weights θ * (law θ).weights o := by
          rw [← Finset.mul_sum, StdSimplex.total_of_fintype, mul_one]
      _ ≤ _ := Finset.sum_le_sum fun o _ => le_min ?_
          (mul_le_of_le_one_left ((law θ).weights_nonneg o) (m.weights_apply_le_one θ))
    rw [blend_apply, expected_eq_sum]
    exact Finset.single_le_sum (f := fun θ => m.weights θ * (law θ).weights o)
      (fun θ _ => mul_nonneg (m.weights_nonneg θ) ((law θ).weights_nonneg o)) (Finset.mem_univ θ)
  linarith [apart_add_common (blend law m) (law θ)]

/-- An even blend of `k` laws that are far apart, each repeated `n` times, is far from every law
that is repeated `n` times. -/
theorem blend_far (law : Θ → StdSimplex ℝ O) {s : Finset Θ} (hs : s.Nonempty) {δ : ℝ} (hδ : 0 ≤ δ)
    (hfar : ∀ θ ∈ s, ∀ θ' ∈ s, θ ≠ θ' → 2 * δ ≤ apart (law θ) (law θ')) (n : ℕ) (θ₀ : Θ) :
    1 - 1 / (s.card : ℝ) - s.card * √(1 - δ ^ 2) ^ n ≤
      apart (blend (fun θ => repeated (law θ) n) (evenly s hs)) (repeated (law θ₀) n) := by
  classical
  have hk : (1 : ℝ) ≤ s.card := Nat.one_le_cast.mpr hs.card_pos
  set k := (s.card : ℝ)
  set ρ := √(1 - δ ^ 2) ^ n
  have hρ : 0 ≤ ρ := pow_nonneg (Real.sqrt_nonneg _) n
  -- What each part of the blend has in common with the law `θ₀`.
  let t : Θ → ℝ := fun θ =>
    ∑ ω, min (1 / k * (repeated (law θ) n).weights ω) ((repeated (law θ₀) n).weights ω)
  have h1 : common (blend (fun θ => repeated (law θ) n) (evenly s hs)) (repeated (law θ₀) n) ≤
      ∑ θ ∈ s, t θ := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun ω _ => ?_
    rw [blend_apply, expected_evenly]
    have h2 : ∀ u : Finset Θ, ∀ x : Θ → ℝ, (∀ θ, 0 ≤ x θ) → ∀ y : ℝ, 0 ≤ y →
        min (∑ θ ∈ u, x θ) y ≤ ∑ θ ∈ u, min (x θ) y := fun u x hx y hy => by
      induction u using Finset.induction_on with
      | empty => simp [hy]
      | insert a u ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        have h3 : 0 ≤ ∑ θ ∈ u, x θ := Finset.sum_nonneg fun θ _ => hx θ
        refine le_trans ?_ (add_le_add_right ih _)
        rcases le_total (x a) y with h4 | h4
        · rw [min_eq_left h4]
          rcases le_total (∑ θ ∈ u, x θ) y with h5 | h5
          · rw [min_eq_left h5]
            exact min_le_left _ _
          · rw [min_eq_right h5]
            exact (min_le_right _ _).trans (le_add_of_nonneg_left (hx a))
        · rw [min_eq_right h4]
          exact (min_le_right _ _).trans (le_add_of_nonneg_right (le_min h3 hy))
    exact h2 s _ (fun θ => mul_nonneg (by positivity) ((repeated (law θ) n).weights_nonneg ω)) _
      ((repeated (law θ₀) n).weights_nonneg ω)
  have h2 : ∀ θ, t θ ≤ 1 / k := fun θ => by
    calc t θ ≤ ∑ ω, 1 / k * (repeated (law θ) n).weights ω :=
          Finset.sum_le_sum fun ω _ => min_le_left _ _
      _ = 1 / k := by rw [← Finset.mul_sum, StdSimplex.total_of_fintype, mul_one]
  have h3 : ∀ θ, δ ≤ apart (law θ) (law θ₀) → t θ ≤ ρ := fun θ h => by
    calc t θ ≤ common (repeated (law θ) n) (repeated (law θ₀) n) :=
          Finset.sum_le_sum fun ω _ => min_le_min_right _
            (mul_le_of_le_one_left ((repeated (law θ) n).weights_nonneg ω)
              ((div_le_one (by linarith)).mpr hk))
      _ ≤ _ := common_repeated_le _ _ n
      _ ≤ ρ := pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt (by nlinarith)) n
  have h4 : ∑ θ ∈ s, t θ ≤ 1 / k + k * ρ := by
    by_cases hnear : ∃ θ ∈ s, apart (law θ) (law θ₀) < δ
    · obtain ⟨θ, hθ, hlt⟩ := hnear
      rw [← Finset.add_sum_erase s t hθ]
      refine add_le_add (h2 θ) ?_
      calc ∑ θ' ∈ s.erase θ, t θ' ≤ ∑ _θ' ∈ s.erase θ, ρ :=
            Finset.sum_le_sum fun θ' hθ' => h3 θ' (by
              have h5 := hfar θ hθ θ' (Finset.mem_of_mem_erase hθ')
                (Finset.ne_of_mem_erase hθ').symm
              have h6 := apart_triangle (law θ) (law θ₀) (law θ')
              rw [apart_comm (law θ₀)] at h6
              linarith)
        _ ≤ ∑ _θ' ∈ s, ρ :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ => hρ
        _ = k * ρ := by rw [Finset.sum_const, nsmul_eq_mul]
    · push Not at hnear
      calc ∑ θ ∈ s, t θ ≤ ∑ _θ ∈ s, ρ := Finset.sum_le_sum fun θ hθ => h3 θ (hnear θ hθ)
        _ = k * ρ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 1 / k + k * ρ := le_add_of_nonneg_left (by positivity)
  linarith [apart_add_common (blend (fun θ => repeated (law θ) n) (evenly s hs))
    (repeated (law θ₀) n)]

/-- **Repetition Shows**: let the same unknown law hold in each of `n` rounds, and let `k` of the
candidates be pairwise `2 δ` apart. Then there is a fair test on which everybody who does not know
the law loses at least `1 - 1 / k - k √(1 - δ ^ 2) ^ n` on average in some world. By `guessing` no
test can do better than `1 - 1 / k` if these are all candidates. -/
theorem repetition_shows (law : Θ → StdSimplex ℝ O) {s : Finset Θ} (hs : s.Nonempty) {δ : ℝ}
    (hδ : 0 ≤ δ) (hfar : ∀ θ ∈ s, ∀ θ' ∈ s, θ ≠ θ' → 2 * δ ≤ apart (law θ) (law θ')) (n : ℕ) :
    ∃ f, FairTest (fun θ => repeated (law θ) n) f ∧ ∀ μ : StdSimplex ℝ Θ, ∃ θ,
      1 - 1 / (s.card : ℝ) - s.card * √(1 - δ ^ 2) ^ n ≤
        expected (repeated (law θ) n) fun ω => expected μ fun θ' => f θ' ω :=
  ⟨_, challenge_fair _ (evenly s hs), challenge_catches _ _ (blend_far law hs hδ hfar n)⟩

open Filter Topology in
/-- **Knowledge Shows in the End**: let the same unknown law hold in every round, and let there be
infinitely many candidates for it. Then for every `η` and all long enough records there is a fair
test on which everybody who does not know the law loses at least `1 - η` on average in some world.
Those who know it lose nothing on average, and nobody can lose more than `1`. -/
theorem knowledge_shows_in_the_end [Infinite Θ] {law : Θ → StdSimplex ℝ O}
    (hlaw : Function.Injective law) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop, ∃ f, FairTest (fun θ => repeated (law θ) n) f ∧ ∀ μ : StdSimplex ℝ Θ, ∃ θ,
      1 - η ≤ expected (repeated (law θ) n) fun ω => expected μ fun θ' => f θ' ω := by
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt (half_pos hη)
  obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq Θ (j + 1)
  have hsne : s.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨δ, hδ, hfar⟩ : ∃ δ > 0, ∀ θ ∈ s, ∀ θ' ∈ s, θ ≠ θ' →
      2 * δ ≤ apart (law θ) (law θ') := by
    classical
    rcases s.offDiag.eq_empty_or_nonempty with h | h
    · refine ⟨1, one_pos, fun θ hθ θ' hθ' hne => ?_⟩
      have := Finset.mem_offDiag (x := (θ, θ')).mpr ⟨hθ, hθ', hne⟩
      simp [h] at this
    · obtain ⟨x, hx, hmin⟩ := s.offDiag.exists_min_image (fun x => apart (law x.1) (law x.2)) h
      have h1 : 0 < apart (law x.1) (law x.2) := (apart_nonneg _ _).lt_of_ne' fun h0 =>
        (Finset.mem_offDiag.mp hx).2.2 (hlaw (apart_eq_zero h0))
      exact ⟨_, half_pos h1, fun θ hθ θ' hθ' hne =>
        (mul_div_cancel₀ _ two_ne_zero).trans_le
          (hmin (θ, θ') (Finset.mem_offDiag (x := (θ, θ')).mpr ⟨hθ, hθ', hne⟩))⟩
  have hρ : √(1 - δ ^ 2) < 1 := by
    rw [Real.sqrt_lt' one_pos]
    nlinarith
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.sqrt_nonneg _) hρ).const_mul
    (s.card : ℝ)
  rw [mul_zero] at hlim
  filter_upwards [hlim.eventually_lt_const (half_pos hη)] with n hn
  obtain ⟨f, hf, hcatch⟩ := repetition_shows law hsne hδ.le hfar n
  refine ⟨f, hf, fun μ => ?_⟩
  obtain ⟨θ, hθ⟩ := hcatch μ
  refine ⟨θ, le_trans ?_ hθ⟩
  have h2 : 1 / (s.card : ℝ) < η / 2 := by rw [hs]; push_cast; exact hj
  linarith

end Repetition

end Rati.Market

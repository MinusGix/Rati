/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.AnswerCount
import Rati.Learning.DecisionLayers
import RatiSLT.StableRecord
import RatiSLTExamples.Exclusion

/-!
# What has to be saved after an adaptive question?

For a surjective nomination the maximal jointly persistent sets are
the complements of singletons. A negative answer forces that entire
set. Positive answers still matter to users maximizing expected reward.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Exclusion
open Rati.Learning Set Filter BinaryEvidence ProbePlan
open scoped Topology

open Channel JointOverlap DecisionTest Rati.Math
variable {Θ : Type} [Fintype Θ] [Nontrivial Θ] [DecidableEq Θ]
  {k : ℕ} {t : Row k → Θ} {H : ProbePlan} {π : ProbDist Θ ℝ}

def result (t : Row k → Θ) := answered start (questionBit t)

omit [Fintype Θ] [Nontrivial Θ] in
theorem possible (i : Θ) (a : Row k) (b : Bool) :
    0 < result t i (a, b) ↔ b = decide (i = t a) := by
  rw [result, answered, question_apply]
  split
  next h => exact iff_of_true ((start i).law_pos 1 a) h
  next h => exact iff_of_false (lt_irrefl _) h

theorem persists_iff (h : Function.Surjective t) (b : H.Bounded) (g : H.FairGrowth)
    (S : Finset Θ) :
    Persists (records H t) S ↔ S.Nonempty ∧ S.card ≤ Fintype.card Θ - 1 := by
  have l : LimitExperiment (records H t) (result t) :=
    followup_limit start b g (encodes t)
  constructor
  · intro e
    obtain ⟨⟨a, c⟩, q⟩ := (positive _ e.nonempty).mp ((at_limit l).mp e)
    refine ⟨e.nonempty, ?_⟩
    suffices S ≠ Finset.univ by
      have p := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.subset_univ S, this⟩)
      rw [Finset.card_univ] at p
      omega
    rintro rfl
    obtain ⟨i, hi⟩ := exists_ne (t a)
    have p := (possible _ _ _).mp (q i (Finset.mem_univ _))
    have d := (possible _ _ _).mp (q (t a) (Finset.mem_univ _))
    have u : c = false := by simpa [hi] using p
    have v : c = true := by simpa using d
    exact Bool.false_ne_true (u.symm.trans v)
  rintro ⟨e, p⟩
  have l' : S.card < (Finset.univ : Finset Θ).card := by
    rw [Finset.card_univ]
    have := Fintype.card_pos (α := Θ)
    omega
  obtain ⟨v, _, hv⟩ := Finset.exists_mem_notMem_of_card_lt_card l'
  obtain ⟨a, rfl⟩ := h v
  refine (at_limit l).mpr ((positive _ e).mpr ⟨(a, false), fun i r => ?_⟩)
  rw [possible]
  simp [show i ≠ t a from fun m => hv (m ▸ r)]

theorem groups (h : Function.Surjective t) (b : H.Bounded) (g : H.FairGrowth) :
    Nat.card (JointOverlap.Group (records H t)) = Fintype.card Θ := by
  have e : 1 < Fintype.card Θ := Fintype.one_lt_card
  rw [maximal_count (persists_iff h b g) (by omega) (by omega), Nat.choose_symm (by omega),
    Nat.choose_one_right]

/-- One label per candidate is sufficient and necessary, even for
randomized records. -/
theorem choices (h : Function.Surjective t) (b : H.Bounded) (g : H.FairGrowth) (m : ℕ) :
    (∃ G : ∀ n, Channel (Row n) (Fin m) ℝ, Retains (records H t) G) ↔
      Fintype.card Θ ≤ m := by
  have a : Refining (records H t) := record_refining _ _
  rw [JointOverlap.storage_iff a, groups h b g, Fintype.card_fin]

omit [Fintype Θ] [Nontrivial Θ] in
theorem same_pattern (q : missesPairs t) (y z : Row k × Bool) :
    (∀ i, 0 < result t i y ↔ 0 < result t i z) ↔
      (t y.1, y.2) = (t z.1, z.2) := by
  rcases y with ⟨a, u⟩
  rcases z with ⟨b, v⟩
  simp only [possible, Prod.mk.injEq]
  constructor
  · intro e
    obtain ⟨i, h, l⟩ := q (t a) (t b)
    have w := e (t i)
    have w' : u = false ↔ v = false := by simpa [Ne.symm h, Ne.symm l] using w
    obtain rfl : v = u := by cases u <;> cases v <;> simp_all
    refine ⟨?_, rfl⟩
    by_contra d
    have p := e (t a)
    cases v <;> simp [d] at p
  rintro ⟨d, rfl⟩ i
  rw [d]

theorem posteriors (h : Function.Surjective t) (q : missesPairs t) (p : ∀ i, 0 < π i) :
    Fintype.card (Answers (result t) π) = Fintype.card Θ * 2 := by
  let f := fun y : Row k × Bool => (t y.1, y.2)
  have a : Function.Surjective f := by
    rintro ⟨i, b⟩
    obtain ⟨y, rfl⟩ := h i
    exact ⟨(y, b), rfl⟩
  have r (y : Row k × Bool) : ∃ i, 0 < result t i y := by
    rcases y with ⟨a, _ | _⟩
    · obtain ⟨i, e⟩ := exists_ne (t a)
      exact ⟨i, by simp [possible, e]⟩
    exact ⟨t a, by simp [possible]⟩
  have c : ∀ y i j, 0 < result t i y → 0 < result t j y →
      result t i y = result t j y := by
    rintro ⟨v, b⟩ i j d l
    rw [possible] at d l
    change b = questionBit t v i at d
    change b = questionBit t v j at l
    rw [result, answered, question_apply, question_apply, ite_eq_left d, ite_eq_left l]
    rfl
  rw [count_support p f a r c (same_pattern q), Fintype.card_prod, Fintype.card_bool]

theorem values (h : Function.Surjective t) (q : missesPairs t)
    (b : H.Bounded) (g : H.FairGrowth) (m : ℕ) [NeZero m] :
    (∃ G : ∀ n, Channel (Row n) (Fin m) ℝ,
      LimitExperiment (fun n => (G n).comp (records H t n)) (result t)) ↔
      Fintype.card Θ * 2 ≤ m := by
  have l : LimitExperiment (records H t) (result t) :=
    followup_limit start b g (encodes t)
  have p (i : Θ) : 0 < ProbDist.uniform (R := ℝ) i := by rw [ProbDist.uniform_apply]; positivity
  rw [DecisionTest.storage_iff l p, posteriors h q p, Fintype.card_fin]

theorem nominates_all : Function.Surjective nominate := by
  let f : Fin 3 → Row 2 := fun i n => if n = 0 then decide (i = 0) else decide (i = 1)
  have h : ∀ i, nominate (f i) = i := by decide +revert
  exact fun i => ⟨f i, h i⟩

/-- Every learnable finite label is constant. To retain all reliable
choices takes three labels. To retain all values takes six. -/
theorem one_three_six {α : ℝ} (p : α ∈ Ioc (0 : ℝ) (1 / 2)) (m : ℕ) [NeZero m] :
    let K := records (powerPlan α) nominate
    (∀ {A : Type} [Fintype A] [Nonempty A] [DecidableEq A] (f : Fin 3 → A),
      Tendsto (fun n => (K n).deficiency (Channel.ofDet f)) atTop (𝓝 0) ↔
        ∀ i j, f i = f j) ∧
    ((∃ G : ∀ n, Channel (Row n) (Fin m) ℝ, Retains K G) ↔ 3 ≤ m) ∧
    ((∃ G : ∀ n, Channel (Row n) (Fin m) ℝ,
      LimitExperiment (fun n => (G n).comp (K n)) (result nominate)) ↔ 6 ≤ m) := by
  have b := power_bounded p.1.le
  have g := power_fair p.2
  refine ⟨fun f => no_label α f, ?_, ?_⟩
  · simpa using choices nominates_all b g m
  simpa using values nominates_all misses b g m

/-- The same minimum works even if one saved label must settle
almost surely and a future reader has only a fixed table. -/
theorem three_stable {α : ℝ} (p : α ∈ Ioc (0 : ℝ) (1 / 2)) (m : ℕ) :
    let F := plans (powerPlan α) nominate
    let π := ProbDist.uniform (α := Fin 3) (R := ℝ)
    (∃ c : ∀ n, Row n → Fin m, savesStably π F (fun _ => 1) c) ↔ 3 ≤ m := by
  have u (i : Fin 3) : 0 < ProbDist.uniform (R := ℝ) i := by
    rw [ProbDist.uniform_apply]
    positivity
  have q := (stable_size (M := Fin m) (plans (powerPlan α) nominate) (fun _ => 1) u).1
  change _ ↔ Nat.card (JointOverlap.Group (records (powerPlan α) nominate)) ≤ _ at q
  rw [groups nominates_all (power_bounded p.1.le) (power_fair p.2), Fintype.card_fin,
    Fintype.card_fin] at q
  exact q

end Rati.SLT.DiscountProbe.Exclusion

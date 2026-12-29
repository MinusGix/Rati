/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.FollowupAnswers

/-! # Choosing a safe action without identifying the state

Each state forbids just the action with the same name. The first k
fair observations nominate a state. The rest of the record indicates
whether that nomination was correct. A negative answer immediately
provides a safe action, while a positive answer makes every other
action safe.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Exclusion
open Rati.Learning MeasureTheory Set Filter BinaryEvidence ProbePlan Channel Rati.Math
open scoped ENNReal Topology

variable {Θ : Type*} [Fintype Θ] [DecidableEq Θ] {k : ℕ} {t : Row k → Θ}
    {H : ProbePlan} {π : ProbDist Θ ℝ}

def questionBit (t : Row k → Θ) (a : Row k) (i : Θ) : Bool := decide (i = t a)

def amplitude (t : Row k → Θ) (a : Row k) (i : Θ) : ℝ :=
  if questionBit t a i then 1 / 2 else 1 / 4

def safe (i b : Θ) : ℝ := if b = i then 0 else 1

def guess (i b : Θ) : ℝ := if b = i then 1 else 0

def start (_i : Θ) := fixed (fun _ => 0)

def plans (H : ProbePlan) (t : Row k → Θ) := followupFamily start H (amplitude t)

def records (H : ProbePlan) (t : Row k → Θ) := followupRecords start H (amplitude t)

omit [Fintype Θ] in
theorem encodes (t : Row k → Θ) : Encodes (amplitude t) (questionBit t) := by
  intro a i j
  unfold amplitude
  cases questionBit t a i <;> cases questionBit t a j <;> norm_num

omit [Fintype Θ] in
theorem amplitude_bounds (t : Row k → Θ) (a : Row k) (i : Θ) :
    amplitude t a i ∈ Icc (1 / 4 : ℝ) (1 / 2) := by
  unfold amplitude
  split <;> norm_num

omit [Fintype Θ] in
theorem plans_bound_half (hb : H.Bounded) (t : Row k → Θ) (i : Θ) (n : ℕ) (a : Row n) :
    |(plans H t i).pick n a| ≤ 1 / 2 := by
  simp only [plans, followupFamily, followup, start, fixed]
  split
  · next h =>
    rw [abs_mul, abs_of_nonneg (by linarith only [(amplitude_bounds t (initial h a) i).1] :
      0 ≤ amplitude t (initial h a) i)]
    exact (mul_le_of_le_one_left (by linarith only [(amplitude_bounds t (initial h a) i).1])
      (hb _ _)).trans (amplitude_bounds t (initial h a) i).2
  norm_num

omit [Fintype Θ] in
theorem plans_bounded (hb : H.Bounded) (t : Row k → Θ) (i : Θ) :
    (plans H t i).Bounded :=
  fun n a => (plans_bound_half hb t i n a).trans (by norm_num)

omit [Fintype Θ] in
theorem safe_of_ne {i b : Θ} (h : b ≠ i) : stateOptimal safe i b := by
  intro c
  simp only [safe, ite_eq_right h]
  split <;> norm_num

variable [Nontrivial Θ]

omit [Fintype Θ] in
theorem safe_iff {i b : Θ} : stateOptimal safe i b ↔ b ≠ i := by
  refine ⟨fun h he => ?_, safe_of_ne⟩
  obtain ⟨c, hc⟩ := exists_ne i
  have hu := h c
  norm_num [safe, he, hc] at hu

theorem no_safe_choice (hp : ∀ i, 0 < π i) : ¬commonAction π safe := by
  rintro ⟨a, ha⟩
  exact (safe_iff.mp (ha a (hp a))) rfl

theorem safe_compatible (hb : H.Bounded) (hg : H.FairGrowth) (π : ProbDist Θ ℝ)
    (t : Row k → Θ) : compatible π (plans H t) (fun _ => 1) safe := by
  apply (followup_compatible_iff start hb hg (encodes t)).mpr
  intro i hi a
  by_cases h : i = t a
  · obtain ⟨b, hb⟩ := exists_ne (t a)
    refine ⟨b, fun j _ hj => safe_of_ne ?_⟩
    have he : j = t a := by simpa [questionBit, h] using hj.symm
    rwa [he]
  refine ⟨t a, fun j _ hj => safe_of_ne ?_⟩
  have he : j ≠ t a := by simpa [questionBit, h] using hj.symm
  exact he.symm

theorem safe_value (π : ProbDist Θ ℝ) : informedValue π.prob safe = 1 := by
  have ht (i : Θ) : finMax (safe i) = 1 := by
    obtain ⟨a, ha⟩ := exists_ne i
    exact (finMax_le_iff.mpr (safe_of_ne ha)).antisymm (le_finMax _ a)
      |>.trans (by simp [safe, ha])
  simp only [informedValue, ht, mul_one, π.sum_eq_one]

theorem avoid_limit (hb : H.Bounded) (hg : H.FairGrowth) (π : ProbDist Θ ℝ)
    (t : Row k → Θ) :
    Tendsto (fun n => (records H t n).bayesValue π safe) atTop (𝓝 1) := by
  have ht := decision_success_iff.mpr (safe_compatible hb hg π t)
  rwa [safe_value] at ht

/-- Some nomination leaves both of any two states in contention. -/
def missesPairs (t : Row k → Θ) := ∀ i j, ∃ a, i ≠ t a ∧ j ≠ t a

omit [Fintype Θ] [Nontrivial Θ] in
theorem never_separated (H : ProbePlan) (ht : missesPairs t) (i j : Θ) :
    ¬ (plans H t i).actionLaw 1 ⟂ₘ (plans H t j).actionLaw 1 := by
  obtain ⟨a, hi, hj⟩ := ht i j
  intro he
  have hd : ∀ b, amplitude t b i ≠ amplitude t b j := by
    apply (ae_prefix_iff (plans H t i) 1 (fun b => amplitude t b i ≠ amplitude t b j)).mp
    filter_upwards [actionLaw_singular_iff.mp he] with s hs hm
    apply hs
    apply (followup_overlap (start i) (start j) H (fun b => amplitude t b i)
      (fun b => amplitude t b j) s).mpr
    rw [hm]
    exact self_overlap _ _ _
  exact hd a (by simp [amplitude, questionBit, hi, hj])

theorem labels_iff_constant {B : Type*} [Fintype B] [Nonempty B] [DecidableEq B]
    (H : ProbePlan) (ht : missesPairs t) (g : Θ → B) :
    Tendsto (fun n => (records H t n).deficiency (Channel.ofDet g)) atTop (𝓝 0) ↔
      ∀ i j, g i = g j := by
  rw [records, followupRecords, record_recovery_iff]
  refine ⟨fun h i j => Classical.byContradiction fun hn => never_separated H ht i j (h i j hn), ?_⟩
  exact fun h i j hn => (hn (h i j)).elim

end Rati.SLT.DiscountProbe.Exclusion

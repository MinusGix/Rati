/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RatiSLTExamples.SharedLabels
import RatiSLTExamples.FiniteReward

/-!
# A shared sign and two private magnitudes

Two readers observe different demonstrators, each with its own
decay exponent. The common label changes abruptly at the slower
of the two learning rates. Every finite prefix has full support.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.SharedSign
open Rati.Learning Rati.Condensation CommonRecovery Set Filter BinaryEvidence ProbePlan
open scoped Topology

abbrev World := Bool × Bool × Bool

def report (i : Bool) (x : World) : Bool × Bool :=
  (x.1, if i then x.2.2 else x.2.1)

def signal (i : Bool) (x : World) : ℝ := FiniteReward.reward (report i x)

theorem signal_eq (i : Bool) (x y : World) :
    signal i x = signal i y ↔ report i x = report i y := by
  unfold signal
  rcases report i x with ⟨a,b⟩
  rcases report i y with ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> norm_num [FiniteReward.reward, sign]

variable {α : Bool → ℝ}

def plans (α : Bool → ℝ) (i : Bool) (_ : World) := powerPlan (α i)

def evidence (α : Bool → ℝ) (i : Bool) := recordChannel (plans α i) (signal i)

abbrev both : Finset Bool := Finset.univ

theorem finite (α : Bool → ℝ) (n : ℕ) (x y : World) :
    partAt both (fun i => evidence α i n) 0 x = partAt both (fun i => evidence α i n) 0 y :=
  finite_constant both (plans α) signal Finset.univ_nonempty n x y

theorem individual {i : Bool} (h : α i ∈ Icc (0 : ℝ) (1 / 2)) :
    Channel.LimitExperiment (evidence α i) (Channel.ofDet (report i)) :=
  stationary_label_limit (power_bounded h.1) (power_fair h.2) fun x y => (signal_eq i x y).symm

theorem visible_iff (x y : World) :
    part report both x = part report both y ↔ x.1 = y.1 := by
  constructor
  · exact fun e => (universal report both Prod.fst).mpr
      (fun _ _ _ _ h => congrArg (@Prod.fst Bool Bool) h) e
  intro h
  let z : World := (x.1, x.2.1, y.2.2)
  have a : report false x = report false z := rfl
  have b : report true z = report true y := Prod.ext h rfl
  exact (visible report both (Finset.mem_univ false) a).trans
    (visible report both (Finset.mem_univ true) b)

/-- Any question recoverable by both readers depends only on the
sign, and a nonconstant question requires both power sums to diverge. -/
theorem classification (h : ∀ i, 0 ≤ α i) {A : Type} [Fintype A] [Nonempty A] [DecidableEq A]
    (f : World → A) :
    Learns both (evidence α) f ↔
      ∀ x y, f x ≠ f y → x.1 ≠ y.1 ∧ ∀ i, α i ≤ 1/2 := by
  have q (i : Bool) :
      Tendsto (fun n => (evidence α i n).deficiency (Channel.ofDet f)) atTop (𝓝 0) ↔
        ∀ x y, f x ≠ f y → report i x ≠ report i y ∧ α i ≤ 1/2 := by
    simpa only [mul_one, evidence, show plans α i = (fun _ => powerPlan (α i)) from rfl,
      ne_eq, signal_eq] using
      (power_recovery_iff (x := signal i) (y := fun _ => 1) (f := f) (h i))
  constructor
  · intro a x y b
    refine ⟨fun e => b ?_, fun i => ((q i).mp (a i (Finset.mem_univ i)) x y b).2⟩
    have l : Function.FactorsThrough f (part report both) := by
      apply (universal _ _ _).mpr
      intro i k v w d
      exact by_contra fun r => ((q i).mp (a i k) v w r).1 d
    exact l ((visible_iff _ _).mpr e)
  intro a i _
  apply (q i).mpr
  exact fun x y b => ⟨fun e => (a x y b).1 (congrArg (@Prod.fst Bool Bool) e), (a x y b).2 i⟩

theorem common (h : ∀ i, α i ∈ Icc (0 : ℝ) (1 / 2)) (x y : World) :
    learnablePart both (evidence α) x = learnablePart both (evidence α) y ↔ x.1 = y.1 := by
  rw [of_limits both (evidence α) report (fun _ _ => record_refining _ _)
    (fun i _ => individual (h i)), visible_iff]

theorem collapses (h : ∀ i, 0 ≤ α i) {i : Bool} (k : 1 / 2 < α i) (x y : World) :
    learnablePart both (evidence α) x = learnablePart both (evidence α) y := by
  classical
  by_contra e
  exact k.not_ge (((classification h _).mp (learns both (evidence α)) x y e).2 i)

end Rati.SLT.DiscountProbe.SharedSign

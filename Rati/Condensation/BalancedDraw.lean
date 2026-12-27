/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.IsolatedDraw

/-!
# Removing dependence on individual inputs by sampling distinct locations
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal
open Real Set Function Rati.Learning

variable {E D F : Type} [Fintype E] [Fintype D] [Fintype F]
    {μ : Law E} {κ : Law D} {ν : Law F} {n m t : ℕ}
    {u : (Fin m → E) → ℝ} {f : (Fin m → E) → D}

/-- The statistic has mean zero and is uncorrelated with
every additive count. The test is the same at all positions. -/
structure CountCentered (μ : Law E) (u : (Fin m → E) → ℝ) : Prop where
  mean : (μ.iid m).p.expect u = 0
  total : ∀ v : E → ℝ, ∑ i : Fin m, (μ.iid m).p.expect (fun w => u w * v (w i)) = 0

def BalancedDraw (μ : Law E) (κ : Law D) (f : (Fin m → E) → D) :=
  ∀ d, CountCentered μ (fun w => hit d (f w) - κ.p d)

/-- A seed selects distinct input locations for the slots of
the rule. Each slot is assigned the same distribution on locations. -/
structure Selection (ν : Law F) (m n : ℕ) where
  index : F → Fin m → Fin n
  inj : ∀ z, Injective (index z)
  law : Fin n → ℝ
  mass : ∀ i a, ν.mass (fun z => index z i) a = law a

theorem centered_empty (a : (μ.iid m).p.expect u = 0) : Centered (fun _ => μ) 0 u := by
  intro s l v h
  obtain ⟨w⟩ := (μ.iid m).nonempty
  have e : s = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero l)
  have r : v = fun _ => v w := funext fun _ => h (by simp [e])
  rw [r,tensor_const,ProbDist.expect_mul_const,a,zero_mul]

theorem centered_single (b : (μ.iid m).p.expect u = 0)
    (h : ∀ (i : Fin m) (v : E → ℝ), (μ.iid m).p.expect (fun w => u w * v (w i)) = 0) :
    Centered (fun _ => μ) 1 u := by
  intro s l v a
  rcases s.eq_empty_or_nonempty with e | ⟨i,y⟩
  · exact centered_empty b (by simp [e]) v a
  obtain ⟨w⟩ := (μ.iid m).nonempty
  have p : v = fun x => v (update w i (x i)) := by
    funext x
    apply a
    intro j z
    rw [Finset.card_le_one.mp l j z i y,update_self]
  rw [p]
  exact h i (fun e => v (update w i e))

theorem CountCentered.test (b : CountCentered μ u)
    {j : Fin m → Fin n} (l : Injective j) (a : Fin n) (v : E → ℝ) :
    (μ.iid n).p.expect (fun w => u (view j w) * v (w a)) =
      ∑ i, hit a (j i) * (μ.iid m).p.expect (fun w => u w * v (w i)) := by
  by_cases e : ∃ i, j i = a
  · obtain ⟨i,rfl⟩ := e
    rw [Finset.sum_eq_single i]
    · simp only [hit,ite_true,one_mul]
      exact (tensor_view (fun _ => μ) l).expect (fun w => u w * v (w i))
    · exact fun k _ y => by simp [hit,l.ne y]
    simp
  push Not at e
  have c : touched j {a} = ∅ := by ext; simp [e]
  have y : Uses {a} (fun w : Fin n → E => v (w a)) :=
    fun _ _ h => congrArg _ (h _ (by simp))
  rw [(centered_empty b.mean).overlap l y (by simp [c])]
  simp [hit,e]

theorem Selection.average (s : Selection ν m n) (b : CountCentered μ u)
    (a : Fin n) (v : E → ℝ) :
    ν.p.expect (fun z => (μ.iid n).p.expect (fun w =>
      u (view (s.index z) w) * v (w a))) = 0 := by
  simp_rw [fun z => b.test (s.inj z) a v]
  rw [ProbDist.expect]
  simp only [Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm]
  have k (i : Fin m) : ∑ z, ν.p z * hit a (s.index z i) = s.law a := by
    rw [← s.mass i a]
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases e : s.index z i = a <;> simp [hit,e]
  simp_rw [← Finset.sum_mul, k, ← Finset.mul_sum, b.total, mul_zero]

end Rati.Condensation.Law.Marginal

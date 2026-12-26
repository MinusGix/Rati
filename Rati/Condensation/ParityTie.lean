/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityModel
import Rati.Condensation.BinaryRecord

/-! # Shared parity with a randomized tie on disagreements -/

noncomputable section
namespace Rati.Condensation.NoisyParity
open Rati.Learning TwoReader

def tie (w : World) (coin : Bool) : Bool :=
  if left w = right w then left w else coin

def chance (q : ℝ) (w : World) : ℝ :=
  if left w = right w then (if left w then 1 else 0) else q

/-- Deterministic AND is q = 0. A strict interior bias needs an extension. -/
structure TieLaw (n : Noise) (q : ℝ) {E : Type} [Fintype E] (μ : Law E)
    (π : E → World) (s : E → Bool) : Prop where
  push : μ.Push n.law π
  moment : ∀ f : World → ℝ,
    μ.p.expect (fun e => if s e then f (π e) else 0) =
      n.law.p.expect (fun w => chance q w * f w)

namespace Noise
variable (n : Noise)

theorem and_law : TieLaw n 0 n.law id (fun w => tie w false) := by
  refine ⟨n.law.push_id, fun f => n.law.p.expect_congr fun w => ?_⟩
  unfold tie chance
  split <;> simp [ite_mul]

theorem randomized (q : ℝ) (hq : 0 < q) (hu : q < 1) :
    ∃ μ : Law (World × Bool), TieLaw n q μ Prod.fst (fun w => tie w.1 w.2) := by
  let p := fun w : World × Bool => n.law.p w.1 * (if w.2 then q else 1 - q)
  have pos (w : World × Bool) : 0 < p w := by
    apply mul_pos (n.law.pos _)
    split <;> linarith
  have row (w : World) : p (w,true) + p (w,false) = n.law.p w := by
    simp only [p, ↓reduceIte, Bool.false_eq_true]
    ring
  have sum : ∑ w, p w = 1 := by
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, row, n.law.p.sum_eq_one]
  let μ : Law (World × Bool) := ⟨⟨p, fun w => (pos w).le, sum⟩, pos⟩
  refine ⟨μ, ?_, ?_⟩
  · intro w
    rw [Law.mass, Fintype.sum_prod_type]
    simp [μ, row]
  · intro f
    rw [ProbDist.expect, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro w _
    rw [Fintype.sum_bool]
    by_cases h : left w = right w <;>
      simp only [μ, p, tie, chance, h, ↓reduceIte, Bool.false_eq_true] <;>
      (try split_ifs) <;> ring

theorem genuinely_random :
    ¬ Function.FactorsThrough (fun w : World × Bool => tie w.1 w.2) Prod.fst := by
  let w : World := ((false,false),(false,true))
  intro h
  exact Bool.false_ne_true (h (a := (w,false)) (b := (w,true)) rfl)

theorem binary_eq : n.binaryEntropy = Real.binEntropy n.p := by
  simp only [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, binaryEntropy]
  ring

theorem info_eq : info n.law obs = Real.log 2 - n.binaryEntropy := by
  have a := accounting n.law slots
  rw [score_left, score_total, shared_entropy] at a
  change n.law.H Prod.fst + n.law.H Prod.snd - n.law.joint obs Finset.univ = _
  linarith only [a, n.score_right]

end Noise

variable {n : Noise} {E : Type} [Fintype E] {q : ℝ} {μ : Law E} {π : E → World} {s : E → Bool}

def reportRate (p q : ℝ) (a : Report) :=
  if bit a then 1 - p * (1 - q) else p * q

def sideCost (p q : ℝ) :=
  (Real.binEntropy (p * q) + Real.binEntropy (p * (1 - q))) / 2

def tieCost (p q : ℝ) :=
  max (sideCost p q)
    (Real.log 2 - Real.binEntropy p + 2 * sideCost p q -
      Real.binEntropy ((1 - p) / 2 + p * q))

namespace TieLaw

theorem mass (h : TieLaw n q μ π s) : μ.mass s true = (1 - n.p) / 2 + n.p * q := by
  have c := h.moment (fun _ => 1)
  have eq : μ.mass s true = n.law.p.expect (chance q) := by
    simp only [mul_one] at c
    rw [← c]
    apply Finset.sum_congr rfl
    intro w _
    by_cases e : s w = true <;> simp [e]
  rw [eq]
  norm_num [ProbDist.expect, Noise.law, Noise.weight, chance, left, right, bit,
    Fintype.sum_prod_type, Fintype.sum_bool]
  ring

theorem conditional (h : TieLaw n q μ π s) (i : Bool) :
    μ.given s (obs i ∘ π) = sideCost n.p q := by
  have marginal (a : Report) : μ.mass (obs i ∘ π) a = 1 / 4 := by
    rw [h.push.mass]
    cases i
    · exact n.left_mass _
    · exact n.right_mass _
  have joint (a : Report) : μ.mass (fun w => (s w, (obs i ∘ π) w)) (true,a) =
      μ.mass (obs i ∘ π) a * reportRate n.p q a := by
    rw [marginal]
    have c := h.moment (fun w => if obs i w = a then 1 else 0)
    have eq : μ.mass (fun w => (s w, (obs i ∘ π) w)) (true,a) =
        n.law.p.expect (fun w => chance q w * (if obs i w = a then 1 else 0)) := by
      rw [← c]
      apply Finset.sum_congr rfl
      intro w _
      by_cases e : obs i (π w) = a <;> by_cases he : s w = true <;> simp [e, he]
    rw [eq]
    rcases a with ⟨a,b⟩
    cases i <;> cases a <;> cases b <;>
      norm_num [ProbDist.expect, Noise.law, Noise.weight, chance, left, right, bit,
        obs, reportRate, Fintype.sum_prod_type, Fintype.sum_bool] <;> ring
  rw [μ.given_binary s _ _ joint]
  simp [marginal, Fintype.sum_prod_type, reportRate, bit, sideCost]
  ring

theorem cost (h : TieLaw n q μ π s) :
    worst μ (fun i => obs i ∘ π) (raw (fun i => obs i ∘ π) s) = tieCost n.p q := by
  have same : info μ (fun i => obs i ∘ π) = info n.law obs := by
    unfold info
    rw [h.push.H, h.push.H, h.push.joint]
  rw [raw_worst, objective, same, h.conditional, h.conditional, max_self,
    Law.H_binary, h.mass, n.info_eq, n.binary_eq]
  unfold tieCost
  congr 1
  ring

end TieLaw
end Rati.Condensation.NoisyParity

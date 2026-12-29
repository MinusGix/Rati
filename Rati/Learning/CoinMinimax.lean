/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.CoinTangent

/-!
# Exact worst-case square error for a coin

The rule with half a square root of n extra successes and
failures has constant risk. At some interior bias, every other
rule incurs exactly this risk plus the expected square of its
difference from the rule. This proves uniqueness on full words.
-/

noncomputable section
namespace Rati.Learning.CoinRisk
open Set Real Filter Topology ProbDist CountSimulation

variable {n : ℕ}

def rule (w : Word n) := smooth (√n/2) (√n/2) w

def price (n : ℕ) := 1 / (4 * (1+√n)^2)

theorem equalizer (Q : ProbDist Bool ℝ) (hn : 0 < n) :
    loss Q (rule (n:=n)) = price n := by
  have he : rule (n:=n) = centered (1/2) := by
    funext w
    unfold rule centered
    rw [show (1:ℝ)-1/2 = 1/2 by norm_num,mul_one_div]
  rw [he,price,eq_div_iff (by positivity)]
  linarith only [tangent Q hn (1/2)]

theorem unique (hn : 0 < n) (f : Word n → ℝ) :
    (∀ Q, loss Q f ≤ price n) ↔ f = rule := by
  refine ⟨fun h => ?_,by rintro rfl; exact fun Q => (equalizer Q hn).le⟩
  by_contra he
  have hp : 0 < √(n:ℝ)/2 := by positivity
  obtain ⟨Q,_,hlt⟩ := strict hp hp (show f ≠ smooth _ _ from he)
  exact hlt.not_ge ((h Q).trans_eq (equalizer Q hn).symm)

theorem sharp (hn : 0 < n) :
    IsLeast {r : ℝ | ∃ f : Word n → ℝ, ∀ Q, loss Q f ≤ r} (price n) := by
  refine ⟨⟨rule,fun Q => (equalizer Q hn).le⟩,?_⟩
  rintro r ⟨f,h⟩
  by_contra! hl
  have he := (unique hn f).mp (fun Q => (h Q).trans hl.le)
  rw [he] at h
  exact hl.not_ge ((equalizer (dirac false) hn).symm.le.trans (h _))

end Rati.Learning.CoinRisk

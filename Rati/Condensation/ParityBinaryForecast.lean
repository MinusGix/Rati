/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityBinaryBayes
import Rati.Condensation.ParityBinaryTies

/-!
# Forecasts from each optimal common binary record

The table allows two losses at once. Each user may choose its own
rule, or a single prediction must serve both users. The latter has
an exact minimax and average error, attained by the same rule.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Binary
open Real Set Priority.Diagonal TwoReader

variable {n : Noise} {μ : Law Bool} {E S : Type} [Fintype E]
    {ρ : Law E} {proj : E → World Bool Bool} {s : E → S}
    {i : Report} {m : Mode} {b : Bool}

/-- One prediction achieves the same error on either bit and
no prediction has a smaller sum of the two errors. -/
def CommonRule (ρ : Law E) (proj : E → World Bool Bool) (s : E → S) (e : ℝ) :=
  (∃ d, ∀ j, ρ.error (parity j ∘ proj) s d = e) ∧
  ∀ f, 2 * e ≤ ρ.error (parity false ∘ proj) s f + ρ.error (parity true ∘ proj) s f

theorem CommonRule.predicts_iff {e : ℝ} {u : Bool → ℝ} (a : CommonRule ρ proj s e)
    (h : ρ.BayesErrors (fun j => parity j ∘ proj) s u) :
    ρ.Predicts (fun j => parity j ∘ proj) s u ↔ ∀ j, u j = e := by
  obtain ⟨⟨d,k⟩,low⟩ := a
  have le (j : Bool) : u j ≤ e := (h j).2 ⟨d,k j⟩
  constructor
  · rintro ⟨f,hf⟩
    have c := low f
    rw [(hf false).1,(hf true).1] at c
    intro j
    cases j <;> linarith only [c,le false,le true]
  intro eq
  exact ⟨d,fun j => ⟨(k j).trans (eq j).symm,fun f => (h j).2 ⟨f,rfl⟩⟩⟩

variable (high : crossing.p ≤ n.p) (push : ρ.Push (law n μ μ) proj)
    (face : μ.p i.2 = bias n)
    (same : ∀ w z, s w = s z ↔ announce i m (turn b (proj w)) = announce i m (turn b (proj z)))
include push face same high

/-- Every error budget for a common prediction, including the
price of choosing a side on a disagreement label. -/
theorem frontier : ρ.ErrorFrontier (fun j => parity j ∘ proj) s
    (fun j => forecast n m (j ^^ b)) (conflict n m) := by
  have k := (frontier_raw face high m).pull (push.comp (turn_push n μ b))
  have a := (k.same (t := s) (fun w z => (same w z).symm)).reindex b
  have e : (fun j => parity (j ^^ b) ∘ (turn b ∘ proj)) =
      fun j => parity j ∘ proj := by
    funext j w
    cases b <;> cases j <;> rfl
  rw [e] at a
  exact a

theorem errors :
    ρ.BayesErrors (fun j => parity j ∘ proj) s (fun j => forecast n m (j ^^ b)) :=
  (frontier high push face same).errors

theorem common : CommonRule ρ proj s (baseError n.p (bias n)) := by
  have k := frontier high push face same
  obtain ⟨d,u⟩ := k.attain b
  constructor
  · refine ⟨d,fun j => (u j).trans ?_⟩
    cases b <;> cases m <;> cases j <;> simp [Law.favor,forecast,conflict]
  intro f
  apply le_trans _ (k.sum.2 ⟨f,rfl⟩)
  cases b <;> cases m <;> simp [forecast,conflict] <;> linarith

/-- Only the disagreement split precludes a simultaneous Bayes rule. -/
theorem simultaneous_iff :
    ρ.Predicts (fun j => parity j ∘ proj) s (fun j => forecast n m (j ^^ b)) ↔ m ≠ .opposite := by
  rw [(frontier high push face same).predicts_iff]
  simp [conflict,(bonus_pos n).ne']

end Rati.Condensation.NoisyParity.Masks.Binary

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

theorem errors :
    ρ.BayesErrors (fun j => parity j ∘ proj) s (fun j => forecast n m (j ^^ b)) := by
  have k := (bayes face high m).pull (push.comp (turn_push n μ b))
  have e := k.same (t := s) (fun w z => (same w z).symm)
  intro j
  cases b <;> cases j
  · exact e false
  · exact e true
  · exact e true
  exact e false

theorem common : CommonRule ρ proj s (baseError n.p (bias n)) := by
  let f := announce i m ∘ (turn b ∘ proj)
  let x := fun j => parity j ∘ proj
  have a : Function.FactorsThrough f s := fun w z => (same w z).mp
  have c : Function.FactorsThrough s f := fun w z => (same w z).mpr
  have h (j : Bool) (d : Bool × Bool → Bool) :
      ρ.error (x j) f d = (law n μ μ).error (parity (j ^^ b)) (announce i m) d := by
    rw [← (push.comp (turn_push n μ b)).error]
    cases b <;> cases j <;> rfl
  constructor
  · obtain ⟨d,u⟩ := Law.change_decoder (μ := ρ) (x := x) a (guess i.1 .priority false)
    exact ⟨d,fun j => (u j).trans ((h _ _).trans (common_error face m _))⟩
  intro d
  obtain ⟨g,w⟩ := Law.change_decoder (μ := ρ) (x := x) c d
  change _ ≤ ρ.error (x false) s d + ρ.error (x true) s d
  rw [← w,← w,h,h]
  cases b
  · exact one_rule face high m g
  rw [add_comm]
  exact one_rule face high m g

/-- Only the disagreement split precludes a simultaneous Bayes rule. -/
theorem simultaneous_iff :
    ρ.Predicts (fun j => parity j ∘ proj) s (fun j => forecast n m (j ^^ b)) ↔ m ≠ .opposite := by
  rw [(common high push face same).predicts_iff (errors high push face same)]
  cases m <;> cases b <;> simp [Bool.forall_bool,forecast,(bonus_pos n).ne']

end Rati.Condensation.NoisyParity.Masks.Binary

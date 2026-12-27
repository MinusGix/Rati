/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.SourceProjection
import Rati.Condensation.ExactFrontier

/-!
# An exact chain rule for the price of a public observation

Collapse any states the two reports cannot distinguish.
The cost is the price of the averaged observation on the smaller
source plus the conditional information lost in the collapse.
A minimizing forecast contains no further information about the
discarded state once the label and projected state are known.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

variable {E Z G F B X D : Type} [Fintype E] [Fintype Z] [Fintype G] [Fintype F] [Fintype D]
    {μ : Law E} {ρ : Law Z} {ω : Law G} {ν : Law F}
    {r : Z → E} {u : G → Z} {t : G → D} {x : Bool → E → X} {v : ℝ}

theorem dominated_projection (x : Bool → E → X) (p : ρ.Push μ r) (h : ω.Push ρ u)
    (t : G → D) :
    Dominated ρ (fun i => x i ∘ r) (h.observe t) v ↔
      Dominated μ x ((h.comp p).observe t) (v - extra ω u r t) :=
  ⟨Dominated.project p h,fun b => by simpa using b.lift p h⟩

variable [Nonempty D]

theorem exact_projection (x : Bool → E → X) (p : ρ.Push μ r) (h : ω.Push ρ u) (t : G → D) :
    ExactAt ρ (fun i => x i ∘ r) (h.observe t) v ↔
      ExactAt μ x ((h.comp p).observe t) (v - extra ω u r t) := by
  rw [exact_iff_dominated,exact_iff_dominated,dominated_projection x p h t]

theorem price_projection (x : Bool → E → X) (p : ρ.Push μ r) (h : ω.Push ρ u) (t : G → D) :
    minimumPrice ρ (fun i => x i ∘ r) (h.observe t) 0 =
      minimumPrice μ x ((h.comp p).observe t) 0 + extra ω u r t := by
  apply le_antisymm
  · rw [price_exact,exact_projection x p h t,add_sub_cancel_right,← price_exact]
  rw [← le_sub_iff_add_le,price_exact,← exact_projection x p h t,← price_exact]

/-- Any avoidable dependence of the forecast on the fine state
is paid for in full, above the optimal price of the label. -/
theorem projection_loss [Finite B] (x : Bool → E → X) (p : ρ.Push μ r) (h : ω.Push ρ u)
    {q : G → B} (d : Function.FactorsThrough t q) :
    minimumPrice ρ (fun i => x i ∘ r) (h.observe t) 0 +
      (ω.given q (fun w => (t w,r (u w))) - ω.given q (fun w => (t w,u w))) ≤
      price (fun i => x i ∘ r) h q := by
  have a : minimumPrice μ x ((h.comp p).observe t) 0 ≤ price x (h.comp p) q :=
    price_exact.mpr (of_read _ le_rfl d).exactAt
  rw [price_projection x p,split_price _ p _ d]
  exact add_le_add (add_le_add a le_rfl) le_rfl

theorem projection_tight [Finite B] (x : Bool → E → X) (p : ρ.Push μ r) (h : ω.Push ρ u)
    {q : G → B} (d : Function.FactorsThrough t q)
    (c : price (fun i => x i ∘ r) h q =
      minimumPrice ρ (fun i => x i ∘ r) (h.observe t) 0) (w : G) :
    ω.posterior q (fun a => (t a,u a)) (t w,u w) =
      ω.posterior q (fun a => (t a,r (u a))) (t w,r (u w)) := by
  have l : Function.FactorsThrough (fun a => (t a,r (u a))) (fun a => (t a,u a)) :=
    fun _ _ e => congrArg (Prod.map id r) e
  have k := projection_loss x p h d
  rw [c] at k
  exact funext ((ω.given_eq_iff_posterior q l).mp
    (le_antisymm (ω.given_le _ l) (by linarith only [k])) w)

end Rati.Condensation.TwoReader.Experiment

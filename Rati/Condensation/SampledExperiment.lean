/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ConditionalExperiment
import Rati.Condensation.BlockDecision

/-!
# Two experiments at a uniformly sampled position
-/

noncomputable section
namespace Rati.Condensation.Law.Push
open Real Set Rati.Learning

open TwoReader

variable {E F S X A : Type} [Fintype E] [Fintype F] [Fintype S]
  {k : ℕ} [NeZero k] {μ : Law E} {ν : Law F} {z : F → Fin k → E}
  (h : ν.Push (μ.iid k) z)

include h in
theorem atPosition :
    (ν.prod (position k)).Push μ (fun w => z w.1 w.2) :=
  ν.sample_push (fun i a => z a i) (fun i => h.comp (μ.iid_at k i))

/-- The whole shared message and the sampled position. The input
of this experiment is just the source state at that position. -/
def withIndex (s : F → S) : Channel E (S × Fin k) ℝ :=
  h.atPosition.observe (fun w => (s w.1,w.2))

/-- The observer also sees both reports at all earlier positions. -/
def withPast [Fintype X] (x : Bool → E → X) (s : F → S) :
    Channel E ((S × (Fin k → Option (X × X))) × Fin k) ℝ :=
  h.atPosition.observe (sampledHistory (fun i w => reports x (z w i)) s)

theorem forget_past [Fintype X] (x : Bool → E → X) (s : F → S) :
    (h.withPast x s).BlackwellDominates (h.withIndex s) :=
  ⟨_,h.atPosition.observe_map (sampledHistory (fun i w => reports x (z w i)) s)
    (fun a => (a.1.1,a.2))⟩

theorem withIndex_payoff (s : F → S) (u : E → A → ℝ) (d : S × Fin k → A) :
    k * (h.withIndex s).payoff (Channel.weighted μ.p u) d =
      ν.p.expect (fun a => ∑ i, u (z a i) (d (s a,i))) := by
  rw [withIndex,h.atPosition.observe_weighted]
  exact sampled_expect ν (fun a i => u (z a i) (d (s a,i)))

theorem withIndex_test (x : Bool → E → X) (s : F → S) (u : X × X → A → ℝ)
    (d : S → Fin k → A) :
    k * (h.withIndex s).payoff (Channel.weighted μ.p (u ∘ reports x)) (Function.uncurry d) =
      testLoss x ν z s d u :=
  h.withIndex_payoff s _ _

open Classical in
/-- Equality for every additive test identifies the conditional
experiment itself. The decoding rule is fixed before testing. -/
theorem withIndex_map [Fintype A] [DecidableEq A] {G : Type} [Fintype G] {ρ : Law G} {p : G → E}
    (w : ρ.Push μ p) (s : F → S) (d : S × Fin k → A) (q : G → A)
    (e : ∀ u : E → A → ℝ, ν.p.expect (fun a => ∑ i, u (z a i) (d (s a,i))) =
      k * ρ.p.expect (fun a => u (p a) (q a))) :
    (Channel.ofDet d).comp (h.withIndex s) = w.observe q := by
  classical
  have b := h.atPosition.observe_map (fun w => (s w.1,w.2)) d
  rw [Subsingleton.elim (fun a b : A => Classical.propDecidable (a = b))
    (inferInstance : DecidableEq A)] at b
  rw [withIndex,b]
  ext x y
  rw [h.atPosition.observe_apply,w.observe_apply]
  congr 1
  let u (a : E) (b : A) : ℝ := if (a,b) = (x,y) then 1 else 0
  have a := (sampled_expect ν (fun a i => u (z a i) (d (s a,i)))).trans (e u)
  have r := mul_left_cancel₀ (show (k:ℝ) ≠ 0 by exact_mod_cast NeZero.ne k) a
  simpa [u,ProbDist.expect,mul_ite,Law.mass] using r

end Rati.Condensation.Law.Push

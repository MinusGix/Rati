/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.MeanCover
import Rati.Condensation.DeterministicObservation
import Rati.Condensation.SampledExperiment

/-!
# Keeping an experiment at a random position of a dependent word

The public query is just a uniform index. An additive comparison
of every state and label pair determines the entire observation
channel at that position.
-/

noncomputable section
namespace Rati.Condensation.Law
open Real Set Rati.Learning Function

open TwoReader
variable {E D F B : Type} [Fintype E] [Fintype D] [Fintype F] [Fintype B]
    {n : ℕ} {ρ : Law D} {μ : Law E} {ν : Law F} {p : F → E} {u : D → Fin n → E}
variable [NeZero n]

theorem MeanLetters.position (a : MeanLetters ρ u μ) :
    (ρ.prod (Law.position n)).Push μ (fun w => u w.1 w.2) := by
  classical
  intro e
  let l (v : E) := if v = e then (1:ℝ) else 0
  have b := (sampled_expect ρ (fun w i => l (u w i))).trans (a l)
  have k := mul_left_cancel₀ (Nat.cast_pos.mpr (NeZero.pos n) : 0 < (n : ℝ)).ne' b
  simpa [Law.mass,l,ProbDist.expect,mul_ite] using k

theorem MeanLetters.readout (a : MeanLetters ρ u μ) (h : ν.Push μ p) (q : F → B)
    {G S : Type} [Fintype G] [Fintype S] {ξ : Law G} {z : G → D}
    (k : ξ.Push ρ z) (s : G → S) (read : S × Fin n → B)
    (align : ∀ loss : E → B → ℝ,
      ξ.p.expect (fun w => ∑ i, loss (u (z w) i) (read (s w,i))) =
        n * ν.p.expect (fun w => loss (p w) (q w))) :
    (k.queried a.position s).BlackwellDominates (h.observe q) := by
  classical
  let g := (k.prod_right (Law.position n)).comp a.position
  have l := g.observe_map (fun w => (s w.1,w.2)) read
  refine ⟨_,l.trans ?_⟩
  ext e b
  rw [g.observe_apply,h.observe_apply]
  congr 1
  let loss (t : E) (c : B) := if (t,c) = (e,b) then (1:ℝ) else 0
  have eq := (sampled_expect ξ (fun w i => loss (u (z w) i) (read (s w,i)))).trans
    (align loss)
  have y := mul_left_cancel₀ (Nat.cast_pos.mpr (NeZero.pos n) : 0 < (n : ℝ)).ne' eq
  simpa [loss,ProbDist.expect,Law.mass,mul_ite] using y

/-- The storage charge and private guarantees hold for any finite
family of reports. The decoder for the reference may randomize. -/
theorem MeanLetters.publish (a : MeanLetters ρ u μ) (h : ν.Push μ p) (q : F → B)
    {J : Type} [Fintype J] {X : J → Type} (x : (i : J) → E → X i)
    {Y : Type} [Fintype Y] {K : Channel E Y ℝ} (d : (h.observe q).BlackwellDominates K) :
    ∃ f : D → (Fin n → B) ⊕ D,
      ρ.H f ≤ n * (μ.H id - ν.given p q) + overhead (Fintype.card F) (Fintype.card B) n +
        announcementCost (Fintype.card J) (Fintype.card E) (Fintype.card Y) ∧
      (∀ i, ρ.given (word n (x i) ∘ u) f ≤ n * ν.given (x i ∘ p) q) ∧
      (ρ.push_id.queried a.position f).BlackwellDominates K := by
  obtain ⟨G,_,ξ,z,s,k,l,r,tests⟩ := a.cover h q
  have w := a.readout h q k s (fun v => v.1 v.2) tests
  obtain ⟨f,b,c,e⟩ := k.deterministic_observation a.position s
    (fun i => word n (x i) ∘ u) (w.trans d)
  exact ⟨f,b.trans (add_le_add l le_rfl),fun i => (c i).trans (r _),e⟩

end Rati.Condensation.Law

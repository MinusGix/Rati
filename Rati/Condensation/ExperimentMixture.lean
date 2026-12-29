/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.ExperimentAccounts
import Rati.Condensation.TaggedSignals
import Rati.Condensation.BlockPinning
import Rati.Learning.DesignComparison

/-!
# Convexity of the achievable experiments, jointly with the price

Reveal an independent index at the auxiliary stage and use
the corresponding signal. Only the averaged output experiment
has to be shown to the final user.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

variable {E X D I : Type} [Fintype E] [Fintype D] [Fintype I]
    {μ : Law E} {x : Bool → E → X} {K : Channel E D ℝ} {v : ℝ}

theorem Allocated.average (w : Law I) {L : I → Channel E D ℝ} {b : I → Option Bool → ℝ}
    (a : ∀ i, Allocated μ x (L i) (b i)) :
    ∃ M : Channel E D ℝ, Allocated μ x M (fun j => w.p.expect (fun i => b i j)) ∧
      ∀ z y, M z y = w.p.expect (fun i => L i z y) := by
  classical
  choose F B iF iB ν p q t h cost read law using fun i => (a i).with_label
  let σ := w.compound ν
  let z := fun j : Σ i, F i => p j.1 j.2
  let m := fun j : Σ i, F i => t j.1 j.2
  have s : σ.Push μ z := by
    intro e
    rw [compound_mass]
    exact (w.p.expect_congr (fun i => h i e)).trans (w.p.expect_const _)
  refine ⟨s.observe m,allocated_read s (q:=tagged q) ?_ (tagged_factors read),fun e d => ?_⟩
  · have eq {A : Type} (f : E → A) :
        σ.given (f ∘ z) (tagged q) = w.p.expect (fun i => (ν i).given (f ∘ p i) (q i)) :=
      w.tagged_given _ _ _
    intro k
    have d := w.p.expect_mono fun i => cost i k
    cases k <;> simp only [costs,eq,show σ.given z (tagged q) = _ from eq id,
      ProbDist.expect_sub,ProbDist.expect_add,ProbDist.expect_const,Function.id_comp] at d ⊢ <;>
      exact d
  apply mul_left_cancel₀ (μ.pos e).ne'
  rw [s.observe_mass,compound_mass,← ProbDist.expect_const_mul]
  exact w.p.expect_congr fun i => by rw [← law i,(h i).observe_mass]

theorem allocated_convex (μ : Law E) (x : Bool → E → X) :
    Channel.ConvexDesign (Allocated μ x (D := D)) := by
  intro K L p q k l a b ha hb e
  rcases ha.eq_or_lt with z|pa
  · subst a
    simp only [zero_add] at e
    exact ⟨L,by simpa [e] using l,by simp [e]⟩
  rcases hb.eq_or_lt with z|pb
  · subst b
    simp only [add_zero] at e
    exact ⟨K,by simpa [e] using k,by simp [e]⟩
  let w := toss b ⟨pb,by linarith only [e,pa]⟩
  let M := fun i : Bool => if i then L else K
  let r := fun i : Bool => if i then q else p
  have av (f : Bool → ℝ) : w.p.expect f = a * f false + b * f true := by
    rw [ProbDist.expect,Fintype.sum_bool]
    change b * f true + (1-b) * f false = _
    rw [show 1-b = a by linarith only [e],add_comm]
  obtain ⟨N,c,d⟩ := Allocated.average w (L:=M) (b:=r)
    (fun i => by cases i <;> assumption)
  simp_rw [av] at c
  exact ⟨N,c,fun z y => (d z y).trans (av _)⟩

theorem Dominated.post {A : Type} [Fintype A] (h : Dominated μ x K v) (G : Channel D A ℝ) :
    Dominated μ x (G.comp K) v :=
  allocated_iff.mp ((allocated_iff.mpr h).post G)

theorem dominated_convex (μ : Law E) (x : Bool → E → X) :
    Channel.ConvexDesign (Dominated μ x (D := D)) := by
  intro K L p q k l a b ha hb e
  obtain ⟨M,c,d⟩ := allocated_convex μ x (allocated_iff.mpr k) (allocated_iff.mpr l) ha hb e
  exact ⟨M,allocated_iff.mp c,d⟩

end Rati.Condensation.TwoReader.Experiment

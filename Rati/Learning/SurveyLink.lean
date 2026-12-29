/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.SurveyRandom
import Rati.Learning.BinaryLimit
import Rati.Learning.BinaryEstimate

/-!
# One binary-input link per person

Position fixes the link. Question assignments are made in advance.
Compare deterministic local reports, privately randomized reports
and a single sender with access to the entire panel and feedback.
-/

noncomputable section
namespace Rati.Learning.Panel.Survey
open Filter Set Classification
open scoped Topology

open BinaryLink RandomReport

variable {Θ D : Type*} {E : ℕ → Type*} [∀ k, Fintype (E k)] [∀ k, DecidableEq (E k)]
    {n N : ℕ → ℕ} {Y Q : ℕ → Type*} [∀ i, Fintype (Y i)]
    {K : ∀ i, Fin (N i) → Channel Bool (Y i) ℝ}
    {P : Design Θ E} {F : Θ → D} [MetricSpace D]

/-- The input to a link is a bit computed from one person's data
and possibly a private coin. The output can be any finite signal. -/
def Sent (P : Design Θ E) (F : Θ → D) (n : ℕ → ℕ) (Q : ℕ → Type*)
    (K : ∀ i, Fin (N i) → Channel Bool (Y i) ℝ) :=
  ∃ (G : ∀ i, Q i → Channel (E (n i)) Bool ℝ)
    (q : ∀ i, Fin (N i) → Q i) (d : ∀ i, (Fin (N i) → Y i) → D),
    Experiments.Consistent (fun i x => receive (K i) (q i)
      (fun a => (P.law (n i) x).bind (G i a).kernel)) F d

theorem Sent.central (h : Sent P F n Q K) : Central K (P.experiments n N) F := by
  obtain ⟨G, q, d, hd⟩ := h
  let H (i : ℕ) (j : Fin (N i)) := (K i j).comp (G i (q i j))
  refine ⟨fun i w => ProbDist.pi fun j => H i j (w j), d, ?_, ?_⟩
  · exact fun i w => independent_feedback (K i) (fun j => G i (q i j) (w j))
  have e (i : ℕ) (x : Θ) :
      ((P.law (n i) x).iid (N i)).bind (fun w => ProbDist.pi fun j => H i j (w j)) =
        receive (K i) (q i) (fun a => (P.law (n i) x).bind (G i a).kernel) := by
    rw [independent_bind]
    simp only [independent, receive, ProbDist.bind_assoc]
    rfl
  unfold Design.experiments
  simp_rw [e]
  exact hd

/-- An observer of the raw input bits can simulate the noisy links. -/
theorem Sent.mixed (h : Sent P F n Q K) : Mixed P F n N Q (fun _ => Bool) := by
  obtain ⟨G, q, d, hd⟩ := h
  refine ⟨G, q, input _ (fun i w => ProbDist.pi fun j => K i j (w j)) hd ?_⟩
  exact fun i x => pi_bind (fun j => (P.law (n i) x).bind (G i (q i j)).kernel) (K i)

/-- A preassigned list of deterministic binary tests with a decoder
that sees only the outputs of the links. -/
structure Plan (E Q Y D : Type*) (N : ℕ) where
  ask : Q → E → Bool
  assign : Fin N → Q
  decode : (Fin N → Y) → D

instance {U Q Y : Type*} {m : ℕ} [Nonempty Q] [Nonempty D] : Nonempty (Plan U Q Y D m) :=
  ⟨⟨fun _ _ => false, fun _ => Classical.arbitrary Q, fun _ => Classical.arbitrary D⟩⟩

def Plan.transmit {U Q Y : Type*} [Fintype U] [Fintype Y] {m : ℕ}
    (s : Plan U Q Y D m) (K : Fin m → Channel Bool Y ℝ) (p : ProbDist U ℝ) :=
  receive K s.assign (fun a => p.map (s.ask a))

def Local (P : Design Θ E) (F : Θ → D) (n : ℕ → ℕ) (Q : ℕ → Type*)
    (K : ∀ i, Fin (N i) → Channel Bool (Y i) ℝ) :=
  ∃ s : ∀ i, Plan (E (n i)) (Q i) (Y i) D (N i),
    Experiments.Uniform (fun i x => (s i).transmit (K i) (P.law (n i) x)) F (fun i => (s i).decode)

theorem Local.sent (h : Local P F n Q K) : Sent P F n Q K := by
  obtain ⟨s, hs⟩ := h
  refine ⟨fun i a => Channel.ofDet ((s i).ask a), fun i => (s i).assign, fun i => (s i).decode, ?_⟩
  simp_rw [bind_question]
  exact hs.consistent

end Rati.Learning.Panel.Survey

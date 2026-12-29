/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.Panel
import Rati.Learning.Experiments

/-! # One estimator for a changing panel size and record length

Fit the empirical law at a precision supported by the available
data. The sequence of fits can be chosen independently of the
unknown parameter and of any desired final tolerance.
-/

noncomputable section
namespace Rati.Learning.Panel
open Filter Set Classification
open scoped Topology

variable {Θ D : Type*} {E : ℕ → Type*} [∀ n, Fintype (E n)] [∀ n, DecidableEq (E n)]
variable {P : Design Θ E} {F : Θ → D} {n N : ℕ → ℕ}

abbrev Estimator (E : ℕ → Type*) (D : Type*) (n N : ℕ → ℕ) :=
  (i : ℕ) → (Fin (N i) → E (n i)) → D

def Design.experiments (P : Design Θ E) (n N : ℕ → ℕ) :
    Experiments.Sequence Θ (fun i => Fin (N i) → E (n i)) :=
  fun i x => (P.law (n i) x).iid (N i)

variable [PseudoMetricSpace D] {R : Estimator E D n N}

def error (P : Design Θ E) (F : Θ → D) (R : Estimator E D n N)
    (i : ℕ) (x : Θ) (ε : ℝ) :=
  ((P.law (n i) x).iid (N i)).chance fun w => ε ≤ dist (R i w) (F x)

def Consistent (P : Design Θ E) (F : Θ → D) (R : Estimator E D n N) : Prop :=
  ∀ x, ∀ ε > 0, Tendsto (fun i => error P F R i x ε) atTop (𝓝 0)

def Uniform (P : Design Θ E) (F : Θ → D) (R : Estimator E D n N) : Prop :=
  ∀ ε > 0, ∀ δ > 0, ∀ᶠ i in atTop, ∀ x, error P F R i x ε ≤ δ

theorem Uniform.consistent (h : Uniform P F R) : Consistent P F R := by
  exact Experiments.Uniform.consistent (P := P.experiments n N) (F := F) (R := R) h

/-- Combine fixed-precision guarantees into one estimator while
preserving the allowed type of report at each stage. -/
theorem uniform_select {J : ℕ → Type*} [∀ i, Nonempty (J i)]
    (rule : (i : ℕ) → J i → (Fin (N i) → E (n i)) → D)
    (h : ∀ ε > 0, ∀ᶠ i in atTop, ∃ k, ∀ x, ((P.law (n i) x).iid (N i)).chance
      (fun w => ε ≤ dist (rule i k w) (F x)) ≤ ε) :
    ∃ k : (i : ℕ) → J i, Uniform P F (fun i => rule i (k i)) := by
  exact Experiments.uniform_select (P := P.experiments n N) (F := F) rule h

variable [TopologicalSpace Θ] [CompactSpace Θ] [Nonempty Θ]

/-- As soon as enough record lengths are eventually available and the
number of independent draws diverges, some estimator works uniformly.
No relative growth assumption is placed on the two sample sizes. -/
theorem IdentifiedAlong.uniform (h : IdentifiedAlong P F n) (hc : Regular P)
    (hf : Continuous F) (hN : Tendsto N atTop atTop) :
    ∃ R : Estimator E D n N, Uniform P F R := by
  suffices hh : ∃ k : ℕ → ℕ, Uniform (n := n) (N := N) P F (fun i => hc.report F (k i)) by
    obtain ⟨k, hk⟩ := hh
    exact ⟨_, hk⟩
  apply uniform_select (J := fun _ => ℕ) (fun _ k => hc.report F k)
  intro ε hε
  obtain ⟨k, hk, t, ht, hb⟩ := h.exponential hc hf hε
  have ht' := (errorBound_tendsto (E k) ht.1).comp hN
  filter_upwards [hk, hN.eventually (eventually_gt_atTop 0),
    ht'.eventually (gt_mem_nhds hε)] with i hi hi' hi''
  exact ⟨k, fun x => (hb _ hi _ hi' x).trans hi''.le⟩

theorem Identified.uniform (h : Identified P F) (hc : Regular P) (hf : Continuous F)
    (hn : Tendsto n atTop atTop) (hN : Tendsto N atTop atTop) :
    ∃ R : Estimator E D n N, Uniform P F R :=
  (h.along hn).uniform hc hf hN

end Rati.Learning.Panel

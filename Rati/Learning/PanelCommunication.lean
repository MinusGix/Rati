/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.PanelMessageLimit
import Rati.Learning.PanelOneBit

/-!
# Exactly when B bits suffice for a panel of N people

Suppose the target has infinitely many possible values and B ≤ N.
An arbitrary joint encoder of all the raw histories cannot improve
the condition for consistency over one predetermined binary question
to each of B selected people, with no communication from the others.
-/

noncomputable section
namespace Rati.Learning.Panel.OneBit
open Filter Set Classification
open scoped Topology

variable {Θ D : Type*} {E : ℕ → Type*} [∀ n, Fintype (E n)] [∀ n, DecidableEq (E n)]
    {n N B : ℕ → ℕ}

abbrev Sender (E : ℕ → Type*) (n N B : ℕ → ℕ) :=
  ∀ i, (Fin (N i) → E (n i)) → Fin (B i) → Bool

/-- The selected people are indexed in advance. Each uses only their
own record. Their positions specify which question they answer. -/
def schedule (P : Design Θ E) (n : ℕ → ℕ) (g : ∀ i, Fin (B i) ↪ Fin (N i)) :
    Sender E n N B := fun i w => messages P (w ∘ g i)

variable {P : Design Θ E} {F : Θ → D} [MetricSpace D]

def Possible (P : Design Θ E) (F : Θ → D) (n N B : ℕ → ℕ) :=
  ∃ (e : Sender E n N B) (d : Decoder D B), Consistent P F (fun i w => d i (e i w))

def Scheduled (P : Design Θ E) (F : Θ → D) (n : ℕ → ℕ) (g : ∀ i, Fin (B i) ↪ Fin (N i)) :=
  ∃ d : Decoder D B, Uniform P F (fun i w => d i (schedule P n g i w))

variable (g : ∀ i, Fin (B i) ↪ Fin (N i))

theorem scheduled_possible (h : Scheduled P F n g) : Possible P F n N B := by
  obtain ⟨d, hd⟩ := h
  exact ⟨schedule P n g, d, hd.consistent⟩

theorem necessary (a : (range F).Infinite) (h : Possible P F n N B) :
    (∃ R : Estimator E D n N, Consistent P F R) ∧ Tendsto B atTop atTop := by
  obtain ⟨e, d, hd⟩ := h
  exact ⟨⟨_, hd⟩, hd.bits_grow a⟩

theorem selected (d : Decoder D B) (h : Uniform P F (read P n d)) :
    Scheduled P F n g := by
  refine ⟨d, fun ε hε δ hδ => ?_⟩
  filter_upwards [h ε hε δ hδ] with i hi x
  have e := hi x
  rw [error, ProbDist.iid_select_chance _ (g i)] at e
  exact e

variable [TopologicalSpace Θ] [CompactSpace Θ] [Nonempty Θ]

theorem sufficient (hc : Regular P) (hf : Continuous F)
    (h : ∃ R : Estimator E D n N, Consistent P F R) (hb : Tendsto B atTop atTop) :
    Scheduled P F n g := by
  obtain ⟨_, he⟩ := h
  obtain ⟨d, hd⟩ := uniform he.along hc hf hb
  exact selected g d hd

/-- A uniform guarantee from disjoint single-bit reports holds
exactly when a single central sender can achieve pointwise consistency. -/
theorem scheduled_iff (hc : Regular P) (hf : Continuous F) (a : (range F).Infinite) :
    Scheduled P F n g ↔ Possible P F n N B := by
  refine ⟨scheduled_possible g, fun h => ?_⟩
  exact sufficient g hc hf (necessary a h).1 (necessary a h).2

/-- Under the one-bit-per-person cap, the only extra resource needed
beyond consistency with full histories is a divergent bit budget. -/
theorem communication_iff (u : ∀ i, B i ≤ N i) (hc : Regular P)
    (hf : Continuous F) (a : (range F).Infinite) :
    Possible P F n N B ↔
      (∃ R : Estimator E D n N, Consistent P F R) ∧ Tendsto B atTop atTop := by
  refine ⟨necessary a, fun ⟨h, hb⟩ => ?_⟩
  exact scheduled_possible (fun i => Fin.castLEEmb (u i)) (sufficient _ hc hf h hb)

end Rati.Learning.Panel.OneBit

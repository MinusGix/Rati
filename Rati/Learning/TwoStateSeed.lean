/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.TwoStateMinimax

/-!
# An independent source fixed before the experiment

The seed is drawn once, independently of the observed outcome.
Its event probabilities determine both the available coins and
the possible replies to any question about the retained label.
-/

noncomputable section
namespace Rati.Learning.Channel.TwoState.Storage
open Set Rati.Math

variable {Y M Ω : Type*} [Fintype Ω] [Fintype M] [DecidableEq M] (μ : ProbDist Ω ℝ)

def biases : Set ℝ := {q | ∃ S : Finset Ω, ∑ i ∈ S, μ i = q}

/-- The encoder chooses the label from the observation and a
single independent draw. The reader sees only the label. -/
def Seeded (G : Channel Y M ℝ) := ∃ d : Y → Ω → M, ∀ y, G y = μ.map (d y)

theorem seed_coin (l r : M) {q : ℝ} (h : q ∈ biases μ) (hq : q ∈ Icc (0 : ℝ) 1) :
    ∃ d : Ω → M, ProbDist.mix q hq.1 hq.2 (ProbDist.dirac r) (ProbDist.dirac l) = μ.map d := by
  classical
  obtain ⟨S, e⟩ := h
  have c : ∑ i ∈ Sᶜ, μ i = 1 - q := by
    rw [eq_sub_iff_add_eq, ← e, Finset.sum_compl_add_sum, ProbDist.sum_eq_one]
  refine ⟨fun i => if i ∈ S then l else r, ?_⟩
  ext m
  rw [ProbDist.map_apply, ← Finset.sum_compl_add_sum S, ProbDist.mix_apply,
    ProbDist.dirac_apply, ProbDist.dirac_apply]
  congr 1
  · rw [← c, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp [Finset.mem_compl.mp hi, eq_comm]
  rw [← e, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp [hi, eq_comm]

theorem seeded_of_uses {G : Channel Y M ℝ} (h : Uses (biases μ) G) : Seeded μ G := by
  have p (y : Y) : ∃ d : Ω → M, G y = μ.map d := by
    obtain ⟨l, r, q, a, hq, e⟩ := h y
    rw [e]
    exact seed_coin μ l r a hq
  exact Classical.skolem.mp p

theorem share_mem_biases {G : Channel Y M ℝ} (h : Seeded μ G) (y : Y) (S : Finset M) :
    share G S y ∈ biases μ := by
  obtain ⟨d, e⟩ := h
  refine ⟨Finset.univ.filter (fun i => d y i ∈ S), ?_⟩
  rw [share, e, Finset.sum_filter]
  simp only [ProbDist.map_apply]
  rw [Finset.sum_comm (s := S)]
  exact Finset.sum_congr rfl fun i _ => by simp

/-- A matching condition on the available event probabilities.
They suffice for rounding, and none lies in the forbidden interval. -/
theorem seeded_iff {b : Budget} (h : b.Rounds (biases μ)) (a : biases μ ⊆ b.allowed)
    (k : ℕ) (ε : ℝ) :
    (∀ (Y : Type) [Fintype Y] [Nonempty Y] (K : Channel Bool Y ℝ),
      ∃ G : Channel Y (Fin (k + 1)) ℝ, Seeded μ G ∧ (G.comp K).deficiency K ≤ ε) ↔
      b.r / (k + √(2 * b.r)) ^ 2 ≤ ε :=
  b.criterion k ε (fun _ => Seeded μ) h (fun w => seeded_of_uses μ w)
    (fun w y S => a (share_mem_biases μ w y S))

end Rati.Learning.Channel.TwoState.Storage

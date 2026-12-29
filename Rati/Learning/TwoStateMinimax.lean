/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.TwoStateGuarantee
import Rati.Learning.TwoStateObstruction

/-!
# The exact price of preserving every two-state decision

The same k+2 outcome family proves the sharp lower bound under
deterministic storage, unrestricted randomization, and a required
probability r for a preferred label in each row. In the latter
two cases one coin per outcome attains the guarantee.
-/

noncomputable section
namespace Rati.Learning.Channel.TwoState.Storage
open Set Rati.Math

variable {Y M : Type*} [Fintype M]

namespace Budget

variable (b : Budget)

/-- Each observation has a label with probability at least r. -/
def Preferred (G : Channel Y M ℝ) := ∀ y, ∃ m, b.r ≤ G y m

theorem avoids {G : Channel Y M ℝ} (h : b.Preferred G) : b.Avoids G := by
  classical
  intro y S
  obtain ⟨m, hm⟩ := h y
  by_cases e : m ∈ S
  · exact Or.inr (hm.trans (Finset.single_le_sum (f := (G y).prob)
      (fun j _ => (G y).nonneg j) e))
  have p := hm.trans (Finset.single_le_sum (f := (G y).prob)
    (fun j _ => (G y).nonneg j) (Finset.mem_compl.mpr e))
  have g := Finset.sum_add_sum_compl S (G y).prob
  rw [ProbDist.sum_eq_one] at g
  exact Or.inl (by unfold share; linarith only [p, g])

theorem preferred [DecidableEq M] {G : Channel Y M ℝ} (h : Uses b.allowed G) :
    b.Preferred G := by
  intro y
  obtain ⟨l, r, q, a, hq, e⟩ := h y
  rcases a with g | g
  · refine ⟨r, ?_⟩
    rw [e, ProbDist.mix_apply]
    have p := mul_nonneg hq.1 ((ProbDist.dirac (R := ℝ) l).nonneg r)
    rw [ProbDist.dirac_apply r, ite_eq_left rfl, mul_one]
    linarith only [p, g]
  refine ⟨l, ?_⟩
  rw [e, ProbDist.mix_apply]
  have p := mul_nonneg (sub_nonneg.mpr hq.2) ((ProbDist.dirac (R := ℝ) r).nonneg l)
  rw [ProbDist.dirac_apply l, ite_eq_left rfl, mul_one]
  exact g.trans (le_add_of_nonneg_left p)

/-- Sharp minimax guarantee whenever the permissible coins
round all splits and feasible records avoid the open central gap. -/
theorem criterion (k : ℕ) (ε : ℝ) (P : ∀ Y : Type, Channel Y (Fin (k + 1)) ℝ → Prop)
    {A : Set ℝ} (round : b.Rounds A)
    (save : ∀ {Y : Type} {G : Channel Y (Fin (k + 1)) ℝ}, Uses A G → P Y G)
    (limit : ∀ {G : Channel (Outcome k) (Fin (k + 1)) ℝ}, P _ G → b.Avoids G) :
    (∀ (Y : Type) [Fintype Y] [Nonempty Y] (K : Channel Bool Y ℝ),
      ∃ G : Channel Y (Fin (k + 1)) ℝ, P Y G ∧ (G.comp K).deficiency K ≤ ε) ↔
      b.r / (k + √(2 * b.r)) ^ 2 ≤ ε := by
  rw [← value_eq]
  constructor
  · intro h
    obtain ⟨G, g, e⟩ := h _ (b.experiment k)
    exact (b.extremal_le G (Fintype.card_fin _).le (limit g)).trans e
  intro h Y _ _ K
  obtain ⟨G, g, e⟩ := b.achieve K k round
  exact ⟨G, save g, e.trans h⟩

theorem preferred_iff (k : ℕ) (ε : ℝ) :
    (∀ (Y : Type) [Fintype Y] [Nonempty Y] (K : Channel Bool Y ℝ),
      ∃ G : Channel Y (Fin (k + 1)) ℝ, b.Preferred G ∧ (G.comp K).deficiency K ≤ ε) ↔
      b.r / (k + √(2 * b.r)) ^ 2 ≤ ε :=
  b.criterion k ε (fun _ => b.Preferred) b.rounds (fun h => b.preferred h) (fun h => b.avoids h)

end Budget

def fixed : Budget := ⟨1, by norm_num, le_rfl⟩
def free : Budget := ⟨1/2, le_rfl, by norm_num⟩

theorem fixed_uses [DecidableEq M] {G : Channel Y M ℝ} (h : Uses fixed.allowed G) :
    ∃ d : Y → M, G = ofDet d := by
  have p (y : Y) : ∃ m, G y = ProbDist.dirac m := by
    obtain ⟨l, r, q, a, hq, e⟩ := h y
    rcases a with g | g
    · have z : q = 0 := le_antisymm (by simpa [fixed] using g) hq.1
      refine ⟨r, ?_⟩
      rw [e]
      ext
      simp [z]
    have z : q = 1 := le_antisymm hq.2 g
    refine ⟨l, ?_⟩
    rw [e]
    ext
    simp [z]
  choose d e using p
  exact ⟨d, Channel.ext (funext e)⟩

/-- No randomization at the encoder. The simulator in the definition
of deficiency may still randomize. -/
theorem deterministic_iff (k : ℕ) (ε : ℝ) :
    (∀ (Y : Type) [Fintype Y] [Nonempty Y] (K : Channel Bool Y ℝ),
      ∃ d : Y → Fin (k + 1), ((ofDet d).comp K).deficiency K ≤ ε) ↔
    1 / (k + √2) ^ 2 ≤ ε := by
  have a := fixed.criterion k ε (fun Y G => ∃ d : Y → Fin (k + 1), G = ofDet d)
    fixed.rounds (fun h => fixed_uses h) (by
      rintro _ ⟨d, rfl⟩
      exact fixed.avoids fun y => ⟨d y, by simp [fixed]⟩)
  simp only [show fixed.r = 1 from rfl, mul_one] at a
  rw [← a]
  constructor
  · intro h Y _ _ K
    obtain ⟨d, e⟩ := h _ K
    exact ⟨_, ⟨d, rfl⟩, e⟩
  intro h Y _ _ K
  obtain ⟨_, ⟨d, rfl⟩, e⟩ := h _ K
  exact ⟨d, e⟩

theorem free_avoids (G : Channel Y M ℝ) : free.Avoids G := by
  intro y S
  rcases le_total (share G S y) (1 / 2) with h | h
  · exact Or.inl (by change _ ≤ 1 - 1 / 2; linarith)
  exact Or.inr h

/-- The lower bound holds against all stochastic encoders. A single
binary choice per observation attains the guarantee. -/
theorem randomized_iff (k : ℕ) (ε : ℝ) :
    (∀ (Y : Type) [Fintype Y] [Nonempty Y] (K : Channel Bool Y ℝ),
      ∃ G : Channel Y (Fin (k + 1)) ℝ, (G.comp K).deficiency K ≤ ε) ↔
    1 / (2 * ((k : ℝ) + 1) ^ 2) ≤ ε := by
  have a := free.criterion k ε (fun _ _ => True) free.rounds (fun _ => trivial)
    (fun _ => free_avoids _)
  have e : free.r / (k + √(2 * free.r)) ^ 2 = 1 / (2 * ((k : ℝ) + 1) ^ 2) := by
    norm_num [free]
    ring
  simpa only [e, true_and] using a

end Rati.Learning.Channel.TwoState.Storage

/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveCopiesGlobalLateSymmetry

/-!
# Three ways to simulate a competing conversation
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive.Copies.Global.Late
open Real Set Priority Priority.Diagonal TwoReader Rati.Learning Dialogue

namespace LawData
variable (l : LawData)
  {X Y S T : Type} [Fintype X] [Fintype Y] [Fintype S] [Fintype T]
  {K : Channel Quad S ℝ} {L : Channel Quad T ℝ} {E : ℝ}

/-- A uniform upper bound on the improvement from using L in
place of K, with the prior included in each row of the test. -/
def Bounds (K : Channel Quad S ℝ) (L : Channel Quad T ℝ) (E : ℝ) :=
  ∀ (A : Type) [Fintype A] [Nonempty A] (u : Quad → A → ℝ), u ∈ Channel.tests l.weights →
    L.optimum u ≤ K.optimum u + E

theorem bounds_of_simulation {A : Channel Quad X ℝ} {B : Channel Quad Y ℝ}
    (x : K.BlackwellDominates A) (y : B.BlackwellDominates L)
    (p : A.SimulatesOn B l.weights E) : l.Bounds K L E := by
  intro D i j u h
  exact (y.optimum_le u).trans ((p.optimum_le h).trans (add_le_add_left (x.optimum_le u) _))

theorem bounds_min {e : ℝ} (a : l.Bounds K L E) (b : l.Bounds K L e) :
    l.Bounds K L (min E e) := by
  intro A i j u h
  rw [← min_add_add_left]
  exact le_min (a A u h) (b A u h)

variable {μ : Law Bool} {r : Bool} (e : μ.p r = l.q) {m k : Mode}

theorem limits (v : Repeats l.n k) :
    agree l.q k ≤ l.q ∧ differ l.q k ∈ Icc (0 : ℝ) l.q := by
  rcases l.late_modes.mp v with rfl|rfl|rfl <;> simp [agree,differ,l.qpos.le]

theorem plain (v : Repeats l.n k) (u o : Bool) (r : Bool) (μ : Law Bool) :
    (Dialogue.signal μ μ (short r (u,o,k))).BlackwellDominates (view μ r (u,o,k)) := by
  apply expand
  change k ≠ .split
  rcases l.late_modes.mp v with rfl|rfl|rfl <;> decide

include e

theorem upper_line {x d E : ℝ} (p : x ∈ Icc l.low l.highMark) (a : 0 ≤ d)
    (b : l.t * x - l.q ≤ d) (c : d = 0 ∨ d = l.t * x - l.q)
    (z : l.line x + l.b * (l.q + 2 * d - l.t * x) ≤ E) (u o j : Bool)
    (w : Repeats l.n m) (v : Repeats l.n k) :
    l.Bounds (view μ r (!u,o,m)) (view μ r (u,j,k)) E := by
  have h := l.limits v
  have f := l.fit h.1 h.2 p a b
  refine l.bounds_of_simulation (observes μ (!u) r w.1) (l.plain v u j r μ)
    (l.simulate u j (l.error_cap p.1 c)
      (f.tv μ e ⟨l.qpos.le,l.small.2.trans (by norm_num)⟩ v.1 rfl rfl) ?_)
  rw [l.errors]
  simp only [four]
  rw [l.line_eq] at z
  linarith only [z]

theorem outer (u o j : Bool) (w : Repeats l.n m) (v : Repeats l.n k) :
    l.Bounds (view μ r (!u,o,m)) (view μ r (u,j,k))
      (min l.middleCost l.rightCost) := by
  have t := mul_le_mul_of_nonneg_left l.middle_lt.le l.tpos.le
  rw [l.middle_eq] at t
  refine l.bounds_min (l.upper_line e ⟨l.low_lt.le,l.middle_lt.le⟩ le_rfl
      (by linarith only [l.middle_eq]) (.inl rfl) ?_ u o j w v)
    (l.upper_line e ⟨(l.low_lt.trans l.middle_lt).le,le_rfl⟩
      (sub_nonneg.mpr t) le_rfl (.inr rfl) ?_ u o j w v)
  · rw [middleCost,l.middle_eq]
    simp
  rw [rightCost]
  linarith

theorem left_weak (u o j : Bool) (w : Repeats l.n m) (v : Repeats l.n k) :
    l.Bounds (view μ r (!u,o,m)) (view μ r (u,j,k)) (l.leftCost false) := by
  have t := mul_le_mul_of_nonneg_left l.low_lt.le l.tpos.le
  rw [l.middle_eq] at t
  exact l.upper_line e ⟨le_rfl,(l.low_lt.trans l.middle_lt).le⟩ le_rfl
    (sub_nonpos.mpr t) (.inl rfl) (by simp [leftCost]) u o j w v

end LawData

end Rati.Condensation.NoisyParity.Masks.Interactive.Copies.Global.Late

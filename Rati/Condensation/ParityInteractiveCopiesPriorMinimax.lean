/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveCopiesPriorPolicy
import Rati.Condensation.ParityInteractiveCopiesForecast

/-!
# Optimal advance choice for the actual noisy pair and other priors
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive.Copies
open Real Set Priority Priority.Diagonal TwoReader

open Rati.Learning
namespace Prior

/-- Compare every bounded finite decision under a specified prior,
with the same marked report, first speaker and repeat on a miss. -/
def Protects (n : Noise) (μ : Law Bool) (i : Binary.Report)
    (w : ProbDist (Bool × Bool) ℝ) (m : Mode) (ε : ℝ) :=
  Repeats n m ∧ ∀ k, Repeats n k →
    ∀ (A : Type) [Fintype A] [Nonempty A] (u : Bool × Bool → A → ℝ), Channel.UnitPayoff u →
    (Dialogue.signal μ μ (record i k)).bayesValue w u ≤
      (Dialogue.signal μ μ (record i m)).bayesValue w u + ε

variable {n : Noise} {μ : Law Bool} {i : Binary.Report} {m : Mode} {ε : ℝ}
  (e : μ.p i.2 = rate n)

include e

theorem protects_iff {w : ProbDist (Bool × Bool) ℝ} :
    Protects n μ i w m ε ↔ Repeats n m ∧ ∀ k, Repeats n k →
      priorCost (rate n) (w (i.1, i.1)) (w (i.1, !i.1)) m k ≤ ε := by
  refine and_congr_right fun h => forall_congr' fun k => forall_congr' fun r => ?_
  have t := prior_cost (μ := μ) (i := i) w h.1 r.1
  rw [e] at t
  constructor
  · intro b
    obtain ⟨A,f,d,u,a,z⟩ := (Channel.gains_iff _ _ _).mp t.1
    exact z.trans_le (sub_le_iff_le_add'.mpr (b A u a))
  intro c A f d u a
  exact sub_le_iff_le_add'.mp ((t.2 ((Channel.gains_iff _ _ _).mpr ⟨A,f,d,u,a,rfl⟩)).trans c)

/-- If the marked row has at most one possible second bit, even
stopping has no disadvantage on that branch. -/
theorem degenerate {w : ProbDist (Bool × Bool) ℝ}
    (j : w (i.1, i.1) = 0 ∨ w (i.1, !i.1) = 0) :
    Protects n μ i w m ε ↔ Repeats n m ∧ 0 ≤ ε := by
  rw [protects_iff e]
  refine and_congr_right fun h => ?_
  have z : adjustment (rate n) (w (i.1, i.1)) (w (i.1, !i.1)) m = 0 := by
    have s : ∀ x, 0 ≤ silencePair (rate n) m x := by
      intro x
      have u := (unit n).1
      have v := sub_nonneg.mpr (unit n).2
      cases m <;> cases x <;> simp [silencePair,silence,u,v]
    rcases j with j|j
    · simp [adjustment,Channel.alignment,Channel.guessScale,j,
        div_nonneg (w.nonneg (i.1, !i.1)) (s false)]
    simp [adjustment,Channel.alignment,Channel.guessScale,j,
      div_nonneg (w.nonneg (i.1, i.1)) (s true)]
  simp only [priorCost,z,zero_mul]
  exact ⟨fun d => d m h,fun a _ _ => a⟩

/-- The exact price of advance commitment and all the minimizing
rules, for any prior with both states possible on the marked row. -/
theorem minimax (v : switchNoise.p ≤ n.p) (w : ProbDist (Bool × Bool) ℝ)
    (x : 0 < w (i.1, i.1)) (y : 0 < w (i.1, !i.1)) :
    let a := w (i.1, i.1)
    let b := w (i.1, !i.1)
    let c := regret n a b
    IsLeast {u | ∃ m, Protects n μ i w m u} c ∧
      ∀ m, Protects n μ i w m c ↔ Repeats n m ∧ Robust n a b m := by
  have t (m) : Protects n μ i w m (regret n (w (i.1, i.1)) (w (i.1, !i.1))) ↔
      Repeats n m ∧ Robust n (w (i.1, i.1)) (w (i.1, !i.1)) m := by
    rw [protects_iff e]
    refine and_congr_right fun h => ⟨fun d => ?_,fun r _ b => upper x y h r b⟩
    obtain ⟨k,p,_,l⟩ := lower x y h
    exact l (d k p)
  obtain ⟨m,h,r⟩ := exists_robust (a := w (i.1, i.1)) (b := w (i.1, !i.1)) v
  refine ⟨⟨⟨m,(t m).mpr ⟨h,r⟩⟩,?_⟩,t⟩
  rintro u ⟨k,b⟩
  obtain ⟨p,d⟩ := (protects_iff e).mp b
  obtain ⟨l,a,f,_⟩ := lower x y p
  exact f.trans (d l a)

/-- For the noisy-pair prior the last two choices no longer tie. -/
theorem noisy (v : switchNoise.p ≤ n.p) :
    let q := rate n
    let c := if n.p ≤ Disclosure.bit.limit.p then 0 else
      if n.p ≤ Disclosure.heavy.limit.p then n.p * q^3 / 2 else n.p * q^2 * (1-q) / 2
    IsLeast {u | ∃ m, Protects n μ i (square n).p m u} c ∧
      ∀ m, Protects n μ i (square n).p m c ↔ Repeats n m ∧
        (if n.p ≤ Disclosure.bit.limit.p then m = .bit ∨ m = .split else
         if n.p ≤ Disclosure.heavy.limit.p then m = .heavy else m = .rare) := by
  have h := minimax e v (square n).p ((square n).pos _) ((square n).pos _)
  have a : (square n).p (i.1, i.1) = (1-n.p)/2 := by simp [square,cell]
  have b : (square n).p (i.1, !i.1) = n.p/2 := by cases i.1 <;> simp [square,cell]
  have f : n.p/2 < (1-n.p)/2 := by linarith only [n.small]
  have r := (mul_le_of_le_one_right (half_pos n.pos).le (unit n).2).trans f.le
  simpa [a,b,regret,Robust,min_eq_right f.le,min_eq_right r,f.not_ge,f.le,
    show rate n^2 * (n.p/2 * rate n) = n.p * rate n^3 / 2 by ring,
    show rate n^2 * (1-rate n) * (n.p/2) = n.p * rate n^2 * (1-rate n) / 2 by ring] using h

end Prior

end Rati.Condensation.NoisyParity.Masks.Interactive.Copies

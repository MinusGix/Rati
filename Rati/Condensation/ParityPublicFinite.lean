/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityFiniteReadout
import Rati.Condensation.ParityPublicCompute

/-!
# Decision gains for the actual finite public messages

We retain the prior in the KL estimate. The price of approximation
for decisions then has no dependence on the smallest source mass.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Public
open Real Set TwoReader Masks Rati.Learning

open Channel Experiment Filter Topology

variable (n : Noise) {Y Z U V : Type} [Fintype Y] [Fintype Z] [Fintype U] [Fintype V]
    {K : Channel (Bool × Bool) Y ℝ} {L : Channel (Bool × Bool) Z ℝ}
    {M : Channel (Bool × Bool) U ℝ} {N : Channel (Bool × Bool) V ℝ}
    {e f b d : ℝ}

/-- Simultaneous one-sided bound on the reward for every finite action set. -/
def Rewards (K : Channel (Bool × Bool) Y ℝ) (M : Channel (Bool × Bool) U ℝ) (e : ℝ) :=
  ∀ {A : Type} [Fintype A] [Nonempty A] {u : Bool × Bool → A → ℝ}, UnitPayoff u →
    M.bayesValue (prior n) u ≤ K.bayesValue (prior n) u + e

theorem lift_value {A : Type} [Fintype A] [Nonempty A]
    (k : Rewards n K M e) (l : Rewards n N L f) (h : d ∈ values n A K L) :
    ∃ v ∈ values n A M N, d ≤ v + (e + f) := by
  obtain ⟨u,p,rfl⟩ := h
  exact ⟨_,⟨u,p,rfl⟩,by linarith only [k p,l p]⟩

theorem move_bound {A : Type} [Fintype A] [Nonempty A]
    (k : Rewards n M K e) (l : Rewards n L N f) (h : b ∈ upperBounds (values n A K L)) :
    b + (e + f) ∈ upperBounds (values n A M N) := by
  intro r a
  obtain ⟨v,w,g⟩ := lift_value n k l a
  exact g.trans (add_le_add (h w) le_rfl)

def rewardError (d k : ℕ) := √((leakage 4 d / k) / 2)

theorem reward_small (d : ℕ) {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, rewardError d k < ε := by
  have h : Tendsto (fun k : ℕ => leakage 4 d / (k:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have t := (h.div_const 2).sqrt
  rw [zero_div,sqrt_zero] at t
  exact t.eventually (gt_mem_nhds e)

variable [Nonempty Y] [Nonempty Z] (k : ℕ) [NeZero k]

theorem publish (h : Available n K) :
    ∃ (S : Type) (_ : Fintype S) (P : Channel (Bool × Bool) (S × Fin k) ℝ),
      Published (square n) read k (binaryRate n.p + Experiment.penalty 4 (Fintype.card Y) k / k) P ∧
      Rewards n P K 0 ∧ Rewards n K P (rewardError (Fintype.card Y) k) := by
  obtain ⟨_,j,P,c,g,r⟩ := (attainable_iff.mp h).published k
  simp only [Fintype.card_prod,Fintype.card_bool,show 2 * 2 = (4:ℕ) from rfl] at c r
  exact ⟨_,j,P,c,fun {_} _ _ {_} u => (simulates_zero.mpr g).bayes le_rfl _ u,
    fun {_} _ _ {_} u => r.bayes u⟩

/-- A switch whose three-action gain is at least g more than
the gain of every binary problem. -/
def Separation (M : Channel (Bool × Bool) U ℝ) (N : Channel (Bool × Bool) V ℝ) (g : ℝ) :=
  ∃ t ∈ values n (Option Bool) M N, ∀ r ∈ values n Bool M N, r + g ≤ t

theorem finite_separation (a : Available n K) (c : Available n L)
    (h : b ∈ upperBounds (values n Bool K L)) (t : d ∈ values n (Option Bool) K L)
    {g ε : ℝ} (s : g + rewardError (Fintype.card Y) k + rewardError (Fintype.card Z) k ≤ d - b)
    (y : Experiment.penalty 4 (Fintype.card Y) k ≤ k * ε)
    (z : Experiment.penalty 4 (Fintype.card Z) k ≤ k * ε) :
    ∃ (S T : Type) (_ : Fintype S) (_ : Fintype T)
        (P : Channel (Bool × Bool) (S × Fin k) ℝ) (Q : Channel (Bool × Bool) (T × Fin k) ℝ),
      Published (square n) read k (binaryRate n.p + ε) P ∧
      Published (square n) read k (binaryRate n.p + ε) Q ∧
      Separation n P Q g ∧ ∀ i,
        P.bayesValue (prior n) (predict i) ∈ Icc (K.bayesValue (prior n) (predict i))
          (K.bayesValue (prior n) (predict i) + rewardError (Fintype.card Y) k) ∧
        Q.bayesValue (prior n) (predict i) ∈ Icc (L.bayesValue (prior n) (predict i))
          (L.bayesValue (prior n) (predict i) + rewardError (Fintype.card Z) k) := by
  obtain ⟨_,j,P,p,u,w⟩ := publish n k a
  obtain ⟨_,l,Q,q,v,r⟩ := publish n k c
  have kp : (0 : ℝ) < k := Nat.cast_pos.mpr (NeZero.pos k)
  refine ⟨_,_,j,l,P,Q,Published.mono k p (add_le_add le_rfl ((div_le_iff₀' kp).mpr y)),
    Published.mono k q (add_le_add le_rfl ((div_le_iff₀' kp).mpr z)),?_,fun i =>
    ⟨⟨by simpa using u (predict_unit i),w (predict_unit i)⟩,
      ⟨by simpa using v (predict_unit i),r (predict_unit i)⟩⟩⟩
  obtain ⟨x,m,F⟩ := lift_value n w v t
  exact ⟨x,m,fun _ i => by linarith only [s,F,move_bound n u r h i]⟩

theorem long_separation (a : Available n K) (c : Available n L)
    (h : b ∈ upperBounds (values n Bool K L)) (t : d ∈ values n (Option Bool) K L)
    {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ [NeZero k],
      ∃ (S T : Type) (_ : Fintype S) (_ : Fintype T)
          (P : Channel (Bool × Bool) (S × Fin k) ℝ) (Q : Channel (Bool × Bool) (T × Fin k) ℝ),
        Published (square n) read k (binaryRate n.p + ε) P ∧
        Published (square n) read k (binaryRate n.p + ε) Q ∧
        Separation n P Q (d - b - ε) ∧ ∀ i,
          P.bayesValue (prior n) (predict i) ∈ Icc (K.bayesValue (prior n) (predict i))
            (K.bayesValue (prior n) (predict i) + ε) ∧
          Q.bayesValue (prior n) (predict i) ∈ Icc (L.bayesValue (prior n) (predict i))
            (L.bayesValue (prior n) (predict i) + ε) := by
  have e : 0 < ε / 2 := half_pos p
  filter_upwards [penalty_small 4 (Fintype.card Y) (by decide) p,
    penalty_small 4 (Fintype.card Z) (by decide) p,reward_small (Fintype.card Y) e,
    reward_small (Fintype.card Z) e] with k y z l r i
  obtain ⟨S,T,j,m,P,Q,u,v,w,F⟩ := finite_separation n k a c h t
    (g := d - b - ε) (by linarith only [l,r]) y.le z.le
  exact ⟨S,T,j,m,P,Q,u,v,w,fun x =>
    ⟨⟨(F x).1.1,(F x).1.2.trans (by linarith only [l,p])⟩,
      ⟨(F x).2.1,(F x).2.2.trans (by linarith only [r,p])⟩⟩⟩

end Rati.Condensation.NoisyParity.Words.Public

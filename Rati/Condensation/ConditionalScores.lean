/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.ConditionalTransport
import Rati.Condensation.ChargeRemainder
import Rati.Condensation.HistogramPrices

/-!
# Charging a fixed experiment at a new source law

The reference label and posterior give two scores on the original
states. Their expectations are mutual information and conditional
entropy. They are still upper bounds after any change of law or
splitting of states, using exactly the same conditional channel.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Histogram
open Real Set Rati.Learning Law ProbDist Function

variable {E F B X D A : Type} [Fintype E] [Fintype F] [Fintype D] [Fintype A]
    {μ : Law E} {ν : Law F} {p : F → E} {x : Bool → E → X}
    {K : Channel E D ℝ} {v t : ℝ}

def commonScore (h : ν.Push μ p) (q : F → B) (a : E) :=
  (h.conditional a).expect (surprise ν q) - (h.conditional a).expect (ν.charge q p)

def privateScore (h : ν.Push μ p) (q : F → B) (x : E → X) (a : E) :=
  (h.conditional a).expect (ν.charge (x ∘ p) q)

theorem commonScore_mean (h : ν.Push μ p) (q : F → B) :
    μ.p.expect (commonScore h q) = μ.H id - ν.given p q := by
  unfold commonScore
  rw [expect_sub,h.conditional_mean,h.conditional_mean,average_surprise,expect_charge]
  have f : ν.H p = μ.H id := h.H id
  linarith only [ν.given_swap p q,f]

theorem privateScore_mean (h : ν.Push μ p) (q : F → B) (x : E → X) :
    μ.p.expect (privateScore h q x) = ν.given (x ∘ p) q :=
  (h.conditional_mean _).trans (ν.expect_charge _ _)

theorem score_transport [Fintype B] (h : ν.Push μ p) (q : F → B) (ρ : Law A) (u : A → E) :
    ∃ (G : Type) (_ : Fintype G) (ξ : Law G) (z : G → A) (s : G → B) (k : ξ.Push ρ z),
      (∀ i, k.observe s i = h.observe q (u i)) ∧
      ρ.H id - ξ.given z s ≤ ρ.p.expect (commonScore h q ∘ u) ∧
      ∀ {Y : Type} (y : E → Y),
        ξ.given ((y ∘ u) ∘ z) s ≤ ρ.p.expect (privateScore h q y ∘ u) := by
  obtain ⟨G,_,ξ,z,f,k,e,r,d⟩ := h.transport_rows ρ u
  refine ⟨G,_,ξ,z,q ∘ f,k,(d q).2,?_,?_⟩
  · have b := surprise_map_upper ν ξ f q
    rw [r] at b
    have c := (d q).1
    rw [r] at c
    have l : ξ.H z = ρ.H id := k.H id
    unfold commonScore
    simp only [comp_def,expect_sub]
    linarith! only [b,c,l,ξ.given_swap z (q ∘ f)]
  intro Y y
  have j := ν.given_le_charge ξ f (y ∘ p) q
  rw [comp_assoc,show p ∘ f = u ∘ z from funext e,r] at j
  exact j

theorem commonScore_nonneg [Finite B] (h : ν.Push μ p) (q : F → B) (a : E) :
    0 ≤ commonScore h q a := by
  let _ := Fintype.ofFinite B
  obtain ⟨G,_,ξ,z,s,k,_,b,_⟩ := score_transport h q μ (fun _ => a)
  rw [comp_def,expect_const] at b
  have l : ξ.H z = μ.H id := k.H id
  linarith only [b,l,ξ.given_le_H z s]

theorem score_chain (h : ν.Push μ p) (q : F → B) (a : E) :
    commonScore h q a + privateScore h q id a = -log (μ.p a) := by
  have e (w) : surprise ν q w - ν.charge q p w + ν.charge (id ∘ p) q w =
      (-log (μ.p (p w))) := by
    have j : ν.mass (fun b => (q b,p b)) (q w,p w) =
        ν.mass (fun b => (p b,q b)) (p w,q w) := mass_congr fun _ => by simp [and_comm]
    simp only [id_comp,surprise,charge,j,h (p w)]
    ring
  rw [commonScore,privateScore,← expect_sub,← expect_add]
  exact ((h.conditional a).expect_congr e).trans (h.conditional_fixed a (fun i => -log (μ.p i)))

theorem privateScore_bounds [Finite B] (h : ν.Push μ p) (q : F → B) (x : E → X) (a : E) :
    privateScore h q x a ∈ Icc 0 (-log (μ.p a)) := by
  refine ⟨?_,?_⟩
  · rw [← (h.conditional a).expect_const 0]
    exact (h.conditional a).expect_mono fun w => (charge_bounds ν (x ∘ p) q w).1
  refine le_trans (b := privateScore h q id a) ?_
    ((le_add_of_nonneg_left (commonScore_nonneg h q a)).trans_eq (score_chain h q a))
  apply (h.conditional a).expect_mono
  intro b
  rw [id_comp,charge,charge]
  apply sub_le_sub_left
  apply log_le_log (ν.mass_pos (fun w => (p w,q w)) b)
  apply Finset.sum_le_sum
  intro v _
  by_cases e : (p v,q v) = (p b,q b)
  · simp [((Prod.mk.inj e).1),((Prod.mk.inj e).2)]
  simp only [ite_eq_right e]
  split <;> simp [ν.p.nonneg]

end Rati.Condensation.TwoReader.Histogram

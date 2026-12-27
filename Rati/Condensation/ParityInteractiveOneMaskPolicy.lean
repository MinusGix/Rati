/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveOneMaskCosts
import Rati.Condensation.ParityInteractiveOneMaskPhase
import Rati.Condensation.ParityInteractiveOneLaws

/-!
# Admissible replies at the one-mask optimum
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive.OneMask
open Real Set Priority Priority.Diagonal Parallel TwoReader

open Local

variable {U S : Type} [Fintype U] {μ : Law U} {n : Noise} {u : Bool × U → Bool}
  {a b : Bool} {s : World U Unit → S}

/-- The first Boolean says whether to answer on a miss. The second
says whether to answer on a hit. Both switches may be off. -/
def Allowed (n : Noise) (a b : Bool) :=
  (n.p ≤ switchNoise.p ∧ a = true ∧ b = false) ∨ (switchNoise.p ≤ n.p ∧ a = false)

/-- The entire public partition, including the optional reply on a hit. -/
def Form (n : Noise) (μ : Law U) (s : World U Unit → S) :=
  ∃ u a b, Pure (Axis.ofMask μ) u (width n) ∧ Allowed n a b ∧
    ∀ w z, s w = s z ↔ record u a b w = record u a b z

theorem Form.two (f : Form n μ s) : Transcript 2 s := by
  obtain ⟨u,a,b,_,_,e⟩ := f
  exact (record_reply u a b).transcript.rename e

theorem Form.event (f : Form n μ s) : Weak.HasEvent μ (width n) := by
  obtain ⟨u,_,_,k,_,_⟩ := f
  have t : OneWay.Test (Axis.ofMask μ) (record u false false) (width n) := ⟨_,k,stop_eq u⟩
  exact t.event

/-- Answering on a hit always fits strictly inside the first budget. -/
theorem hit_lt (n : Noise) : width n / 2 * binEntropy n.p < value n := by
  have h := width_mem n
  have l := binary_chord h.1.le h.2.le
  have r := mul_le_mul_of_nonneg_left (binEntropy_le_log_two (p := n.p)) h.1.le
  apply lt_of_lt_of_le _ (side_half n (width_unit_mem n))
  linarith only [l,r,mul_pos h.1 (entropy_pos n)]

theorem tail_joint (h : switchNoise.p ≤ n.p) :
    joint n.p (width n) 0 = value n := by rw [value,after h,OneWay.marked]

/-- The receiver always uses its whole budget. At least one further
cost is tight, enough to forbid any private surplus. -/
theorem Form.costs (f : Form n μ s) :
    let c := raw n μ s
    c ≤ (value n,value n,value n) ∧ c.2.1 = value n ∧ (c.1 = value n ∨ c.2.2 = value n) := by
  obtain ⟨u,a,b,k,v,e⟩ := f
  dsimp only
  have t : raw n μ s = raw n μ (record u a b) := tableCosts_congr _ _ _ e
  rw [t]
  rcases v with ⟨l,rfl,rfl⟩|⟨h,rfl⟩
  · rw [miss_costs n k,show side n.p (width n) = value n from rfl,
      before l,← Dialogue.full_eq,← full l]
    exact ⟨⟨le_rfl,le_rfl,nonneg n⟩,rfl,.inl rfl⟩
  cases b
  · rw [stop_costs n k,tail_joint h]
    exact ⟨⟨nonneg n,le_rfl,le_rfl⟩,rfl,.inr rfl⟩
  rw [hit_costs n k,tail_joint h]
  exact ⟨⟨(hit_lt n).le,le_rfl,le_rfl⟩,rfl,.inr rfl⟩

theorem Form.price (f : Form n μ s) : maxExcess (raw n μ s) = value n := by
  obtain ⟨c,e,_⟩ := f.costs
  exact (maxExcess_le.mpr c).antisymm
    (e.symm.trans_le ((le_max_right _ _).trans (le_max_left _ _)))

theorem allowed (k : Pure (Axis.ofMask μ) u (width n))
    (c : maxExcess (raw n μ (record u a b)) ≤ value n) : Allowed n a b := by
  cases a
  · right
    refine ⟨?_,rfl⟩
    have j := (maxExcess_le.mp c).2.2
    have bound : joint n.p (width n) 0 ≤ value n := by
      cases b
      · rwa [stop_costs n k] at j
      rwa [hit_costs n k] at j
    have t : OneWay.cost n (width n) ≤ value n := max_le le_rfl bound
    exact le_of_not_gt fun h => ((helps n).mpr h).not_ge
      ((OneWay.upper n (width_unit_mem n)).trans t)
  cases b
  · left
    rw [miss_costs n k,← reply_costs] at c
    rcases (optimal_rates (width_unit_mem n) (Or.inr rfl) c).2 with h|h
    · exact ⟨h.1,rfl,rfl⟩
    exact False.elim (one_ne_zero h.2)
  have m := (maxExcess_le.mp c).1
  rw [always_cost] at m
  exact False.elim ((bit_bound n).not_ge m)

end Rati.Condensation.NoisyParity.Masks.Interactive.OneMask

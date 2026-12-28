/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.HighCutoffs

/-!
# One binary entry witnesses the cutoff of a whole channel

The alternative between permanence and a finite last order
requires no structure on the reports. On a mixed common source
any positive finite cutoff is already witnessed by a
single binary tag with the same cutoff.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Function Marginal Marginal.Arithmetic
variable {E J X D : Type} [Fintype E] [Fintype J] [Fintype D] {μ : Law E} {σ : Law J}
    {x : Bool → E → X} {j : E → J} {K : Channel E D ℝ} {r : ℕ}

theorem cutoff_of_not_fraction (l : 1 ≤ r)
    (v : ∃ n, 0 < n ∧ ExactCode μ x K n r 0) (h : ¬ FreeFraction (ExactCode μ x K)) :
    ∃ k, r ≤ k ∧ ExactCutoff (ExactCode μ x K) k := by
  classical
  let P (s : ℕ) := ∃ n, 0 < n ∧ ExactCode μ x K n s 0
  have w : ∃ s, ¬ P s := by
    by_contra! d
    exact h (FreeOrders.fraction fun t =>
      ⟨_,t+1,(d (t+1)).choose_spec.1,Nat.lt_succ_self t,(d (t+1)).choose_spec.2⟩)
  have a : r < Nat.find w := by
    obtain ⟨n,p,b⟩ := v
    exact lt_of_not_ge fun z => Nat.find_spec w ⟨n,p,b.mono le_rfl z⟩
  obtain ⟨k,e⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt a)
  refine ⟨k,by omega,(exact_cutoff_iff (by omega)).mpr ⟨?_,?_⟩⟩
  · exact not_not.mp (Nat.find_min w (show k < Nat.find w by omega))
  change ¬ P k.succ
  rw [← e]
  exact Nat.find_spec w

theorem finite_cutoff_entry_iff (u : μ.Push σ j) (read : ∀ i, FactorsThrough j (x i))
    (common : info μ x = μ.H j) (m : Mixed σ) :
    ExactCutoff (ExactCode μ x K) (r+1) ↔
      (∃ n, 0 < n ∧ ExactCode μ x K n (r+1) 0) ∧ ∃ e d, K e d ∈ cutoffBits σ (r+1) := by
  rw [exact_cutoff_iff (Nat.succ_pos r)]
  refine and_congr_right fun a => ⟨?_,?_⟩
  · obtain ⟨p,n,t⟩ := (order_iff_rows u read common).mp a
    intro h
    by_contra! b
    apply h
    refine (finite_order_events_iff u read common m (Nat.succ_pos r)).mpr ⟨p,fun e d => ?_⟩
    rcases ((K e).nonneg d).eq_or_lt with z|z
    · rw [← z]
      exact ⟨0,fun _ => false,by simpa using (below_succ.mp
        (OrthogonalBelow.zero (μ := σ) (m := 0) (k := r+1+1)))⟩
    rcases ((K e).le_one d).eq_or_lt with o|o
    · rw [o]
      exact ⟨0,fun _ => true,by simpa using (below_succ.mp
        (OrthogonalBelow.zero (μ := σ) (m := 0) (k := r+1+1)))⟩
    have c : K e d ∈ finiteBits σ r := ⟨⟨z,o⟩,n,row_event (t e).choose_spec d⟩
    by_contra k
    exact b e d (cutoffBits_iff.mpr ⟨c,fun g => k g.2⟩)
  rintro ⟨e,d,t⟩ v
  obtain ⟨p,g⟩ := cutoffBits_iff.mp t
  exact g ⟨p.1,((finite_order_events_iff u read common m (Nat.succ_pos r)).mp v).2 e d⟩

theorem fraction_iff_pair_of_stable (u : μ.Push σ j) (read : ∀ i, FactorsThrough j (x i))
    (common : info μ x = μ.H j) (m : Mixed σ)
    (g : (eligible σ) = ∅ ∨ sourceField σ = algebraicField σ) :
    FreeFraction (ExactCode μ x K) ↔ ∃ n, 0 < n ∧ ExactCode μ x K n 2 0 := by
  constructor
  · intro a
    obtain ⟨n,s,l,k,b⟩ := a.orders 1
    exact ⟨n,l,b.mono le_rfl k⟩
  intro v
  by_contra h
  obtain ⟨_|r,l,a⟩ := cutoff_of_not_fraction (by decide : 1 ≤ 2) v h
  · omega
  have t : 1 ≤ r := by omega
  obtain ⟨_,e,d,c⟩ := (finite_cutoff_entry_iff u read common m).mp a
  obtain ⟨b,p⟩ := (cutoffBits_nonempty_iff m t).mp ⟨_,c⟩
  exact g.elim b.ne_empty ((strict_stage_iff t).mp ⟨_,le_rfl,p⟩)

end Rati.Condensation.TwoReader.Experiment

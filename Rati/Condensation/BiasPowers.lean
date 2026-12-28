/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.FiniteBits
import Rati.Condensation.DrawCompose

/-!
# Powers and complementation preserve isolation on every source

One nonconstant bit gives a dense set of biases at the same order.
Repeated AND and complementation suffice. This result does not
require a mixing assumption or algebraicity.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Arithmetic
open Finset Function Rati.Learning

open Filter Topology Set TwoReader TwoReader.Experiment
variable {E : Type} [Fintype E] {σ : Law E} {r : ℕ} {x : ℝ}

theorem finiteBits_compl (h : x ∈ finiteBits σ r) : 1 - x ∈ finiteBits σ r := by
  obtain ⟨p,n,a⟩ := h
  obtain ⟨_,b⟩ := (event_toss p).mp a
  exact ⟨⟨sub_pos.mpr p.2,sub_lt_self _ p.1⟩,n,row_event b false⟩

theorem finiteBits_pow (h : x ∈ finiteBits σ r) {k : ℕ} (l : 0 < k) :
    x^k ∈ finiteBits σ r := by
  obtain ⟨p,n,a⟩ := h
  obtain ⟨_,b⟩ := (event_toss p).mp a
  have v : x^k ∈ Ioo (0 : ℝ) 1 := ⟨pow_pos p.1 _,pow_lt_one₀ p.1.le p.2 l.ne'⟩
  let f : (Fin k → Bool) → Bool := fun w => decide (w = fun _ => true)
  have y : ((toss x p).iid k).mass f true = x^k := by
    rw [mass,Finset.sum_eq_single (fun _ => true)]
    · simp [f,iid_apply,toss]
    · intro w _ u
      simp [f,u]
    · simp
  have g : ((toss x p).iid k).Push (toss (x^k) v) f := by
    have t := ((toss x p).iid k).mass_sum f
    rw [Fintype.sum_bool,y] at t
    rintro (_|_)
    · exact (eq_sub_of_add_eq' t)
    exact y
  exact ⟨v,_,(event_toss v).mpr (b.join (IsolatedDraw.zero g) (by simp))⟩

/-- The biases (1 - x^k)^m cross any desired point with successive
steps no larger than x^k. -/
theorem dense_of_powers {S : Set ℝ} (h : x ∈ S) (p : x ∈ Ioo (0 : ℝ) 1)
    (c : ∀ y ∈ S, 1 - y ∈ S) (b : ∀ y ∈ S, ∀ m : ℕ, 0 < m → y^m ∈ S)
    {V : Set ℝ} (o : IsOpen V) (n : (V ∩ Ioo (0 : ℝ) 1).Nonempty) :
    (V ∩ S).Nonempty := by
  obtain ⟨t,u,l,w⟩ := n
  obtain ⟨ε,e,d⟩ := Metric.isOpen_iff.mp o t u
  have a := tendsto_pow_atTop_nhds_zero_of_lt_one p.1.le p.2
  obtain ⟨k,i,j⟩ := ((eventually_gt_atTop 0).and (a.eventually_lt_const e)).exists
  let q := 1 - x^k
  have s : q ∈ S := c _ (b _ h _ i)
  have z : 0 < q := sub_pos.mpr (pow_lt_one₀ p.1.le p.2 i.ne')
  have f : q < 1 := sub_lt_self _ (pow_pos p.1 _)
  have v : ∃ m : ℕ, q^m < t :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one z.le f).eventually_lt_const l).exists
  have g := Nat.find_spec v
  have pos : 0 < Nat.find v := Nat.pos_of_ne_zero fun y =>
    w.not_ge (by rw [y,pow_zero] at g; exact g.le)
  obtain ⟨m,rfl'⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  refine ⟨_,d ?_,b _ s _ pos⟩
  rw [Metric.mem_ball,Real.dist_eq,abs_sub_comm,abs_of_pos (sub_pos.mpr g),rfl',pow_succ]
  have le : t ≤ q^m := le_of_not_gt (Nat.find_min v (by omega : m < Nat.find v))
  have r : q^m ≤ 1 := pow_le_one₀ z.le f.le
  have step : q^m - q^m*q ≤ x^k := by
    rw [← mul_one_sub,show 1-q = x^k by simp [q]]
    exact mul_le_of_le_one_left (pow_nonneg p.1.le _) r
  exact lt_of_le_of_lt ((sub_le_sub le le_rfl).trans step) j

theorem finiteBits_dense (a : (finiteBits σ r).Nonempty) {V : Set ℝ}
    (o : IsOpen V) (n : (V ∩ Ioo (0 : ℝ) 1).Nonempty) :
    (V ∩ finiteBits σ r).Nonempty := by
  obtain ⟨x,b⟩ := a
  exact dense_of_powers b b.1 (fun _ => finiteBits_compl)
    (fun _ h _ l => finiteBits_pow h l) o n

end Rati.Condensation.Law.Marginal.Arithmetic

/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RatiSLT.InductionEvidence

/-!
# The query cost of a successful draw

A fresh query chooses a source. Success ends the search. Failure may
lead to any new plan, including randomized choices and early stopping.
An expected budget buys arbitrarily high success probability iff it
covers the best attainable cost per success, when a best source exists.

This is an oracle model. Charges are for new draws. Internal computation
and the construction of the sources are separate issues.
-/

noncomputable section
namespace Rati.SLT.Disclosure

open Filter
open scoped Topology

namespace Search

variable {I : Type*}

/-- Each query has the stated conditional success probability even
after earlier failures. The price is its conditional expected cost. -/
structure Source (I : Type*) where
  prob : I → ℝ
  price : I → ℝ
  unit : ∀ i, 0 ≤ prob i ∧ prob i ≤ 1
  nonneg : ∀ i, 0 ≤ price i

inductive Plan (I : Type*) where
  | stop
  | draw (i : I) (miss : Plan I)
  | mix (t : Set.Icc (0:ℝ) 1) (a b : Plan I)

namespace Source

variable (s : Source I)

def hit (s : Source I) : Plan I → ℝ
  | .stop => 0
  | .draw i x => s.prob i + (1-s.prob i) * s.hit x
  | .mix t x y => t.val * s.hit x + (1-t.val) * s.hit y

def work (s : Source I) : Plan I → ℝ
  | .stop => 0
  | .draw i x => s.price i + (1-s.prob i) * s.work x
  | .mix t x y => t.val * s.work x + (1-t.val) * s.work y

def Can (B : ℝ) : Prop := ∀ ε : ℝ, 0 < ε → ∃ p : Plan I, 1-ε ≤ s.hit p ∧ s.work p ≤ B

theorem valid (p : Plan I) : 0 ≤ s.hit p ∧ s.hit p ≤ 1 ∧ 0 ≤ s.work p := by
  induction p with
  | stop => simp [hit, work]
  | draw i x h =>
    have hf := sub_nonneg.mpr (s.unit i).2
    rw [hit, work]
    exact ⟨add_nonneg (s.unit i).1 (mul_nonneg hf h.1),
      by linarith [mul_le_mul_of_nonneg_left h.2.1 hf],
      add_nonneg (s.nonneg i) (mul_nonneg hf h.2.2)⟩
  | mix t x y h k =>
    have ht := sub_nonneg.mpr t.prop.2
    rw [hit, work]
    exact ⟨add_nonneg (mul_nonneg t.prop.1 h.1) (mul_nonneg ht k.1),
      by linarith [mul_le_mul_of_nonneg_left h.2.1 t.prop.1, mul_le_mul_of_nonneg_left k.2.1 ht],
      add_nonneg (mul_nonneg t.prop.1 h.2.2) (mul_nonneg ht k.2.2)⟩

theorem lower {C : ℝ} (h : ∀ i, C * s.prob i ≤ s.price i) (p : Plan I) :
    C * s.hit p ≤ s.work p := by
  induction p with
  | stop => simp [hit, work]
  | draw i x ih =>
    rw [hit, work, mul_add, mul_left_comm C]
    exact add_le_add (h i) (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (s.unit i).2))
  | mix t x y a b =>
    rw [hit, work, mul_add, mul_left_comm C t.val, mul_left_comm C (1-t.val)]
    exact add_le_add (mul_le_mul_of_nonneg_left a t.prop.1)
      (mul_le_mul_of_nonneg_left b (sub_nonneg.mpr t.prop.2))

theorem necessary {B C : ℝ} (h : ∀ i, C * s.prob i ≤ s.price i) (hc : 0 < C)
    (hb : s.Can B) : C ≤ B := by
  by_contra! l
  obtain ⟨p, hp, he⟩ := hb ((C-B)/C/2) (by have := sub_pos.mpr l; positivity)
  have e : C * ((C-B)/C/2) = (C-B)/2 := by field_simp
  linarith [mul_le_mul_of_nonneg_left hp hc.le, s.lower h p]

def repeatDraw (i : I) : ℕ → Plan I
  | 0 => .stop
  | n+1 => .draw i (repeatDraw i n)

theorem repetition (i : I) (n : ℕ) :
    s.hit (repeatDraw i n) = 1-(1-s.prob i)^n ∧
      s.prob i * s.work (repeatDraw i n) = s.price i * s.hit (repeatDraw i n) := by
  induction n with
  | zero => simp [repeatDraw, hit, work]
  | succ n ih =>
    rw [repeatDraw, hit, work, pow_succ]
    constructor
    · rw [ih.1]; ring
    · rw [mul_add, mul_left_comm (s.prob i) (1-s.prob i), ih.2]; ring

theorem sufficient {i : I} {B : ℝ} (hi : 0 < s.prob i) (cheap : s.price i ≤ B * s.prob i) :
    s.Can B := by
  intro ε hε
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr (s.unit i).2)
    (show 1 - s.prob i < 1 by linarith)
  obtain ⟨n, hn⟩ := (ht.eventually (ge_mem_nhds hε)).exists
  obtain ⟨eq, cost⟩ := s.repetition i n
  refine ⟨repeatDraw i n, by rw [eq]; linarith, ?_⟩
  apply le_of_mul_le_mul_left _ hi
  rw [cost, mul_comm _ B]
  exact (mul_le_of_le_one_right (s.nonneg _) (s.valid _).2.1).trans cheap

theorem optimal {i : I} {C : ℝ} (hi : 0 < s.prob i) (hc : 0 < C)
    (h : ∀ j, C * s.prob j ≤ s.price j) (attain : s.price i = C * s.prob i) (B : ℝ) :
    s.Can B ↔ C ≤ B :=
  ⟨s.necessary h hc, fun le => s.sufficient hi
    (attain.le.trans (mul_le_mul_of_nonneg_right le hi.le))⟩

end Source
end Search

end Rati.SLT.Disclosure

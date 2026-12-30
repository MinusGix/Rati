/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Bridge.Activation

/-!
# How much demand can move before the optimal trigger changes?

Keep a fraction 1 − r of the reference law. An adversary redistributes
the remaining mass among the modeled blocks. Testing all single-block
destinations suffices, even though the challenger can replace the entire
trigger set. Each endpoint can be certified by a shared-cost allocation.
-/

namespace Rati.Bridge.ActivationShift

open Rati.Learning Rati.Bridge.Activation

variable {B A : Type} [Fintype B] (μ : ProbDist B ℚ) (u : B → A → ℚ) (d : A)
    {r : ℚ} (lo : 0 ≤ r) (hi : r ≤ 1)

def robust : Prop :=
  ∀ ν : ProbDist B ℚ, ∀ a, (ProbDist.mix r lo hi μ ν).expect (fun b => u b a) ≤
    (ProbDist.mix r lo hi μ ν).expect (fun b => u b d)

def margin (a : A) := μ.expect (fun b => u b d) - μ.expect (fun b => u b a)

/-- The test is affine in the contaminating distribution for each competitor. -/
theorem endpoints :
    robust μ u d lo hi ↔ ∀ b a,
      r * (u b a - u b d) ≤ (1-r) * margin μ u d a := by
  classical
  constructor
  · intro h b a
    have atPoint := h (.dirac b) a
    rw [ProbDist.expect_mix, ProbDist.expect_mix, ProbDist.expect_dirac,
      ProbDist.expect_dirac] at atPoint
    unfold margin
    linarith
  · intro h ν a
    have bound := ν.expect_mono (fun b => h b a)
    rw [ProbDist.expect_const_mul, ProbDist.expect_sub, ProbDist.expect_const] at bound
    unfold margin at bound
    rw [ProbDist.expect_mix, ProbDist.expect_mix]
    linarith

/-- A tie at the threshold preserves optimality. A strict competitor at
any destination makes every larger admissible fraction unsafe. -/
theorem radius_iff (best : ∀ a, 0 ≤ margin μ u d a) :
    robust μ u d lo hi ↔ ∀ b a, u b d < u b a →
      r ≤ margin μ u d a / (margin μ u d a + (u b a - u b d)) := by
  rw [endpoints]
  have eq (b : B) (a : A) (h : u b d < u b a) :
      r * (u b a - u b d) ≤ (1-r) * margin μ u d a ↔
      r ≤ margin μ u d a / (margin μ u d a + (u b a - u b d)) := by
    rw [le_div_iff₀ (add_pos_of_nonneg_of_pos (best a) (sub_pos.mpr h))]
    constructor <;> intro <;> linarith
  refine ⟨fun h b a pos => (eq b a pos).mp (h b a), ?_⟩
  intro h b a
  rcases lt_or_ge (u b d) (u b a) with pos | small
  · exact (eq b a pos).mpr (h b a pos)
  · exact (mul_nonpos_of_nonneg_of_nonpos lo (sub_nonpos.mpr small)).trans
      (mul_nonneg (sub_nonneg.mpr hi) (best a))

section Certificates

variable {S : Type} [Fintype S] [DecidableEq S] [DecidableEq B]
    {I : B → Type} [∀ b, Fintype (I b)]
    (signal : ∀ b, I b → S) (gain : ∀ b, I b → ℚ) (fee : B → ℚ)

def utility (b : B) (T : Finset S) :=
  (∑ i with signal b i ∈ T, gain b i) - if ∃ i, signal b i ∈ T then fee b else 0

/-- Completeness and soundness at every endpoint. No enumeration of the
power set of signals is needed to check a proposed common radius. -/
theorem certified_iff (nonneg : ∀ b, 0 ≤ fee b) (T : Finset S) :
    robust μ (utility signal gain fee) T lo hi ↔
    ∀ b, let ν := ProbDist.mix r lo hi μ (.dirac b)
         ∃ x, check (signals signal) (gross ν signal gain) (fun k => ν k * fee k) T x = true := by
  constructor
  · intro ok b
    let ν := ProbDist.mix r lo hi μ (.dirac b)
    apply check_complete _ _ _ (fun k => mul_nonneg (ν.nonneg k) (nonneg k))
    intro U
    have h := ok (.dirac b) U
    unfold utility at h
    rw [aggregate, aggregate] at h
    exact h
  · intro cert
    apply (endpoints ..).mpr
    intro b U
    obtain ⟨x, ok⟩ := cert b
    have h := check_sound _ _ _ _ _ ok U
    rw [← aggregate, ← aggregate, ProbDist.expect_mix, ProbDist.expect_mix,
      ProbDist.expect_dirac, ProbDist.expect_dirac] at h
    unfold margin utility
    linarith

end Certificates
end Rati.Bridge.ActivationShift

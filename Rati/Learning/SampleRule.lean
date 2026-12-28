/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.EmpiricalFrequency

/-!
# Randomized classification from finite samples

The observation alphabet is finite. The family of laws and
the requested answers can be arbitrary. A rule assigns a
subprobability to the answers, allowing abstention. Every
ordinary finite decision channel gives such a rule.
-/

noncomputable section
namespace Rati.Learning.Classification
open Function Set Filter Topology

structure Rule (X A : Type*) where
  prob : X → A → ℝ
  nonneg : ∀ x a, 0 ≤ prob x a
  total : ∀ x (s : Finset A), ∑ a ∈ s, prob x a ≤ 1

variable {X E A : Type*} [Fintype E] {N : ℕ}

def Rule.ofChannel [Fintype A] (K : Channel X A ℝ) : Rule X A where
  prob x := (K x).prob
  nonneg x := (K x).nonneg
  total x _ :=
    (Finset.sum_le_univ_sum_of_nonneg fun a => (K x).nonneg a).trans (K x).sum_eq_one.le

open Classical in
def Rule.pure (f : X → A) : Rule X A where
  prob x a := if a = f x then 1 else 0
  nonneg _ _ := by split <;> simp
  total x s := by
    rw [Finset.sum_ite_eq']
    split <;> simp

open Classical in
/-- Choose uniformly from a finite list. Abstain on the empty list. -/
def Rule.guess (f : X → Finset A) : Rule X A where
  prob x a := if a ∈ f x then ((f x).card : ℝ)⁻¹ else 0
  nonneg _ _ := by split <;> positivity
  total x s := by
    by_cases g : (f x).Nonempty
    · rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,← div_eq_mul_inv]
      exact (div_le_one (Nat.cast_pos.mpr (Finset.card_pos.mpr g))).mpr
        (Nat.cast_le.mpr (Finset.card_le_card (fun _ h => (Finset.mem_filter.mp h).2)))
    simp [Finset.not_nonempty_iff_eq_empty.mp g]

theorem Rule.le_one (C : Rule X A) (x : X) (a : A) : C.prob x a ≤ 1 := by
  simpa using C.total x {a}

theorem Rule.pair (C : Rule X A) (x : X) {a b : A} (h : a ≠ b) :
    C.prob x a + C.prob x b ≤ 1 := by
  classical
  simpa [h] using C.total x {a,b}

variable (C : Rule (Fin N → E) A)

/-- Polynomial extension of the answer probability to the full
coordinate space. It agrees with the i.i.d. experiment on laws. -/
def Rule.response (p : E → ℝ) (a : A) :=
  ∑ w : Fin N → E, (∏ i, p (w i)) * C.prob w a

theorem Rule.response_eq (p : ProbDist E ℝ) (a : A) :
    C.response p.prob a = (p.iid N).expect (fun w => C.prob w a) := rfl

theorem Rule.response_continuous (a : A) :
    Continuous fun p => C.response p a := by
  unfold response
  refine continuous_finsetSum _ fun w _ => ?_
  have h : Continuous fun p : E → ℝ => ∏ i, p (w i) :=
    continuous_finsetProd _ fun i _ => continuous_apply (w i)
  exact h.mul continuous_const

theorem Rule.response_total (p : ProbDist E ℝ) (s : Finset A) :
    (∑ a ∈ s, C.response p.prob a) ≤ 1 := by
  have b := (p.iid N).expect_mono (fun w => C.total w s)
  rw [ProbDist.expect_const] at b
  unfold Rule.response
  rw [Finset.sum_comm]
  simpa only [ProbDist.expect,Finset.mul_sum,ProbDist.iid_apply] using b

theorem Rule.response_le_one (p : ProbDist E ℝ) (a : A) : C.response p.prob a ≤ 1 := by
  simpa using C.response_total p {a}

theorem Rule.response_pair (p : ProbDist E ℝ) {a b : A} (h : a ≠ b) :
    C.response p.prob a + C.response p.prob b ≤ 1 := by
  classical
  simpa [h] using C.response_total p {a,b}

/-- Even with an infinite answer space, only finitely many answers can
have substantial probability on any of the sample laws. -/
theorem Rule.finite_responses {b : ℝ} (hb : 0 < b) :
    {a | ∃ p : ProbDist E ℝ, b ≤ C.response p.prob a}.Finite := by
  classical
  have fin (w : Fin N → E) : {a | b ≤ C.prob w a}.Finite := by
    by_contra h
    obtain ⟨k,hk⟩ := exists_nat_gt (1 / b)
    obtain ⟨s,hs,he⟩ := Set.Infinite.exists_subset_card_eq h k
    have hle := (Finset.sum_le_sum (s := s) (f := fun _ => b)
      (g := C.prob w) (fun _ ha => hs ha)).trans (C.total w s)
    rw [Finset.sum_const,nsmul_eq_mul,he] at hle
    exact (not_lt.mpr hle) ((div_lt_iff₀ hb).mp hk)
  apply (finite_iUnion fin).subset
  rintro a ⟨p,h⟩
  have ne : (Finset.univ : Finset (Fin N → E)).Nonempty := by
    by_contra ht
    have t := (p.iid N).sum_eq_one
    rw [Finset.not_nonempty_iff_eq_empty.mp ht,Finset.sum_empty] at t
    exact zero_ne_one t
  obtain ⟨w,_,hw⟩ := Finset.exists_max_image _ (fun v => C.prob v a) ne
  refine mem_iUnion.mpr ⟨w,h.trans ?_⟩
  rw [C.response_eq,← (p.iid N).expect_const (C.prob w a)]
  exact ProbDist.expect_mono _ (fun v => hw v (Finset.mem_univ _))

end Rati.Learning.Classification

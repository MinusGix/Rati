/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.FittingScore

/-!
# Uniqueness of a contact score on the support

Tilt the reference law in the direction of the difference
between two scores. The expected difference changes to first
order by its second moment. A quadratic allowance then forces
that second moment to vanish.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Histogram.Fitting
open Real Set Rati.Learning Law Relative ProbDist Function Filter Topology

variable {E : Type} [Fintype E] {f : ProbDist E ℝ → ℝ} {μ : Law E}
    {P Q : ProbDist E ℝ} {l g : E → ℝ}

theorem tilt_test (P : ProbDist E ℝ) (d : E → ℝ) (m : P.expect d = 0)
    (C : ℝ) (c : 0 ≤ C)
    (h : ∀ Q : ProbDist E ℝ, (∀ i, Q i ≤ 3 / 2 * P i) →
      Q.expect d ≤ C * chi Q.prob P.prob) : P.expect (fun i => d i ^ 2) = 0 := by
  let M := ∑ i, |d i|
  let s := (2 * (M + C + 1))⁻¹
  have mp : 0 ≤ M := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have sp : 0 < s := by unfold s; positivity
  have inv : 2 * (M + C + 1) * s = 1 := mul_inv_cancel₀ (by positivity)
  have b (i : E) : |s * d i| ≤ 1/2 := by
    rw [abs_mul,abs_of_pos sp]
    have u : |d i| ≤ M :=
      Finset.single_le_sum (f := fun i => |d i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    linarith only [inv,sp,mul_le_mul_of_nonneg_left u sp.le,mul_nonneg c sp.le]
  let Q : ProbDist E ℝ := {
    prob := fun i => P i * (1 + s * d i)
    nonneg := fun i => mul_nonneg (P.nonneg i) (by linarith only [(abs_le.mp (b i)).1])
    sum_eq_one := by
      have e (i) : P i * (1 + s * d i) = P i + s * (P i * d i) := by ring
      simp_rw [e,Finset.sum_add_distrib,P.sum_eq_one,← Finset.mul_sum]
      rw [expect] at m
      rw [m,mul_zero,add_zero] }
  have ok (i : E) : Q i ≤ 3 / 2 * P i := by
    change P i * _ ≤ _
    rw [mul_comm (3 / 2 : ℝ)]
    exact mul_le_mul_of_nonneg_left (by linarith only [(abs_le.mp (b i)).2]) (P.nonneg _)
  have e : Q.expect d = s * P.expect (fun i => d i ^ 2) := by
    rw [← zero_add (s * _),← m]
    simp only [expect,Q,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have v : chi Q.prob P.prob = s ^ 2 * P.expect (fun i => d i ^ 2) := by
    rw [chi,expect,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases a : P i = 0
    · simp [a]
    dsimp [Q]
    field_simp
    ring
  have k := h Q ok
  rw [e,v] at k
  have l : C * s < 1 := by linarith only [inv,sp,mul_nonneg mp sp.le]
  have u : 0 ≤ P.expect (fun i => d i ^ 2) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (P.nonneg i) (sq_nonneg _)
  by_contra t
  linarith only [k,mul_lt_mul_of_pos_right l (mul_pos sp (lt_of_le_of_ne u (Ne.symm t)))]

/-- A supporting score from below, normalized to have the correct
mean. Only perturbations inside the face of P are tested. -/
def Contact (f : ProbDist E ℝ → ℝ) (P : ProbDist E ℝ) (l : E → ℝ) : Prop :=
  P.expect l = f P ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ Q : ProbDist E ℝ, (∀ i, Q i ≤ 3 / 2 * P i) →
    Q.expect l ≤ f Q + C * chi Q.prob P.prob

def Agrees (f : ProbDist E ℝ → ℝ) (P : ProbDist E ℝ) : Prop :=
  ∀ ⦃l g⦄, Contact f P l → Contact f P g → ∀ i, 0 < P i → l i = g i

theorem Tangent.contact (t : Tangent f P g) (k : Contact f P l)
    (i : E) (u : 0 < P i) : l i = g i := by
  obtain ⟨e,B,c,r⟩ := k
  obtain ⟨m,C,h,b⟩ := t
  let d := fun j => l j - g j
  have z : P.expect d = 0 := by simp only [d,expect_sub,m,e,sub_self]
  have v : P.expect (fun i => d i ^ 2) = 0 := by
    refine tilt_test P d z (C+B) (by positivity) fun Q a => ?_
    have w := b Q fun j => by linarith only [a j,P.nonneg j]
    simp only [d,expect_sub]
    linarith only [r Q a,w]
  have r : P i * d i ^ 2 ≤ P.expect (fun j => d j ^ 2) :=
    Finset.single_le_sum (f := fun j => P j * d j ^2)
      (fun j _ => mul_nonneg (P.nonneg j) (sq_nonneg _)) (Finset.mem_univ i)
  rw [v] at r
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm (nonpos_of_mul_nonpos_right r u) (sq_nonneg _)))

theorem Tangent.agrees (t : Tangent f P g) : Agrees f P :=
  fun _ _ a b i u => (t.contact a i u).trans (t.contact b i u).symm

theorem Score.contact (k : Score f μ l) (a : μ.p.expect l = f μ.p) : Contact f μ.p l :=
  ⟨a,3,by norm_num,fun Q e => k.minor Q fun i => by linarith only [e i,μ.p.nonneg i]⟩

theorem Tangent.agree (t : Tangent f P g) (e : P.expect l = f P)
    (k : ∀ Q : ProbDist E ℝ, (∀ i, Q i ≤ 3 / 2 * P i) →
      Q.expect l ≤ f Q + 3 * chi Q.prob P.prob) (i : E) (u : 0 < P i) : l i = g i :=
  t.contact ⟨e,3,by norm_num,k⟩ i u

end Rati.Condensation.TwoReader.Histogram.Fitting

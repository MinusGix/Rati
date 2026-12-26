/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityTesting
import Rati.Condensation.ParitySampling

/-!
# A reliable finite sample test must sometimes abstain

The necessity result allows any randomized test of a full world
sample, even one given both latent bit maps. It also applies to
the executable procedure using only the observed reports.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Refined.Fit
open Real Set TwoReader Masks Words Law Rati.Learning

variable {E X : Type} [Fintype E] {n : Noise} {μ : Law E} {x : Bool → E → X}
  {b : E → Bool × Bool}
open Priority

instance : Fintype Verdict where
  elems := {.noGain,.helps,.undecided}
  complete := by rintro (_|_|_) <;> simp

def frequency {N : ℕ} (μ : Law E) (C : Channel (Fin N → E) Verdict ℝ) (a : Verdict) :=
  (μ.iid N).p.expect (fun w => C w a)

variable {N : ℕ} {C : Channel (Fin N → E) Verdict ℝ} {δ : ℝ}

/-- Probability of a wrong definite answer under this population. -/
def Reliable (n : Noise) (μ : Law E) (C : Channel (Fin N → E) Verdict ℝ) (δ : ℝ) :=
  (Helps n → frequency μ C .noGain ≤ δ) ∧
    (¬ Helps n → frequency μ C .helps ≤ δ)

theorem frequencies (μ : Law E) (C : Channel (Fin N → E) Verdict ℝ) :
    frequency μ C .noGain + frequency μ C .helps + frequency μ C .undecided = 1 := by
  unfold frequency
  rw [← ProbDist.expect_add,← ProbDist.expect_add]
  refine Eq.trans ?_ ((μ.iid N).p.expect_const 1)
  apply ProbDist.expect_congr
  intro w
  have full : (Finset.univ : Finset Verdict) = {.noGain,.helps,.undecided} := rfl
  have eq := (C w).sum_eq_one
  rw [full,Finset.sum_insert (by decide),Finset.sum_insert (by decide),
    Finset.sum_singleton] at eq
  exact (add_assoc _ _ _).trans eq

/-- Reliability throughout the fixed conditional family suffices.
No special form of the algorithm is assumed. -/
theorem abstain (e : Experiment n μ x b)
    (safe : ∀ m : Noise, Reliable m (e.vary m) C δ) :
    1 - 2 * δ - 2 * √(N : ℝ) * |n.p - star.p| ≤ frequency μ C .undecided := by
  have unit (a : Verdict) (w : Fin N → E) : C w a ∈ Icc (0 : ℝ) 1 :=
    ⟨(C w).nonneg a,(C w).le_one a⟩
  have same : (e.vary n).p = μ.p := by
    ext w
    rw [Experiment.vary,Push.replace_apply,div_self ((Experiment.flips n).pos _).ne',mul_one]
  have eq (a) : frequency (e.vary n) C a = frequency μ C a := by
    simp only [frequency,ProbDist.expect,iid_apply,same]
  have base : Reliable n μ C δ := by
    have t := safe n
    unfold Reliable at t ⊢
    simp only [eq] at t
    exact t
  have total := frequencies μ C
  by_cases h : Helps n
  · have low := base.1 h
    have no : ¬ Helps Experiment.critical := fun k => (lt_irrefl star.p) ((helps_iff _).mp k)
    have top := (safe Experiment.critical).2 no
    have le := (abs_le.mp (e.testing Experiment.critical le_rfl N _ (unit .helps))).2
    change frequency μ C .helps - frequency (e.vary Experiment.critical) C .helps ≤
      2 * √(N : ℝ) * |n.p - star.p| at le
    linarith only [total,low,top,le]
  have low := base.2 h
  have le := e.limit_above N _ (unit .noGain) (δ := δ)
    (fun m high => (safe m).1 ((helps_iff m).mpr high))
  change frequency μ C .noGain ≤ δ + 2 * √(N : ℝ) * |n.p - star.p| at le
  linarith only [total,low,le]

variable [Fintype X] [DecidableEq X] [NeZero N]

def reportTest (x : Bool → E → X) (N k : ℕ) [NeZero N] :
    Channel (Fin N → E) Verdict ℝ :=
  Channel.ofDet fun w => assess k (reports x ∘ w)

theorem report_reliable (e : Experiment n μ x b) (k : ℕ) :
    Reliable n μ (reportTest x N k) (1 / 2^k) := by
  have h := assess_error e k N
  constructor
  · intro t
    refine le_trans ?_ h
    apply ProbDist.expect_mono
    intro w
    simp only [reportTest,Channel.ofDet_apply]
    split
    · rename_i eq
      rw [ite_eq_left (by rw [← eq]; exact fun no => no t)]
    split <;> norm_num
  intro t
  refine le_trans ?_ h
  apply ProbDist.expect_mono
  intro w
  simp only [reportTest,Channel.ofDet_apply]
  split
  · rename_i eq
    rw [ite_eq_left (by rw [← eq]; exact fun yes => t yes)]
  split <;> norm_num

theorem at_crossing (e : Experiment n μ x b) (atPeak : n.p = star.p) (k : ℕ) :
    1 - 2 / 2^k ≤ frequency μ (reportTest x N k) .undecided := by
  have h := abstain (C := reportTest x N k) e (fun m => report_reliable (e.varying m) k)
  rw [atPeak,sub_self,abs_zero,mul_zero,sub_zero,← mul_div_assoc,mul_one] at h
  exact h

end Rati.Condensation.NoisyParity.Refined.Fit

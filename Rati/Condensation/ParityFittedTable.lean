/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.ParityFittedLayer

/-!
# One decision table before any noise is specified

Condition on the observed count. Each conditional distribution
is uniform without knowing the true noise. Preserve both forecast
budgets and include the count itself in the shared record.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Fitted
open Real Set TwoReader Masks Rati.Learning Law ProbDist
open CountSimulation Universal

variable {n : ℕ} {c : ℝ}

def record (s : Input n → Input n) (w : Input n) := (s w,key w)

def forecasts (s : Input n → Input n) (x : Noise) (i : Bool) :=
  ((square x).iid n).p.expect (fun w => errors i w (s w))

theorem combine (t r : ℝ → ℝ) (h : ∀ u ∈ Icc (0 : ℝ) 1, Layer n u (t u) (r u)) :
    ∃ s : Input n → Input n, ∀ x : Noise,
      ((square x).iid n).H (record s) ≤
        ((square x).iid n).p.expect (fun w => n * r (frequency w)) + fee n + log (n+1:ℝ) ∧
      ∀ i, forecasts s x i ≤ ((square x).iid n).p.expect (fun w => n * t (frequency w)) := by
  obtain ⟨s,_,b⟩ := Cover.assemble (key (n:=n)) (fun _ _ => True)
    (fun w => n * r (frequency w)) (fee n) errors (fun _ w => n * t (frequency w)) (by
      intro A _ μ z k same
      obtain ⟨a⟩ := μ.nonempty
      have e (i) : frequency (z i) = frequency (z a) :=
        frequency_eq _ ((same i).trans (same a).symm)
      obtain ⟨s,c,d⟩ := h _ (frequency_mem (z a)) μ z e
      refine ⟨s,fun _ => trivial,?_,fun i => ?_⟩
      · simpa only [Function.comp_def,e,expect_const] using c
      simpa only [Function.comp_def,e,expect_const] using d i)
  refine ⟨s,fun x => ⟨?_,(b _ (flat x)).2⟩⟩
  let μ := (square x).iid n
  have hc : μ.H key ≤ log (n+1:ℝ) := (μ.H_card key).trans_eq (by simp)
  have hv := (b μ (flat x)).1
  rw [given,sub_le_iff_le_add] at hv
  exact hv.trans (add_le_add le_rfl hc)

/-- Converting the error constraint c·K to an averaged target
uses only the mean of K. The two sides need separate caps. -/
theorem fraction (hn : 0 < n) (r : ℝ → ℝ)
    (h : ∀ u ∈ Icc (0 : ℝ) 1, Layer n u (c * u) (r u)) :
    ∃ s : Input n → Input n, ∀ x : Noise,
      ((square x).iid n).H (record s) ≤
        ((square x).iid n).p.expect (fun w => n * r (frequency w)) + fee n + log (n+1:ℝ) ∧
      ∀ i, forecasts s x i ≤ n * (c * x.p) := by
  obtain ⟨s,b⟩ := combine (fun u => c*u) r h
  refine ⟨s,fun x => ⟨(b x).1,fun i => ((b x).2 i).trans_eq ?_⟩⟩
  have e (w : Input n) : n * (c * frequency w) = c * count (pattern w) := by
    rw [mul_left_comm,by_count w hn]
  simp_rw [e]
  rw [expect_const_mul,expected,mul_left_comm]

def bound (n : ℕ) := 3.43 + 4 * log (n+1:ℝ)

theorem common_table (hn : 0 < n) (hc : c ∈ Ioc (0 : ℝ) (1 / 2)) :
    ∃ s : Input n → Input n, ∀ x : Noise,
      ((square x).iid n).H (record s) ≤ n * base x.p c + bound n ∧
      ∀ i, forecasts s x i ≤ n * (c * x.p) := by
  obtain ⟨s,h⟩ := fraction (c:=c) hn (fun u => price u (c*u)) (fun _ hu => layer hn hc hu)
  refine ⟨s,fun x => ⟨(h x).1.trans ?_,(h x).2⟩⟩
  change ((square x).iid n).p.expect (trialCost c) + fee n + _ ≤ _
  rw [bound]
  linarith only [average x hn hc,fee_bound n]

end Rati.Condensation.NoisyParity.Words.Fitted

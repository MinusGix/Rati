/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.HistogramPeak
import Rati.Condensation.HistogramPremium
import Rati.Condensation.SharedPart

/-!
# The exact storage cost of a required statistic under independence

The joint charge cannot exceed either private charge if mutual
information is zero. No randomized refinement can lower the cost of
a required public statistic.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Histogram
open Real Set Rati.Learning Law ProbDist

variable {E F X T : Type} [Fintype E] [Fintype F] {μ : Law E} {x : Bool → E → X}

theorem independent_price (h : info μ x = 0) (s : E → T) :
    objective μ x s = max (μ.given s (x false)) (μ.given s (x true)) := by
  rw [objective,h,zero_add,max_eq_left]
  exact le_trans (by linarith only [μ.given_le_H s (x true)]) (le_max_left _ _)

theorem independent_free (h : info μ x = 0) : singleRate μ x = 0 := by
  let t : E → Unit := fun _ => ()
  refine le_antisymm (((singleRate_le x μ.push_id t).trans (tension_le μ x t)).trans_eq ?_)
    (singleRate_nonneg μ x)
  have g (i) : μ.given t (x i) = 0 := (μ.given_zero_iff _ _).mpr fun _ _ _ => rfl
  rw [independent_price h,g,g,max_self]

/-- If an exact statistical simulation forces the shared label to
reveal t, this price is unavoidable, including on hidden extensions. -/
theorem independent_minimum (h : info μ x = 0) (t : E → T)
    {ν : Law F} {p : F → E} (push : ν.Push μ p)
    {Y : Finset Bool → Type} {a : (B : Finset Bool) → F → Y B}
    (d : Decodes (fun i => x i ∘ p) a)
    (read : Function.FactorsThrough (t ∘ p) (a Finset.univ)) :
    worst μ x (raw x t) ≤ worst ν (fun i => x i ∘ p) a := by
  refine le_trans ?_ (lower ν d)
  rw [raw_worst,← objective_pull push,
    independent_price ((info_pull push x).trans h),independent_price ((info_pull push x).trans h)]
  exact max_le_max (ν.given_refine _ read).1 (ν.given_refine _ read).1

/-- One lab receives a constant, the other the full letter. -/
def quiet (i : Bool) (e : Bool) := if i then e else false

theorem quiet_info (μ : Law Bool) : info μ quiet = 0 := by
  have e : μ.H (reports quiet) = μ.H (quiet true) := μ.H_congr (by simp [reports,quiet])
  rw [info,joint_reports,e,add_sub_cancel_right]
  exact μ.H_const false

theorem quiet_price (μ : Law Bool) (n : ℕ) (s : Sample Bool n → T) :
    worst (μ.iid n) (words n quiet) (raw (words n quiet) s) = (μ.iid n).H s := by
  have h : info (μ.iid n) (words n quiet) = 0 := by rw [info_words,quiet_info,mul_zero]
  have e : (μ.iid n).given s (words n quiet false) = (μ.iid n).H s := by
    have g : (μ.iid n).H (fun w => (s w,words n quiet false w)) = (μ.iid n).H s :=
      (μ.iid n).H_congr (fun _ _ => ⟨fun e => congrArg Prod.fst e,fun e => Prod.ext e rfl⟩)
    rw [given,g,show (μ.iid n).H (words n quiet false) = 0 from
      (μ.iid n).H_const (fun _ => false),sub_zero]
  rw [raw_worst,independent_price h,e,max_eq_left ((μ.iid n).given_le_H _ _)]

theorem binary_counts {n : ℕ} : Function.FactorsThrough (counts (E := Bool) n) total := by
  intro v w e
  refine equal_except false ?_
  rintro (_|_) h
  · exact (h rfl).elim
  exact e

theorem quiet_optimum (μ : Law Bool) (f : ∀ b, μ.p b = 1 / 2) (n : ℕ) :
    singleRate μ quiet = 0 ∧
    (∃ D, ∀ P, Restores (Channel.ofDet (total (n := n))) D P) ∧
    worst (μ.iid n) (words n quiet) (raw (words n quiet) total) ∈
      Icc (log (n+1:ℝ) / 2) (log (n+1:ℝ) / 2 + (1 + log 4)) := by
  rw [quiet_price]
  exact ⟨independent_free (quiet_info μ),((retains_det _).mpr binary_counts).restore,
    fair_lower μ f n,one_count μ true n⟩

theorem quiet_total {n : ℕ} (w : Sample Bool n) :
    total w = counts n (word n (reports quiet) w) (false,true) := by
  apply Fin.ext
  simp only [total,counts]
  refine congrArg (Finset.card (α := Fin n)) ?_
  ext i
  simp [word,reports,quiet]

/-- A uniform bound on total excess over n times the optimum must
grow at least logarithmically, already for two binary readers. -/
theorem Archive.necessary {n : ℕ} {s : Sample (Bool × Bool) n → Label (Bool × Bool) n}
    {a : ℝ} (h : Archive s a) : log (n+1:ℝ) / 2 ≤ a := by
  let μ : Law Bool := ⟨ProbDist.uniform,fun b => by rw [uniform_apply]; positivity⟩
  have f (b) : μ.p b = 1/2 := by simp [μ,one_div]
  have u := (h.2 μ quiet).2.2
  rw [quiet_price,independent_free (quiet_info μ),mul_zero,zero_add] at u
  refine (fair_lower μ f n).trans (le_trans ((μ.iid n).H_mono ?_) u)
  intro v w e
  rw [quiet_total,quiet_total,(reusable_iff s).mp h.1 e]

end Rati.Condensation.TwoReader.Histogram

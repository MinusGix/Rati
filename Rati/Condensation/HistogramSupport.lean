/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.HistogramLimit

/-!
# Approaching a source with missing letters

The tests for a particular file and the best finite block values
both extend continuously to faces of the probability simplex. The
underlying alphabets of positive states can change in the limit.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Histogram
open Real Set Rati.Learning Law ProbDist
open Filter Topology

variable {E F X S : Type} [Fintype E] [Fintype F] {μ : Law F} {p : F → E}
  {ν : ℕ → Law E}

theorem approximate (μ : Law F) (p : F → E) :
    ∃ ν : ℕ → Law E, ∀ e, Tendsto (fun j => (ν j).p e) atTop (𝓝 (μ.mass p e)) := by
  have : Nonempty E := μ.nonempty.map p
  let w (j : ℕ) (e : E) := μ.mass p e + 1 / ((j:ℝ) + 1)
  have pos (j e) : 0 < w j e := add_pos_of_nonneg_of_pos (μ.mass_nonneg p e) (by positivity)
  have tot (j) : 0 < ∑ e, w j e :=
    Finset.sum_pos (fun e _ => pos j e) Finset.univ_nonempty
  refine ⟨fun j => ⟨ofNonnegWeights (w j) (fun e => (pos j e).le) (tot j),
    fun e => div_pos (pos j e) (tot j)⟩,fun e => ?_⟩
  have lim (e) : Tendsto (fun j => w j e) atTop (𝓝 (μ.mass p e)) := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x := μ.mass p e)).add tendsto_one_div_add_atTop_nhds_zero_nat
  have h := tendsto_finsetSum Finset.univ fun e _ => lim e
  rw [μ.mass_sum p] at h
  have g := (lim e).div h one_ne_zero
  rw [div_one] at g
  exact g

theorem mass_limit (t : ∀ e, Tendsto (fun j => (ν j).p e) atTop (𝓝 (μ.mass p e)))
    (n : ℕ) : Tendsto (fun j => ((ν j).iid n).p.prob) atTop
      (𝓝 ((μ.iid n).mass (word n p))) := by
  refine tendsto_pi_nhds.mpr fun v => ?_
  rw [iid_mass]
  exact tendsto_finsetProd Finset.univ fun i _ => t (v i)

theorem expect_limit (t : ∀ e, Tendsto (fun j => (ν j).p e) atTop (𝓝 (μ.mass p e)))
    (n : ℕ) (g : Sample E n → ℝ) :
    Tendsto (fun j => ((ν j).iid n).p.expect g) atTop (𝓝 ((μ.iid n).p.expect (g ∘ word n p))) := by
  have u := tendsto_finsetSum Finset.univ fun w _ =>
    (tendsto_pi_nhds.mp (mass_limit t n) w).mul_const (g w)
  rw [Function.comp_def,expect,← (μ.iid n).group_on (word n p) _ (fun _ => Finset.mem_univ _) g]
  exact u

theorem entropy_limit (t : ∀ e, Tendsto (fun j => (ν j).p e) atTop (𝓝 (μ.mass p e)))
    (n : ℕ) {B : Type} (f : Sample E n → B) :
    Tendsto (fun j => ((ν j).iid n).H f) atTop (𝓝 ((μ.iid n).H (f ∘ word n p))) := by
  have b := ((Weighted.continuous_entropy f).tendsto _).comp (mass_limit t n)
  have g (j) : Weighted.entropy ((ν j).iid n).p.prob f = ((ν j).iid n).H f :=
    Weighted.entropy_eq ((ν j).iid n).push_id _
  simpa only [Function.comp_def,g,Weighted.entropy_eq
    (ρ := μ.iid n) (e := word n p) (fun _ => rfl)] using b

open Experiment in
theorem account_limit (t : ∀ e, Tendsto (fun j => (ν j).p e) atTop (𝓝 (μ.mass p e)))
    (n : ℕ) (x : Bool → E → X) (s : Sample E n → S) (i : Option Bool) :
    Tendsto (fun j => account (sharedCosts ((ν j).iid n) (words n x) s) i) atTop
      (𝓝 (account (sharedCosts (μ.iid n) (words n (fun i => x i ∘ p)) (s ∘ word n p)) i)) := by
  have h {B : Type} (f : Sample E n → B) := entropy_limit t n f
  have l (j) := (h (fun w => (words n x j w,s w))).sub (h s)
  simp only [account_shared]
  cases i with
  | some j => exact ((l j).add (h s)).sub (h (words n x j))
  | none => exact (((l false).add (l true)).add (h s)).sub (h (reports (words n x)))

theorem objective_limit (t : ∀ e, Tendsto (fun j => (ν j).p e) atTop (𝓝 (μ.mass p e)))
    (n : ℕ) (x : Bool → E → X) (s : Sample E n → S) :
    Tendsto (fun j => objective ((ν j).iid n) (words n x) s) atTop
      (𝓝 (objective (μ.iid n) (words n (fun i => x i ∘ p)) (s ∘ word n p))) := by
  have h {B : Type} (f : Sample E n → B) := entropy_limit t n f
  have priv (i) := (h (fun w => (s w,words n x i w))).sub (h (words n x i))
  have j := ((h (words n x false)).add (h (words n x true))).sub (h (reports (words n x)))
  simp only [objective,info,joint_reports]
  exact ((priv false).max (priv true)).max (((j.add (priv false)).add (priv true)).sub (h s))

theorem block_value_limit [Finite X]
    (t : ∀ e, Tendsto (fun j => (ν j).p e) atTop (𝓝 (μ.mass p e)))
    (x : Bool → E → X) (k : ℕ) :
    Tendsto (fun j => blockValue (ν j) x k) atTop
      (𝓝 (blockValue μ (fun i => x i ∘ p) k)) := by
  apply Law.tendsto_bestExcess (X := fun _ : Bool => Fin k → X)
    (ρ := fun j => (ν j).iid k) (y := fun _ => words k x)
  intro v
  let f (w : Sample E k) (i : Bool) := words k x i w
  have h := ((Weighted.continuous_mass f v).tendsto _).comp (mass_limit t k)
  have e := Weighted.mass_eq (ρ := μ.iid k) (e := word k p) (w := (μ.iid k).mass (word k p))
    (fun _ => rfl) f v
  rw [e] at h
  exact h

end Rati.Condensation.TwoReader.Histogram

/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.DecisionCutoff

/-! # Comparing two thresholds on a nonnegative statistic

If every open interval above zero can be sustained, distinct
positive parts of thresholds suffice for full oscillation. A
strict disagreement has support between the cuts, and strict
rejection by both has support above both of them.
-/

noncomputable section
namespace Rati.Learning.Tube
open Filter Set Real
open scoped Topology

variable {Y S T D U V W Z : ℕ → ℝ} {p q : ℕ → Prop} {a b c x y ε : ℝ}
variable {R : ℕ → ℝ} {C K L t u d s : ℝ} {f : ℝ → ℝ}
open Occupation
variable {δ : ℝ} {n i j m : ℕ}
variable {F : ℝ → ℝ} {s : Finset ℝ}
variable {φ : ℕ → ℕ} {D : ℕ → ℝ → ℝ}

def PositiveDwell (Y T : ℕ → ℝ) :=
  ∀ a b : ℝ, 0 ≤ a → a < b → Dwell T (fun i => Y i ∈ Ioo a b)

theorem LocalSupport.positive_dwell (h : LocalSupport Y T)
    (hf : Continuous f) (hr : ∀ x > (0 : ℝ), ∃ y, f y = x) :
    PositiveDwell (fun i => f (Y i)) T := by
  intro a b ha hab
  obtain ⟨x, hx, hx'⟩ := exists_between hab
  obtain ⟨y, rfl⟩ := hr x (ha.trans_lt hx)
  obtain ⟨ε, he, hv⟩ := Metric.mem_nhds_iff.mp (hf.continuousAt (Ioo_mem_nhds hx hx'))
  apply (h.dwell y he).mono
  filter_upwards with i hi
  exact hv (show Y i ∈ Metric.ball y ε by rwa [Metric.mem_ball, Real.dist_eq])

theorem LocalSupport.square_dwell (h : LocalSupport Y T) :
    PositiveDwell (fun i => Y i ^ 2) T :=
  h.positive_dwell (f := fun y => y ^ 2) (by fun_prop) fun x hx => ⟨√x, sq_sqrt hx.le⟩

theorem RealizesCutoff.nonnegative_counts (h : RealizesCutoff Y b U V)
    (h' : RealizesCutoff Y c W Z) (hbc : max 0 b < max 0 c) (hs : PositiveDwell Y T)
    (ht : Clock T) (hg : BoundedGain T)
    (yes : ∀ n, V n < U n → W n < Z n → p n)
    (no : ∀ n, V n < U n → Z n < W n → ¬p n) :
    Occupation.AllFrequencies Occupation.count p := by
  have hc : 0 < c := (lt_max_iff.mp ((le_max_left _ _).trans_lt hbc)).resolve_left (lt_irrefl _)
  rw [max_eq_right hc.le] at hbc
  have he : 0 < (c - max 0 b) / 3 := by linarith only [hbc]
  have hl := le_max_right (0 : ℝ) b
  have hu := le_max_left (0 : ℝ) b
  let ε := (c - max 0 b) / 3
  have hp : Dwell T p := by
    apply (hs (max 0 b + ε) (c - ε) (add_nonneg hu he.le)
      (by unfold ε; linarith only [hbc])).mono
    filter_upwards [h _ he, h' _ he] with n hn hm hy
    exact yes n (hn.2 ((add_le_add_left hl _).trans_lt hy.1)) (hm.1 hy.2)
  have hn : Dwell T (fun i => ¬p i) := by
    apply (hs (c + 1) (c + 2) (by linarith only [hu, hbc]) (by linarith)).mono
    filter_upwards [h _ zero_lt_one, h' _ zero_lt_one] with n hn hm hy
    exact no n (hn.2 ((add_le_add_left (hl.trans hbc.le) _).trans_lt hy.1)) (hm.2 hy.1)
  exact hp.all hn ht hg

end Rati.Learning.Tube

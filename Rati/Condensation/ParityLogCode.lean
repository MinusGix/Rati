/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityRoot
import Rati.Condensation.CappedCode
import Rati.Condensation.ParityShellBound

/-!
# Logarithmic overhead for exact views of each single pair
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words
open Real Set TwoReader Masks Rati.Learning

open Experiment

variable (p : Noise) {D : Type} [Fintype D] (K : Channel (Bool × Bool) D ℝ)

open Filter Law Law.Shell Words.Order Counts

theorem eventual_log_of_bit (g : (bitChannel p).BlackwellDominates K) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      ExactCode (square p) read K n 1 (binaryRate p.p + C * ((1 + log n) / n)) := by
  have y : ∀ i, klDiv (raised p i).p (square p).p = common p :=
    fun i => (Local.mean_law _ _).symm.trans (raised_mean p i)
  have h : Experiment.price read (raised_mixture p).push Sigma.fst ≤ binaryRate p.p := by
    change Experiment.price read (triple_push p) label ≤ _
    rw [Experiment.price_eq read (triple_push p) label (fun _ _ e => e),triple_cost]
  obtain ⟨L,l,u⟩ := (raised_mixture p).capped_codes y read h g
  have b := (parameters p).fee_pos
  rw [flag_true] at b
  refine ⟨Shell.fee (1-p.p) (Counts.bias p) + L,add_pos b l,?_⟩
  filter_upwards [(parameters p).ready] with n r
  obtain ⟨q,m⟩ := capped p r
  have v : (0:ℝ) < n := Nat.cast_pos.mpr r.pos
  have s : Law.Marginal.Scale n 1 (1 / n) := by
    simpa only [Nat.cast_one] using Law.Marginal.scale (n := n) le_rfl
      (show 2 * 1 ≤ n by have := r.big; omega)
  refine (u s (mul_nonneg b.le (zero_le_one.trans (logSize_one r.pos))) m).mono
    (le_of_eq (congrArg (binaryRate p.p + ·) ?_)) le_rfl
  have t := logSize_mul r.pos
  rw [show 1 + log n = logSize n from rfl,← t]
  field_simp

/-- One constant covers the short words too. The channel can use
an arbitrary finite randomized readout of the distinguished bit. -/
theorem log_of_bit (g : (bitChannel p).BlackwellDominates K) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      ExactCode (square p) read K n 1 (binaryRate p.p + C * ((1 + log n) / n)) := by
  obtain ⟨L,l,u⟩ := eventual_log_of_bit p K g
  obtain ⟨N,h⟩ := eventually_atTop.1 u
  obtain ⟨B,b,y⟩ := root_of_bit p K g
  let C := max L (N*B)
  have k : L ≤ C := le_max_left _ _
  refine ⟨C,l.trans_le k,fun n r => ?_⟩
  have a : (1:ℝ) ≤ n := by exact_mod_cast r
  have v : (0:ℝ) < n := Nat.cast_pos.mpr r
  have t : 1 ≤ 1 + log n := logSize_one r
  rcases le_total N n with m|m
  · exact (h _ m).mono (add_le_add le_rfl (mul_le_mul_of_nonneg_right k
      (div_nonneg (zero_le_one.trans t) v.le))) le_rfl
  refine (y n 1 le_rfl r).mono (add_le_add le_rfl ?_) le_rfl
  rw [Nat.cast_one]
  have q : √(1/(n:ℝ)) ≤ 1 := Real.sqrt_le_one.mpr ((div_le_one v).mpr a)
  refine (mul_le_of_le_one_right b.le q).trans ?_
  rw [← mul_div_assoc,le_div_iff₀ v,mul_comm B]
  exact ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr m) b.le).trans (le_max_right L _)).trans
    (le_mul_of_one_le_right (l.trans_le k).le t)

end Rati.Condensation.NoisyParity.Words

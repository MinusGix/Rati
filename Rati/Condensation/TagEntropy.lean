/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.TagVolume
import Rati.Condensation.ShellMode
import Rati.Condensation.BinaryBounds

/-!
# Entropy bounds on the fraction of simultaneously copied letters

The first restriction counts all possible inputs. The second uses
the probability of just one input and a bound on the tag probabilities.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Finset Marginal
variable {J D : Type} [Fintype J] [Fintype D] {σ : Law J} {κ : Law D}
    {n t r : ℕ} {b : ℝ}

namespace TagRate

theorem choose_lower (l : t < n) :
    (n : ℝ) * binEntropy (t / (n:ℝ)) ≤ log (n+1 : ℝ) + log (n.choose t) := by
  by_cases p : t = 0
  · subst t
    simpa using log_nonneg (show (1:ℝ) ≤ n + 1 by simp)
  let x := (t:ℝ) / n
  have a : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have m : x ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos (Nat.cast_pos.mpr (by omega)) a,(div_lt_one a).mpr (Nat.cast_lt.mpr l)⟩
  have e : (n:ℝ) * x = t := mul_div_cancel₀ _ a.ne'
  have q := log_le_log one_pos (Shell.mode m e l.le)
  have c : 0 < (n.choose t : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos l.le)
  have v := m.1
  have w := sub_pos.mpr m.2
  rw [log_one,Shell.weight,log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_mul c.ne' (by positivity),
    log_pow,log_pow,Nat.cast_sub l.le] at q
  change (n:ℝ) * binEntropy x ≤ _
  rw [binEntropy,log_inv,log_inv]
  linarith only [q,congrArg (· * log x) e,congrArg (· * log (1-x)) e]

def profile (b x : ℝ) := binEntropy x + x * log b

theorem volume_lower (l : t < n) (p : 0 < b) :
    (n:ℝ) * profile b (t / (n:ℝ)) ≤ log (n+1 : ℝ) +
      log (∑ k ∈ Finset.range (t+1), (n.choose k : ℝ) * b^k) := by
  have a : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have c : 0 < (n.choose t : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos l.le)
  have v := log_le_log (mul_pos c (pow_pos p _)) (single_le_sum
    (f := fun k => (n.choose k : ℝ) * b^k) (fun _ _ => by positivity)
    (Finset.mem_range.mpr (Nat.lt_succ_self t)))
  rw [log_mul c.ne' (by positivity),log_pow] at v
  rw [profile,mul_add,← mul_assoc,mul_div_cancel₀ _ a.ne']
  linarith only [choose_lower l,v]

end TagRate

open TagRate

theorem Supplies.entropy (v : Supplies σ κ n r) (l : 2 * t ≤ r) (e : t < n)
    (a : J) (p : 0 < b) (h : ∀ d, (1 + b) * (σ.p a * κ.p d) ≤ 1) :
    (n:ℝ) * profile b (t / (n:ℝ)) ≤ log (n+1 : ℝ) + n * (-log (σ.p a)) := by
  have c : 0 < (n.choose t : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos e.le)
  have y := lt_of_lt_of_le (mul_pos c (pow_pos p _)) (single_le_sum
    (f := fun k => (n.choose k : ℝ) * b^k) (fun _ _ => by positivity)
    (Finset.mem_range.mpr (Nat.lt_succ_self t)))
  have q := log_le_log (mul_pos (pow_pos (σ.pos a) _) y) (v.volume l a p.le h)
  rw [log_one,log_mul (pow_pos (σ.pos a) _).ne' y.ne',log_pow] at q
  linarith only [volume_lower e p,q]

theorem Supplies.support_entropy (v : Supplies σ κ n r) (l : 2 * t ≤ r) (e : t < n)
    (p : 1 < Fintype.card J * Fintype.card D) :
    (n:ℝ) * profile (↑(Fintype.card J * Fintype.card D - 1 : ℕ)) (t / (n:ℝ)) ≤
      log (n+1 : ℝ) + n * log (Fintype.card J) := by
  let b := Fintype.card J * Fintype.card D - 1
  have d : 0 < (b:ℝ) := Nat.cast_pos.mpr (by unfold b; omega)
  have c : 0 < (n.choose t : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos e.le)
  have y := lt_of_lt_of_le (mul_pos c (pow_pos d _)) (single_le_sum
    (f := fun k => (n.choose k : ℝ) * (b:ℝ)^k) (fun _ _ => by positivity)
    (Finset.mem_range.mpr (Nat.lt_succ_self t)))
  have q := log_le_log y (y := (Fintype.card J : ℝ)^n) (by exact_mod_cast v.support l)
  rw [log_pow] at q
  exact (volume_lower e d).trans (add_le_add le_rfl q)

end Rati.Condensation.TwoReader.Experiment

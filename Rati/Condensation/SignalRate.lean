/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.SmallReadout
import Rati.Condensation.SignalObservation

/-!
# Logarithmic overhead for a calibrated cover

Choose relative sampling accuracy 1/(n+1). The test count and
the state histogram both contribute to the entropy bill.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

variable {E F B Q D X S I U : Type} [Fintype E] [Fintype F] [Fintype B] [Fintype I]
  [Fintype U] {μ : Law E} {ν : Law F} {σ : Law B} {n : ℕ}
  {z : F → E} {q : F → Q} {t : F → D} {s : B → S} {y : B → Fin n → F}
  {u : I → (Fin n → E) → U}

def precision (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)

theorem precision_mem (n : ℕ) [NeZero n] : precision n ∈ Ioo (0:ℝ) 1 := by
  have : 0 < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  unfold precision
  exact ⟨by positivity,(div_lt_one (by positivity)).mpr (by linarith)⟩

def totalCost (A N n tests outcomes : ℕ) :=
  sharedCost A N n (precision n) + 2 * log ((tests * outcomes + 1 : ℕ) : ℝ)

theorem totalCost_mono {a b N n i j k : ℕ} (p : a ≤ b) (r : i ≤ j) :
    totalCost a N n i k ≤ totalCost b N n j k := by
  unfold totalCost sharedCost
  have h : 0 ≤ log (n + 1 : ℝ) := log_nonneg (by simp)
  gcongr

def penalty (N d n : ℕ) :=
  totalCost (supportSize N d) N n n N

def leakage (N d : ℕ) :=
  alphabetLoss N d + log N

theorem extra_le (N d n : ℕ) (h : 0 < N) :
    extraCost N d n (precision n) ≤ leakage N d := by
  rw [extraCost,leakage,← mul_assoc]
  have l : 0 ≤ log N := log_nonneg (by exact_mod_cast h)
  exact add_le_add le_rfl (mul_le_of_le_one_left l (by
    rw [precision,one_div,inv_mul_le_iff₀ (by positivity)]
    simp))

theorem signal_rate (x : Bool → E → X) (h : ν.Push μ z)
    (c : ν.SignalCover z q t u (precision n) σ y s) :
    objective σ (fun i => words n x i ∘ (word n z ∘ y)) s ≤
      n * price x h q +
        totalCost (Fintype.card F) (Fintype.card E) n (Fintype.card I) (Fintype.card U) := by
  have a : 0 ≤ privateCost I U := log_nonneg (Nat.one_le_cast.mpr (Nat.succ_pos _))
  refine word_bound x h q (c.push h) s a ?_ (fun i => c.private_word (x i ∘ z))
  have r : ν.H z = μ.H id := h.H id
  rw [← r]
  exact c.shared

end Rati.Condensation.TwoReader.Experiment

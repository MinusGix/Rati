/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.ForecastLibrary

/-!
# An efficient Bernoulli learner for every label

The Krichevsky–Trofimov forecast uses a half observation of each kind.
Its capital has an exact factorial formula including empty records and
records containing only one symbol. The learner does not need to know
the final horizon, the number of labels or when any label will next occur.
-/

namespace Rati.LogicalInduction.Forecast.Routing

open BitCost

def kt (w : Word) : ℚ := ((w.count true : ℚ) + 1/2) / (w.length + 1)

theorem counts (w : Word) : w.count true + w.count false = w.length := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp <;> omega

theorem true_bits (w : Word) : (w.map bit).sum = (w.count true : ℚ) := by
  induction w with
  | nil => simp
  | cons b w ih => cases b <;> simp [bit, ih, add_comm]

theorem fast_kt : Fast kt := by
  have h : Fast (fun w : Word => (w.count true : ℚ)) :=
    (Fast.id.map' fast_bit).sum.congr true_bits
  exact (h.add (Fast.const (1/2))).div (Fast.id.length.asRat.add (Fast.const 1))

theorem interior_kt : Interior kt := by
  intro w
  have h : (w.count true : ℚ) ≤ w.length := by exact_mod_cast List.count_le_length
  exact ⟨by unfold kt; positivity, (div_lt_one (by positivity : (0 : ℚ) < w.length + 1)).mpr
    (by linarith)⟩

theorem proper_kt : Proper kt := fun w => ⟨(interior_kt w).1.le, (interior_kt w).2.le⟩

theorem mass_kt (w : Word) (b : Bool) :
    mass (kt w) b = ((w.count b : ℚ) + 1/2) / (w.length + 1) := by
  cases b
  · have h : (w.count true : ℚ) + w.count false = w.length := by exact_mod_cast counts w
    simp only [mass, kt, Bool.false_eq_true, ite_false]
    field_simp
    linarith
  · rfl

/-- The product of the first n positive half integers. -/
def halves (n : ℕ) : ℚ := (Nat.factorial (2*n) : ℚ) / (4^n * n.factorial)

@[simp] theorem halves_zero : halves 0 = 1 := by norm_num [halves]

theorem halves_pos (n : ℕ) : 0 < halves n := by unfold halves; positivity

theorem halves_succ (n : ℕ) : halves (n+1) = halves n * (n + 1/2) := by
  unfold halves
  rw [show 2*(n+1) = 2*n+1+1 by omega, Nat.factorial_succ, Nat.factorial_succ (2*n),
    Nat.factorial_succ n, pow_succ]
  push_cast
  field_simp
  ring

theorem capital_kt (w : Word) : capital coin kt w =
    2^w.length * halves (w.count true) * halves (w.count false) / w.length.factorial := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w b ih =>
    have c : mass (coin w) b = 1/2 := by cases b <;> norm_num [mass, coin]
    rw [capital_snoc, ih, mass_kt, c, List.length_append, List.length_singleton, pow_succ,
      Nat.factorial_succ]
    cases b <;> simp [halves_succ] <;> field_simp

theorem positive_kt (w : Word) : 0 < capital coin kt w := by
  rw [capital_kt]
  have a := halves_pos (w.count true)
  have b := halves_pos (w.count false)
  positivity

def partition (s : Router) := panel s (fun _ => kt)

theorem fast_partition {s : Router} (hs : Fast s) : Fast (partition s) :=
  fast_panel hs (fast_kt.comp Fast.snd)

theorem uniform_partition {S : ℕ → Router} (hs : Uniform S) :
    Uniform (fun i => partition (S i)) :=
  uniform_panel (E := fun _ => kt) hs (fast_kt.comp Fast.snd)

theorem proper_partition (s : Router) : Proper (partition s) :=
  proper_panel s (fun _ => proper_kt)

theorem kt_factor (s : Router) (w : Word) {C : Finset ℕ}
    (cover : ∀ j < w.length, s (w.take j) ∈ C) :
    capital coin (partition s) w = ∏ i ∈ C, capital coin kt (record s i w) :=
  panel_factor s (fun _ => kt) w cover

end Rati.LogicalInduction.Forecast.Routing

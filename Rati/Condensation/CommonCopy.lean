/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.CopyOrders

/-!
# Repeating one copying rule over an entire family of sources
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Function Marginal Filter
variable {E : Type} [Fintype E] {S : Set (Law E)} {n m r : ℕ}

/-- One deterministic rule, with no knowledge of which law in S
generates the word, must pass every tuple test through order r. -/
def Copies (S : Set (Law E)) (n r : ℕ) :=
  ∃ f : (Fin n → E) → Fin n → E, ∀ μ ∈ S,
    Tuples (μ.iid n) (fun w i => (w i, f w i)) (μ.prod μ) id r

def CommonPair (S : Set (Law E)) := ∃ n : ℕ, 0 < n ∧ Copies S n 2

theorem Copies.supply (a : Copies S n r) {μ} (b : μ ∈ S) : Supplies μ μ n r := by
  obtain ⟨f,h⟩ := a
  exact ⟨f,h μ b⟩

theorem Copies.mono (a : Copies S n r) (l : m ≤ r) : Copies S n m := by
  obtain ⟨f,h⟩ := a
  exact ⟨f,fun μ b _ _ i e => h μ b i (e.trans l)⟩

theorem common_draw_iff [Nonempty E] :
    CommonPair S ↔ ∃ (m : ℕ) (f : (Fin m → E) → E), ∀ μ ∈ S, IsolatedDraw μ μ 1 f := by
  constructor
  · rintro ⟨n,l,f,h⟩
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero l.ne'
    obtain ⟨x⟩ := (inferInstance : Nonempty E)
    exact ⟨m,_,fun μ b => head_draw (h μ b) x⟩
  rintro ⟨m,f,a⟩
  obtain ⟨q⟩ := Arrangement.large (m := m) le_rfl
  exact ⟨_,by positivity,_,fun μ b => (a μ b).spread q⟩

/-- A common rule for pairs gives one rule at every sufficiently
large length for each fixed order, uniformly over the entire family. -/
theorem common_all_iff [Nonempty E] :
    CommonPair S ↔ ∀ r : ℕ, ∀ᶠ n in atTop, Copies S n r := by
  constructor
  · intro h r
    obtain ⟨m,f,a⟩ := common_draw_iff.mp h
    obtain ⟨g,b⟩ := iterate_on a r
    refine (eventually_ge_atTop ((2 * (m ^ r + 1)) ^ 2)).mono fun n l => ?_
    obtain ⟨q⟩ := Arrangement.large l
    have c : Copies S n (2 ^ r - 1 + 1) := ⟨_,fun μ u => (b μ u).spread q⟩
    rw [Nat.sub_add_cancel (by positivity : 0 < 2 ^ r)] at c
    exact c.mono Nat.lt_two_pow_self.le
  exact fun h => ((eventually_gt_atTop 0).and (h 2)).exists

end Rati.Condensation.TwoReader.Experiment

/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.UniformRare
import Rati.Learning.NarrowRuns

/-! # From local information bounds to ordinary frequencies

If multiplying sample size by a constant adds only bounded information,
a fixed late fraction of a record fits in a bounded information interval.
On such intervals a lower bound of harmonic order on the weights lets
us transfer vanishing total weight to vanishing frequency by count.
-/

noncomputable section
namespace Rati.Learning.Occupation
open Filter Set Finset
open scoped Topology

variable {w T Z : ℕ → ℝ} {p : ℕ → Prop} {i k n : ℕ} {x y z ε δ : ℝ}
open Tube
variable {A : Type*} {E : A → ℕ → Prop} {c : ℝ}

/-- The unnormalized weight vanishes uniformly in late intervals
of any fixed clock length. -/
def LocallyRare (T w : ℕ → ℝ) (E : A → ℕ → Prop) :=
  ∀ C : ℕ, ∀ ε > (0 : ℝ), ∀ᶠ i in atTop, ∀ n ≥ i, T n ≤ T i + C →
    ∀ a, amount w (E a) n - amount w (E a) i < ε

theorem count_weights : Weights count :=
  ⟨fun _ => zero_le_one, by rw [funext mass_count]; exact tendsto_natCast_atTop_atTop⟩

theorem count_le (p : ℕ → Prop) (i : ℕ) : amount count p i ≤ i := by
  induction i with
  | zero => simp [amount]
  | succ i ih =>
    rw [Nat.cast_succ]
    by_cases hp : p i
    · have he := amount_step count hp
      rw [count] at he
      linarith only [he, ih]
    linarith only [amount_idle count hp, ih]

theorem count_from_amount (hi : i ≤ n) (p : ℕ → Prop)
    (he : ∀ j ∈ Set.Ico i n, 1 ≤ c * w j) :
    amount count p n ≤ i + c * (amount w p n - amount w p i) := by
  induction n, hi using Nat.le_induction with
  | base => simpa only [sub_self, mul_zero, add_zero] using count_le p i
  | succ n hn ih =>
    have hh := ih (fun j hj => he j ⟨hj.1, Nat.lt_succ_of_lt hj.2⟩)
    by_cases hp : p n
    · have hu := amount_step count hp
      rw [count] at hu
      linarith only [hh, hu, he n ⟨hn, Nat.lt_succ_self _⟩,
        congrArg (c * ·) (amount_step w hp)]
    linarith only [hh, amount_idle count hp, congrArg (c * ·) (amount_idle w hp)]

theorem LocallyRare.ordinary (h : LocallyRare T w E)
    (hc : Clock T) (hg : BoundedGain T)
    (hp : 0 < c) (hw : ∀ᶠ i : ℕ in atTop, 1 ≤ (i + 1 : ℝ) * (c * w i)) :
    UniformRare count E := by
  intro ε he
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / (ε / 2))
  have h₀ := (one_div_pos.mpr (half_pos he)).trans hK
  have hK' : 0 < K := by exact_mod_cast h₀
  have hv : Tendsto (fun n : ℕ => n / K) atTop atTop := by
    refine tendsto_atTop.mpr fun b => ?_
    filter_upwards [eventually_ge_atTop (b * K)] with n hn using (Nat.le_div_iff_mul_le hK').mpr hn
  obtain ⟨C, hC⟩ := hg (K + 1)
  obtain ⟨j, hj⟩ := eventually_atTop.mp hw
  filter_upwards [hv.eventually hC, hv.eventually (h C _ (div_pos (half_pos he) hp)),
    hv.eventually (eventually_ge_atTop (max j K)),
    eventually_gt_atTop (0 : ℕ)] with n hC' hh hi hn a
  let i := n / K
  have hin : i ≤ n := Nat.div_le_self _ _
  have hni : n ≤ (K + 1) * i := by
    rw [add_mul, one_mul]
    have hn' := Nat.lt_mul_div_succ n hK'
    rw [mul_add, mul_one] at hn'
    exact hn'.le.trans (Nat.add_le_add_left (le_trans (le_max_right _ _) hi) _)
  have hu := hh n hin ((hc.mono hni).trans hC') a
  have hm : (i : ℝ) ≤ (n : ℝ) * (ε / 2) := by
    refine Nat.cast_div_le.trans ?_
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left ((div_lt_iff₀ h₀).mpr
      ((div_lt_iff₀' (half_pos he)).mp hK)).le (Nat.cast_nonneg _)
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [fraction_eq, mass_count, div_lt_iff₀ hn']
  have hb (k) (hk : k ∈ Set.Ico i n) : 1 ≤ ((n : ℝ) * c) * w k := by
    have h₁ := hj k (((le_max_left _ _).trans hi).trans hk.1)
    have h₂ : 0 < c * w k := pos_of_mul_pos_right (zero_lt_one.trans_le h₁) (by positivity)
    rw [mul_assoc]
    exact h₁.trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast Nat.succ_le_of_lt hk.2 : (k : ℝ) + 1 ≤ n) h₂.le)
  refine (count_from_amount hin (E a) hb).trans_lt ?_
  have hd := mul_lt_mul_of_pos_left ((lt_div_iff₀' hp).mp hu) hn'
  change (i : ℝ) + (n : ℝ) * c * (amount w (E a) n - amount w (E a) i) < _
  linarith only [hd, hm]

end Rati.Learning.Occupation

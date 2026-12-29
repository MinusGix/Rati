/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.FractionPath
import Rati.Learning.ScoreWindows

/-! # When a long information interval dominates the average

The fraction of weight accumulated before a given count is at
most the corresponding fraction of information. This includes
ordinary counts when the probe magnitudes decrease.
-/

noncomputable section
namespace Rati.Learning.Occupation
open Filter Set Finset
open scoped Topology

variable {w T Z : ℕ → ℝ} {p : ℕ → Prop} {i k n : ℕ} {x y z ε δ : ℝ}
open Tube

structure ClockWeights (T w : ℕ → ℝ) : Prop extends Weights w where
  bounded : ∀ n, w n ≤ 1
  relative : Monotone (fun n => mass w n / T n)

def count (_ : ℕ) := (1 : ℝ)

theorem mass_count (n : ℕ) : mass count n = n := by simp [mass, count]

theorem of_increments (hc : Clock T) (hw : ∀ n, T (n + 1) = T n + w n) :
    ClockWeights T w := by
  have he (n : ℕ) : mass w n = T n - T 0 := by
    induction n with
    | zero => simp [mass]
    | succ n ih => rw [mass_succ, hw, ih]; ring
  have hn (n : ℕ) : 0 ≤ w n := by
    linarith only [hc.mono (Nat.le_succ n), hw n]
  refine ⟨⟨hn, ?_⟩, fun n => ?_, fun i k hik => ?_⟩
  · simp only [funext he, sub_eq_add_neg]
    exact tendsto_atTop_add_const_right _ _ hc.grow
  · linarith only [hc.step n, hw n]
  dsimp only
  rw [he, he, div_le_div_iff₀ (hc.pos _) (hc.pos _)]
  linarith only [mul_le_mul_of_nonneg_left (hc.mono hik) (hc.pos 0).le]

theorem of_decreasing (hc : Clock T) (hw : ∀ n, T (n + 1) = T n + w n)
    (hd : Antitone w) : ClockWeights T count := by
  refine ⟨⟨fun _ => zero_le_one, ?_⟩, fun _ => le_rfl, ?_⟩
  · simp only [funext mass_count]
    exact tendsto_natCast_atTop_atTop
  apply monotone_nat_of_le_succ
  intro n
  have he (i : ℕ) : T i = T 0 + mass w i := by
    induction i with
    | zero => simp [mass]
    | succ i ih => rw [mass_succ, hw, ih, add_assoc]
  have hu : (n : ℝ) * w n ≤ mass w n := by
    simpa only [sum_const, card_range, nsmul_eq_mul, mass] using
      (sum_le_sum (s := Finset.range n) fun i hi => hd (Nat.le_of_lt (mem_range.mp hi)))
  rw [mass_count, mass_count, div_le_div_iff₀ (hc.pos _) (hc.pos _), hw, Nat.cast_succ]
  linarith only [he n, hu, hc.pos 0]

namespace ClockWeights
variable (hw : ClockWeights T w)
include hw

theorem early (hc : Clock T) (hi : i ≤ k) (ht : T i ≤ δ * T k) (hk : 0 < mass w k) :
    mass w i / mass w k ≤ δ := by
  have hu := (div_le_div_iff₀ (hc.pos i) (hc.pos k)).mp (hw.relative hi)
  rw [div_le_iff₀ hk, ← mul_le_mul_iff_left₀ (hc.pos k)]
  linarith only [hu, mul_le_mul_of_nonneg_left ht hk.le]

end ClockWeights

/-- A late occurrence of the predicate is guaranteed whenever the score
is sufficiently close to z. -/
def StableAt (Z : ℕ → ℝ) (p : ℕ → Prop) (z : ℝ) :=
  ∃ ε > (0 : ℝ), ∀ᶠ n in atTop, |Z n - z| < ε → p n

theorem StableAt.mono {q : ℕ → Prop} (h : StableAt Z p z) (hp : ∀ n, p n → q n) :
    StableAt Z q z := by
  obtain ⟨ε, he, hh⟩ := h
  exact ⟨ε, he, hh.mono fun n hn h => hp n (hn h)⟩

theorem StableAt.and {q : ℕ → Prop} (h : StableAt Z p z) (hq : StableAt Z q z) :
    StableAt Z (fun n => p n ∧ q n) z := by
  obtain ⟨ε, he, hh⟩ := h
  obtain ⟨δ, hd, ht⟩ := hq
  exact ⟨min ε δ, lt_min he hd, (hh.and ht).mono fun _ hn h =>
    ⟨hn.1 (lt_min_iff.mp h).1, hn.2 (lt_min_iff.mp h).2⟩⟩

theorem ClockWeights.low (hw : ClockWeights T w) (hc : Clock T) (hz : Windows Z T z)
    (hp : StableAt Z (fun n => ¬ p n) z) : LowerLimit (fraction w p) 0 := by
  refine ⟨fun _ ha => Eventually.of_forall fun n =>
    ha.trans_le (fraction_mem hw.nonneg _ n).1, fun b hb => ?_⟩
  obtain ⟨ε, he, ht⟩ := hp
  obtain ⟨N, hN⟩ := eventually_atTop.mp ht
  have hd := (hc.grow.const_mul_atTop (half_pos hb)).eventually (eventually_ge_atTop (T N))
  refine ((hz _ he _ (half_pos hb)).and_eventually
    ((eventually_ge_atTop N).and (hd.and hw.positive))).mono fun k hk => ?_
  obtain ⟨i, hi, hi', hs⟩ := hk.1
  have hu := max_le hi hk.2.1
  have hm : T (max i N) ≤ b / 2 * T k := by
    rw [hc.mono.map_max]
    exact max_le hi' hk.2.2.1
  refine lt_of_le_of_lt (le_trans (fraction_off hw.nonneg hu ?_)
    (hw.early hc hu hm hk.2.2.2)) (half_lt_self hb)
  intro n hn
  exact hN n (le_trans (le_max_right _ _) hn.1)
    (hs n ⟨le_trans (le_max_left _ _) hn.1, hn.2⟩)

theorem ClockWeights.two_windows (hw : ClockWeights T w) (hc : Clock T)
    (hx : Windows Z T x) (hy : Windows Z T y)
    (hp : StableAt Z p x) (hq : StableAt Z (fun n => ¬p n) y) :
    AllFrequencies w p := by
  refine ⟨hw.toWeights, hw.bounded, hw.low hc hy hq, fun _ ha =>
    Eventually.of_forall fun n => ((fraction_mem hw.nonneg p n).2.trans_lt ha), fun b hb => ?_⟩
  have hl := hw.low hc hx (p := fun n => ¬p n) (hp.mono fun _ h => not_not.mpr h)
  refine ((hl.frequent _ (sub_pos.mpr hb)).and_eventually hw.positive).mono fun n hn => ?_
  have hh := hn.1
  rw [fraction_compl hn.2] at hh
  linarith only [hh]

theorem ClockWeights.frequencies (hw : ClockWeights T w) (hc : Clock T)
    (hz : ∀ z, Windows Z T z) (hp : StableAt Z p x) (hq : StableAt Z (fun n => ¬p n) y) :
    AllFrequencies w p :=
  hw.two_windows hc (hz x) (hz y) hp hq

end Rati.Learning.Occupation

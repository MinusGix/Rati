/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.LocallyRare

/-! # Clocks with steps of harmonic order

Allow upper and lower constants that depend on the realized path
and ignore any finite initial segment. No monotonicity of the
individual weights is needed.
-/

noncomputable section
namespace Rati.Learning.Occupation
open Filter Set Finset
open scoped Topology

variable {w T Z : ℕ → ℝ} {p : ℕ → Prop} {i k n : ℕ} {x y z ε δ : ℝ}
open Tube
variable {A : Type*} {E : A → ℕ → Prop} {c : ℝ}
open Real

def HarmonicOrder (w : ℕ → ℝ) :=
  ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∀ᶠ i : ℕ in atTop, (i + 1 : ℝ) * w i ∈ Set.Icc a b

namespace HarmonicOrder

variable (h : HarmonicOrder w)
include h

theorem lower : ∃ c > (0 : ℝ), ∀ᶠ i : ℕ in atTop, 1 ≤ (i + 1 : ℝ) * (c * w i) := by
  obtain ⟨a, ha, _, _, he⟩ := h
  refine ⟨a⁻¹, inv_pos.mpr ha, he.mono fun i hi => ?_⟩
  rw [mul_left_comm, ← div_eq_inv_mul, one_le_div ha]
  exact hi.1

theorem mass_top : Tendsto (mass w) atTop atTop := by
  obtain ⟨c, hc, hw⟩ := h.lower
  let F := fun i : ℕ => log ((i : ℝ) + 1)
  have hf : Tendsto F atTop atTop :=
    tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hh : ∀ᶠ i in atTop, F (i + 1) - F i ≤ c * w i := by
    filter_upwards [hw] with i hi
    unfold F
    rw [Nat.cast_succ, ← log_div (by positivity) (by positivity), add_div, div_self (by positivity)]
    exact (log_le_sub_one_of_pos (by positivity)).trans
      (by linarith only [(div_le_iff₀' (by positivity : 0 < (i : ℝ) + 1)).mpr hi])
  obtain ⟨b, hb⟩ := accumulate hh
  refine tendsto_atTop.mpr fun x => ?_
  filter_upwards [hb, hf.eventually (eventually_ge_atTop (b + c * x))] with i hi hx
  exact (mul_le_mul_iff_right₀ hc).mp (by linarith only [hi, hx])

omit h in
private theorem growth {b : ℝ} (hb : 0 < b)
    (hw : ∀ᶠ i : ℕ in atTop, (i + 1 : ℝ) * w i ≤ b)
    (hs : ∀ i, T (i + 1) = T i + w i) :
    ∀ᶠ i in atTop, ∀ n ≥ i, T n ≤ T i + ((n : ℝ) - i) * (b / (i + 1 : ℝ)) := by
  obtain ⟨j, hj⟩ := eventually_atTop.mp hw
  filter_upwards [eventually_ge_atTop j] with i hi
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hl : w n ≤ b / (i + 1 : ℝ) := by
      apply le_trans ((le_div_iff₀' (by positivity : 0 < (n : ℝ) + 1)).mpr (hj n (hi.trans hn)))
      exact div_le_div_of_nonneg_left hb.le (by positivity)
        (by exact_mod_cast Nat.succ_le_succ hn)
    rw [hs, Nat.cast_succ]
    linarith only [ih, hl]

theorem bounded_gain (hm : Monotone T) (hs : ∀ i, T (i + 1) = T i + w i) :
    BoundedGain T := by
  intro K
  obtain ⟨_, _, b, hb, hh⟩ := h
  refine ⟨⌈K * b⌉₊, ?_⟩
  filter_upwards [growth hb (hh.mono fun _ hi => hi.2) hs] with i hi
  rcases le_total (K * i) i with h | h
  · exact (hm h).trans (le_add_of_nonneg_right (by positivity))
  refine (hi _ h).trans (add_le_add le_rfl (le_trans ?_ (Nat.le_ceil (K * b))))
  rw [Nat.cast_mul, ← mul_div_assoc, div_le_iff₀ (by positivity)]
  linarith only [mul_nonneg (Nat.cast_nonneg i) hb.le, mul_nonneg (Nat.cast_nonneg K) hb.le]

theorem jumps {D : ℕ → ℝ} (hc : Clock T) (hw : ∀ i, w i = D i ^ 2)
    (ht : ∀ i : ℕ, T i ≤ 2 * (i + 1 : ℝ)) :
    ∀ᶠ i in atTop, log (T i) ^ 2 * |D i| ≤ 1 := by
  obtain ⟨_, _, b, hb, hh⟩ := h
  have he := ((isLittleO_log_rpow_rpow_atTop 2 (by norm_num :
    (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero.comp hc.grow).mul_const (√(2 * b))
  simp only [← sqrt_eq_rpow, rpow_ofNat, zero_mul] at he
  filter_upwards [he.eventually (ge_mem_nhds zero_lt_one), hh] with i hi hu
  have hl : |D i| * √(T i) ≤ √(2 * b) := by
    rw [← sq_le_sq₀ (by positivity) (by positivity), mul_pow, sq_abs, sq_sqrt (hc.pos i).le,
      sq_sqrt (by positivity), ← hw]
    have hn := (hw i).symm ▸ sq_nonneg (D i)
    linarith only [hu.2, mul_le_mul_of_nonneg_left (ht i) (show 0 ≤ w i from hn)]
  refine le_trans ?_ hi
  change _ ≤ log (T i) ^ 2 / √(T i) * √(2 * b)
  rw [div_mul_eq_mul_div, le_div_iff₀ (sqrt_pos.mpr (hc.pos _)), mul_assoc]
  exact mul_le_mul_of_nonneg_left hl (sq_nonneg _)

theorem ordinary (hc : Clock T) (hs : ∀ i, T (i + 1) = T i + w i)
    (he : LocallyRare T w E) : UniformRare count E := by
  obtain ⟨c, hp, hw⟩ := h.lower
  exact he.ordinary hc (h.bounded_gain hc.mono hs) hp hw

end HarmonicOrder
end Rati.Learning.Occupation

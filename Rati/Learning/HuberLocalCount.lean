/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.HuberLocalGrid
import Rati.Learning.HuberPath
import Rati.Learning.LocallyRare

/-! # Unnormalized occupation near a moving level

On every late interval of bounded information length, only a
vanishing amount of information arrives in any one thin band.
The center in standardized units is arbitrary.
-/

noncomputable section
namespace Rati.Learning.Huber
open Filter Real Set
open scoped Topology

variable {a b s d t u x y : ℝ} {k m i j n C : ℕ}
open Occupation Tube
variable {T S D w : ℕ → ℝ} {M : ℕ → ℕ → ℕ → ℝ}

/-- The transformed score uses a fixed width and grid point
on each interval, chosen from the starting clock. -/
structure LocalGridPath (S T w D : ℕ → ℝ) (M : ℕ → ℕ → ℕ → ℝ) : Prop where
  clock : Clock T
  weights : ∀ i, w i = D i ^ 2
  path : ∀ k, Fine k → ∀ m,
    Path (center k m) S (fun j => √(T j)) (fun _ => radius k) (M k m) D
  scores : ∀ᶠ i in atTop, |S i / √(T i)| ≤ log (T i)
  jumps : ∀ᶠ i in atTop, log (T i) ^ 2 * |D i| ≤ 1
  moves : ∀ C : ℕ, ∀ᶠ i in atTop, ∀ n ≥ i, T n ≤ T i + C → |S n - S i| ≤ log (T i)
  grid : ∀ C : ℕ, ∀ᶠ i in atTop, ∀ m < (⌊T i⌋₊ + 1) ^ 2, ∀ n ≥ i, T n ≤ T i + C →
    |M ⌊T i⌋₊ m n - M ⌊T i⌋₊ m i| ≤ log (T i)

private theorem size (hk : Fine k) (ht : 0 < t) (hu : t ≤ 2 * (k : ℝ))
    (hs : x ≤ log t) (hm : y ≤ log t) (ha : |a| ≤ 4 * log k) (hc : u ≤ (C : ℝ)) :
    2 * radius k * (x + y + 2 * |a| * u + radius k / 2) ≤
      6 * (5 + 8 * (C : ℝ)) / log k := by
  have hl := hk.logs_le ht hu
  have hp := hk.log_pos
  have hr : radius k / 2 ≤ log k := by
    have he : radius k ≤ 3 :=
      div_le_self (by norm_num) (one_le_pow₀ (by linarith only [hk.logs]) (n := 2))
    linarith only [he, hk.logs]
  have hh : x + y + 2 * |a| * u + radius k / 2 ≤ (5 + 8 * (C : ℝ)) * log k := by
    linarith only [hs, hm, hl, hr, mul_le_mul_of_nonneg_left hc (abs_nonneg a),
      mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α := ℝ) C)]
  refine (mul_le_mul_of_nonneg_left hh (mul_nonneg zero_le_two hk.radius_pos.le)).trans_eq ?_
  rw [radius]
  field_simp
  norm_num

namespace LocalGridPath
variable (h : LocalGridPath S T w D M)
include h

theorem bound (C : ℕ) : ∀ᶠ i in atTop, ∀ n ≥ i, T n ≤ T i + C → ∀ a,
    amount w (fun j => thin (S j) (T j) a) n - amount w (fun j => thin (S j) (T j) a) i ≤
      6 * (5 + 8 * (C : ℝ)) / log ⌊T i⌋₊ := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h.scores.and h.jumps)
  filter_upwards [h.moves C, h.grid C, h.clock.grow.eventually (local_grid C),
    eventually_ge_atTop N] with i hs hg ⟨hk, hu⟩ hi n hin hn a
  let k := ⌊T i⌋₊
  have ht : (k : ℝ) ≤ T i := Nat.floor_le (h.clock.pos i).le
  have h₁ := one_lt_two.le.trans (hk.large.trans ht)
  have h₂ := short_root h₁ (h.clock.mono hin) hn
  have h₃ : T i ≤ 2 * (k : ℝ) := (h.clock.mono hin).trans (hn.trans hu)
  have he : ∃ m < (k + 1) ^ 2, |center k m| ≤ 4 * log k ∧
      (|a| ≤ 3 * log k → |a - center k m| ≤ 1 / (k : ℝ)) := by
    by_cases ha : |a| ≤ 3 * log k
    · obtain ⟨m, hm, hv, hb⟩ := hk.point ha
      exact ⟨m, hm, hb, fun _ => hv⟩
    obtain ⟨m, hm, _, hb⟩ := hk.point (a := 0) (by rw [abs_zero]; linarith only [hk.logs])
    exact ⟨m, hm, hb, fun hh => (ha hh).elim⟩
  obtain ⟨m, hm, hb, hv⟩ := he
  refine le_trans ((h.path k hk m).collect (F := amount w (fun j => thin (S j) (T j) a))
    hin ?_) (size hk (h.clock.pos i) h₃ (hs _ hin hn) (hg m hm _ hin hn) hb h₂)
  intro j hj
  by_cases ha : thin (S j) (T j) a
  · have hl := ht.trans (h.clock.mono hj.1)
    have hr := (h.clock.mono hj.2.le).trans (hn.trans hu)
    have hh := hN j (hi.trans hj.1)
    rw [amount_step w ha, h.weights,
      hk.captures hl hr ha (hv (hk.bound hl hr hh.1 ha)) hh.2]
  rw [amount_idle w ha]
  exact gain_nonneg _ _ _

theorem rare : LocallyRare T w (fun a j => thin (S j) (T j) a) := by
  intro C ε he
  have ht : Tendsto (fun i => log ⌊T i⌋₊) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp
      (tendsto_nat_floor_atTop.comp h.clock.grow))
  filter_upwards [h.bound C, (ht.const_div_atTop (6 * (5 + 8 * (C : ℝ)))).eventually
    (gt_mem_nhds he)] with i hi hu n hn ht' a
  exact (hi _ hn ht' a).trans_lt hu

theorem ordinary (hg : BoundedGain T) {c : ℝ} (hc : 0 < c)
    (hw : ∀ᶠ i : ℕ in atTop, 1 ≤ (i + 1 : ℝ) * (c * w i)) :
    UniformRare Occupation.count (fun a j => thin (S j) (T j) a) :=
  h.rare.ordinary h.clock hg hc hw

end LocalGridPath
end Rati.Learning.Huber

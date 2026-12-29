/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.CountProtocol
import Rati.Learning.Deficiency

/-!
# The large-sample cost of variance matching

For each fixed tolerance, take one pilot pair per source block.
Both the pilot error and the third-order remainder disappear.
A small fixed excess in the source variance is harmless.
-/

noncomputable section
namespace Rati.Learning.CountSimulation
open Set Real ProbDist

open Filter Topology Channel

variable {A B Θ : Type*} [Fintype A] [Fintype B] {v t ε : ℝ} {a b n : ℕ}

theorem penalty_eq (f : A → ℝ) (a : ℕ) (hb : 0 < b) (hv : 0 < v) (ht : 0 < t)
    (hn : 0 < n) :
    penalty f a b n n (t ^ 3) v (t * √b * √n) =
      (3 / √v + 2) * t +
      (2 / (t^2 * b) * √(magnitude (pilot f a b) ^ 2 / n) +
        (16 * amplitude f a b ^ 3 / (t * √b)^3) / √n) := by
  have h₁ : 0 < (b:ℝ) := by positivity
  have h₂ : 0 < (n:ℝ) := by positivity
  have h₃ := sqrt_pos.mpr h₁
  have h₄ := sqrt_pos.mpr h₂
  have h₅ := sqrt_pos.mpr hv
  rw [penalty, correction, Nat.cast_mul, sqrt_mul (by positivity : 0 ≤ (n:ℝ) * b),
    sqrt_mul (Nat.cast_nonneg n)]
  generalize √(magnitude (pilot f a b) ^ 2 / n) = c
  generalize amplitude f a b = r
  have he := sq_sqrt h₁.le
  have hf := sq_sqrt h₂.le
  generalize √(b:ℝ) = y at h₃ he ⊢
  generalize √(n:ℝ) = z at h₄ hf ⊢
  rw [← he, ← hf]
  field_simp
  ring

theorem penalty_limit (f : A → ℝ) (a : ℕ) (hb : 0 < b) (hv : 0 < v) (ht : 0 < t) :
    Tendsto (fun n : ℕ => penalty f a b n n (t ^ 3) v (t * √b * √n))
      atTop (𝓝 ((3 / √v + 2) * t)) := by
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hu := (hn.const_div_atTop (magnitude (pilot f a b) ^ 2)).sqrt
  have hw := (tendsto_sqrt_atTop.comp hn).const_div_atTop
    (16 * amplitude f a b ^ 3 / (t * √b)^3)
  have he := (tendsto_const_nhds (x := (3 / √v + 2) * t)).add
    ((hu.const_mul (2 / (t^2 * b))).add hw)
  simp only [sqrt_zero, mul_zero, add_zero] at he
  exact he.congr' ((eventually_gt_atTop 0).mono fun i hi => (penalty_eq f a hb hv ht hi).symm)

theorem relax {K : Channel Θ A ℝ} {L : Channel Θ B ℝ} {e : ℝ}
    (h : K.Simulates L e) (he : e ≤ ε) : K.Simulates L ε := by
  obtain ⟨G,hG⟩ := h
  exact ⟨G,fun x => (hG x).trans he⟩

theorem resize {K : Channel Θ A ℝ} {L : Channel Θ B ℝ} {m j : ℕ}
    (h : (K.iid a).Simulates (L.iid b) ε) (hm : a ≤ m) (hj : j ≤ b) :
    (K.iid m).Simulates (L.iid j) ε := by
  have h₁ := simulates_zero.mpr (K.iid_blackwellDominates_of_le hm)
  have h₂ := simulates_zero.mpr (L.iid_blackwellDominates_of_le hj)
  simpa only [zero_add, add_zero] using (h₁.trans h).trans h₂

theorem large_blocks (K : Channel Θ A ℝ) (L : Channel Θ Bool ℝ) (f : A → ℝ)
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (he : (3 / √v + 2) * t < ε)
    (hg : ∀ x, -(b * t ^ 3) ≤ gap (K x) f a b) (hm : ∀ x, (K x).expect f = L x true)
    (hv : 0 < v) (hq : ∀ x, v ≤ coinVar (L x true)) :
    ∀ᶠ n : ℕ in atTop, (K.iid (n * (a + 2))).Simulates (L.iid (n * b)) ε := by
  filter_upwards [(penalty_limit f a hb hv ht).eventually_le_const he,
    eventually_gt_atTop 0] with n h hn
  rw [show n * (a+2) = n+n+n*a by ring]
  exact relax (finite K L f ha hn (by positivity) hg hm hv hq (Nat.mul_pos hn hb)
    (by positivity : 0 < t * √b * √n)) h

end Rati.Learning.CountSimulation

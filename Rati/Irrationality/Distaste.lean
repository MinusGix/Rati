/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Irrationality.Pull

/-!
# Disliking what others do with their share

A value may care about our holdings as well as its own. Bounded distaste reduces the weight
that acts for us (`Divides.share_with_push`). Distaste growing with everything we have puts a
fixed ceiling on us however many resources exist (`linear_distaste_ceiling`).

`goodwill` removes distaste and keeps goodwill. It is the smallest change that does so.
See `docs/DISTASTE_AND_TRADE.md`.
-/

namespace Rati.Irrationality.Geometric

open Set Filter Topology

/-! ### Distaste -/

/-- One unit is divided. We receive the share `h`, worth `b * h` to us, and score its logarithm
with weight `1 - a`. The other value, of weight `a`, receives `c * (1 - h)`. It scores `φ` of
its own amount minus its distaste `ψ` for ours. The constant `log b` is omitted. -/
def Divides (a : ℝ) (φ ψ : ℝ → ℝ) (b c h : ℝ) : Prop :=
  h ∈ Ioo 0 1 ∧ ∀ s ∈ Ioo (0 : ℝ) 1,
    (1 - a) * Real.log s + a * (φ (c * (1 - s)) - ψ (b * s)) ≤
      (1 - a) * Real.log h + a * (φ (c * (1 - h)) - ψ (b * h))

/-- **Distaste subtracts from our weight.** The pull of its distaste for our holdings, its
*push*, is taken off `1 - a`. The pull of its own wants competes with what is left. -/
theorem Divides.balance {a b c h : ℝ} {φ ψ : ℝ → ℝ} (hd : Divides a φ ψ b c h)
    (hφ : DifferentiableAt ℝ φ (c * (1 - h))) (hψ : DifferentiableAt ℝ ψ (b * h)) :
    (1 - a - a * pull ψ (b * h)) * (1 - h) = a * h * pull φ (c * (1 - h)) := by
  have h0 : h ≠ 0 := hd.1.1.ne'
  have h1 : HasDerivAt (fun s => φ (c * (1 - s))) (deriv φ (c * (1 - h)) * (c * (0 - 1))) h :=
    HasDerivAt.comp (h₂ := φ) (h := fun s => c * (1 - s)) h hφ.hasDerivAt
      (((hasDerivAt_const h (1 : ℝ)).fun_sub (hasDerivAt_id' h)).const_mul c)
  have h2 : HasDerivAt (fun s => ψ (b * s)) (deriv ψ (b * h) * (b * 1)) h :=
    HasDerivAt.comp (h₂ := ψ) (h := fun s => b * s) h hψ.hasDerivAt
      ((hasDerivAt_id' h).const_mul b)
  have h3 := ((Real.hasDerivAt_log h0).const_mul (1 - a)).fun_add
    ((h1.fun_sub h2).const_mul a)
  have hm : IsLocalMax (fun s => (1 - a) * Real.log s + a * (φ (c * (1 - s)) - ψ (b * s))) h := by
    filter_upwards [Ioo_mem_nhds hd.1.1 hd.1.2] with s hs using hd.2 s hs
  have := hm.hasDerivAt_eq_zero h3
  unfold pull
  field_simp at this
  rw [mul_comm h b] at this
  linear_combination (1 - h) * this

/-- **Bounded distaste is tolerable.** If its push never exceeds `P` and `a * P < 1 - a`, our
share is what a weight of `1 - a - a * P` would earn, at every scale and productivity. -/
theorem Divides.share_with_push {a b c h E P : ℝ} {φ ψ : ℝ → ℝ} (hd : Divides a φ ψ b c h)
    (ha : 0 ≤ a) (hE : 0 ≤ E) (hP : a * P < 1 - a)
    (hφ : DifferentiableAt ℝ φ (c * (1 - h))) (hψ : DifferentiableAt ℝ ψ (b * h))
    (hpull : pull φ (c * (1 - h)) ≤ E) (hpush : pull ψ (b * h) ≤ P) :
    (1 - a - a * P) / (1 - a - a * P + a * E) ≤ h := by
  have hb := hd.balance hφ hψ
  rw [div_le_iff₀ (by nlinarith [mul_nonneg ha hE])]
  nlinarith [mul_le_mul_of_nonneg_left hpull (mul_nonneg ha hd.1.1.le),
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpush ha) (sub_nonneg.mpr hd.1.2.le)]

/-- The bound is attained at every scale, by logarithmic wants and distaste. -/
theorem push_bound_attained {a b c E P : ℝ} (ha : 0 < a) (hE : 0 < E) (hP : a * P < 1 - a)
    (hb : 0 < b) (hc : 0 < c) :
    Divides a (fun x => E * Real.log x) (fun x => P * Real.log x) b c
      ((1 - a - a * P) / (1 - a - a * P + a * E)) := by
  set m := 1 - a - a * P with hm
  have hm0 : 0 < m := by linarith
  have haE : 0 < a * E := mul_pos ha hE
  have hD : 0 < m + a * E := by linarith
  set h := m / (m + a * E) with hh
  have h0 : 0 < h := div_pos hm0 hD
  have h1 : 1 - h = a * E / (m + a * E) := by
    rw [hh]
    field_simp
    ring
  have h1' : 0 < 1 - h := h1 ▸ div_pos haE hD
  refine ⟨⟨h0, by linarith⟩, fun s hs => ?_⟩
  have hs1 : 0 < 1 - s := by linarith [hs.2]
  have k1 := Real.log_le_sub_one_of_pos (div_pos hs.1 h0)
  have k2 := Real.log_le_sub_one_of_pos (div_pos hs1 h1')
  rw [Real.log_div hs.1.ne' h0.ne'] at k1
  rw [Real.log_div hs1.ne' h1'.ne'] at k2
  have k3 := mul_le_mul_of_nonneg_left k1 hm0.le
  have k4 := mul_le_mul_of_nonneg_left k2 haE.le
  have k5 : m * (s / h - 1) + a * E * ((1 - s) / (1 - h) - 1) = 0 := by
    rw [h1, hh]
    field_simp
    ring
  simp only [Real.log_mul hc.ne' hs1.ne', Real.log_mul hc.ne' h1'.ne',
    Real.log_mul hb.ne' hs.1.ne', Real.log_mul hb.ne' h0.ne']
  nlinarith

/-- **Fast-growing distaste is a ceiling on us.** The agent never leaves us at an amount where
its push reaches `(1 - a) / a`, even if there is plenty for everyone. -/
theorem Divides.push_le {a b c h : ℝ} {φ ψ : ℝ → ℝ} (hd : Divides a φ ψ b c h) (ha : 0 ≤ a)
    (hφ : DifferentiableAt ℝ φ (c * (1 - h))) (hψ : DifferentiableAt ℝ ψ (b * h))
    (hpull : 0 ≤ pull φ (c * (1 - h))) : a * pull ψ (b * h) ≤ 1 - a := by
  have hb := hd.balance hφ hψ
  have : 0 ≤ (1 - a - a * pull ψ (b * h)) * (1 - h) :=
    hb ▸ mul_nonneg (mul_nonneg ha hd.1.1.le) hpull
  linarith [nonneg_of_mul_nonneg_left this (by linarith [hd.1.2] : 0 < 1 - h)]

/-- With distaste proportional to our holdings, the amount we get is at most
`(1 - a) / (a * k)`. The total `b` that could have been ours does not appear. -/
theorem linear_distaste_ceiling {a b c h k : ℝ} {φ : ℝ → ℝ} (ha : 0 < a) (hk : 0 < k)
    (hd : Divides a φ (fun x => k * x) b c h) (hφ : DifferentiableAt ℝ φ (c * (1 - h)))
    (hpull : 0 ≤ pull φ (c * (1 - h))) : b * h ≤ (1 - a) / (a * k) := by
  have := hd.push_le ha.le hφ (by fun_prop) hpull
  rw [pull_linear] at this
  rw [le_div_iff₀ (mul_pos ha hk)]
  linarith

/-! ### Keeping goodwill and dropping distaste -/

/-- Judge our amount `p` by the best that some part of it would have been worth. Holdings of
ours that a value dislikes are treated as if they were absent. -/
noncomputable def goodwill (g : ℝ → ℝ) (p : ℝ) : ℝ := sSup (g '' Icc 0 p)

variable {g : ℝ → ℝ}

theorem le_goodwill (hb : ∀ p, BddAbove (g '' Icc 0 p)) {p : ℝ} (hp : 0 ≤ p) :
    g p ≤ goodwill g p := le_csSup (hb p) ⟨p, ⟨hp, le_rfl⟩, rfl⟩

/-- After the change, more for us is never worse. -/
theorem goodwill_mono (hb : ∀ p, BddAbove (g '' Icc 0 p)) : MonotoneOn (goodwill g) (Ici 0) :=
  fun p hp q _ hpq => csSup_le_csSup (hb q) ⟨g p, p, ⟨hp, le_rfl⟩, rfl⟩
    (image_mono (Icc_subset_Icc_right hpq))

/-- **The smallest such change.** Any judgment at least as favorable as `g` that never counts
our gains against us is at least `goodwill g`. -/
theorem goodwill_le {k : ℝ → ℝ} (hk : MonotoneOn k (Ici 0)) (hgk : ∀ p ≥ 0, g p ≤ k p) {p : ℝ}
    (hp : 0 ≤ p) : goodwill g p ≤ k p := by
  refine csSup_le ⟨g p, p, ⟨hp, le_rfl⟩, rfl⟩ ?_
  rintro _ ⟨q, hq, rfl⟩
  exact (hgk q hq.1).trans (hk hq.1 hp hq.2)

/-- A value that was always glad when we did better is unchanged. -/
theorem goodwill_eq_self (hg : MonotoneOn g (Ici 0)) {p : ℝ} (hp : 0 ≤ p) : goodwill g p = g p :=
  le_antisymm (goodwill_le hg (fun _ _ => le_rfl) hp)
    (le_csSup ⟨g p, by rintro _ ⟨q, hq, rfl⟩; exact hg hq.1 hp hq.2⟩ ⟨p, ⟨hp, le_rfl⟩, rfl⟩)

/-- Pure spite has nothing left to say. -/
theorem goodwill_of_spite (hg : AntitoneOn g (Ici 0)) {p : ℝ} (hp : 0 ≤ p) :
    goodwill g p = g 0 := by
  have hz : (0 : ℝ) ∈ Icc 0 p := ⟨le_rfl, hp⟩
  refine le_antisymm (csSup_le ⟨g 0, 0, hz, rfl⟩ ?_) (le_csSup ⟨g 0, ?_⟩ ⟨0, hz, rfl⟩) <;>
    · rintro _ ⟨q, hq, rfl⟩
      exact hg (mem_Ici.mpr le_rfl) hq.1 hq.1

/-- With distaste removed, taking from us for nobody's benefit always lowers the score. -/
theorem goodwill_no_needless_harm {a : ℝ} (ha : 0 ≤ a) (ha1 : a < 1) (φ : ℝ → ℝ)
    (hb : ∀ p, BddAbove (g '' Icc 0 p)) {p p' q : ℝ} (hp : 0 < p) (hpp : p < p') :
    (1 - a) * Real.log p + a * (φ q + goodwill g p) <
      (1 - a) * Real.log p' + a * (φ q + goodwill g p') := by
  have h1 := mul_lt_mul_of_pos_left (Real.log_lt_log hp hpp) (sub_pos.mpr ha1)
  have h2 := mul_le_mul_of_nonneg_left
    (goodwill_mono hb (mem_Ici.mpr hp.le) (mem_Ici.mpr (hp.trans hpp).le) hpp.le) ha
  linarith

end Rati.Irrationality.Geometric

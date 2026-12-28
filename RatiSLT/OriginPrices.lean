/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ProbeFourth

/-! # Matching prices in squared raw score units

The two prices have exactly the same threshold on their respective
origin reports. The cap at one keeps the latent comparison valid even
when an extreme shift would make the denominator nonpositive.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning Rati.Learning.Occupation MeasureTheory Set Filter Local Real Tube NormalBand
open scoped Topology

variable {Ω : Type*} {X : ℕ → Ω → Bool} {H : ProbePlan} {ω : Ω}
variable {a b c x y t B δ ε : ℝ} {i n : ℕ}
variable {k m : ℕ} {r e s p l u v : ℝ}
open ProductModel BinaryEvidence

def originDirectPrice (b r : ℝ) := (1 + r / b) / b

def originLatentPrice (b r : ℝ) :=
  (1 - 1 / b) / max (1 - 1 / b) (log b - logShift 0 - r / b)

theorem direct_origin_iff (hb : 0 < b) (x r : ℝ) :
    (x < originDirectPrice b r ↔ originDirect b x < r) ∧
    (originDirectPrice b r < x ↔ r < originDirect b x) := by
  rw [originDirectPrice, originDirect, ← lt_div_iff₀' hb, ← div_lt_iff₀' hb,
    lt_div_iff₀' hb, div_lt_iff₀' hb]
  constructor <;> constructor <;> intro hh <;> linarith only [hh]

theorem latent_origin_iff (hb : 1 < b) (hy : y ∈ Ioo (0 : ℝ) 1) (r : ℝ) :
    (y < originLatentPrice b r ↔ originLatent b y < r) ∧
    (originLatentPrice b r < y ↔ r < originLatent b y) := by
  have hp := zero_lt_one.trans hb
  have hc := sub_pos.mpr ((div_lt_one hp).mpr hb)
  have hm := hc.trans_le (le_max_left _ (log b - logShift 0 - r / b))
  have he : 1 - 1 / b < (1 - 1 / b) / y :=
    (lt_div_iff₀ hy.1).mpr (mul_lt_of_lt_one_right hc hy.2)
  rw [originLatentPrice, originLatent, lt_div_iff₀' hm, div_lt_iff₀' hm,
    ← lt_div_iff₀ hy.1, ← div_lt_iff₀ hy.1, max_lt_iff, lt_max_iff,
    and_iff_right he, or_iff_right he.not_gt, ← lt_div_iff₀' hp, ← div_lt_iff₀' hp]
  constructor <;> constructor <;> intro hh <;> linarith only [hh]

def originD (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω) (r : ℝ) (i : ℕ) :=
  originDirectPrice (H.infoPath X ω i) r

def originL (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω) (r : ℝ) (i : ℕ) :=
  originLatentPrice (H.infoPath X ω i) r

def originAligned (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω) (r : ℝ) (i : ℕ) :=
  (H.scorePath 0 X i ω ^ 2 < r ∧ H.directPath X i ω < H.originD X ω r i ∧
    H.latentPath X i ω < H.originL X ω r i) ∨
  (r < H.scorePath 0 X i ω ^ 2 ∧ H.originD X ω r i < H.directPath X i ω ∧
    H.originL X ω r i < H.latentPath X i ω)

private theorem origin_separation (hl : 1 ≤ l) (hu : r + 1 ≤ u) (he : l * e < 1)
    (hd : min u s - e ≤ x) (hd' : x ≤ s + e)
    (hv : min u s - e ≤ y) (hv' : y ≤ s + e)
    (hh : 1 ≤ l * |s - r|) :
    (s < r ∧ x < r ∧ y < r) ∨ (r < s ∧ r < x ∧ r < y) := by
  have hp := zero_lt_one.trans_le hl
  have hδ := (mul_lt_mul_iff_right₀ hp).mp (he.trans_le hh)
  have h₁ : e < 1 := (lt_div_iff₀' hp).mpr he |>.trans_le (div_le_one hp |>.mpr hl)
  have h₂ := pos_of_mul_pos_right (zero_lt_one.trans_le hh) hp.le
  rcases le_total s r with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)] at hδ h₂
    left
    exact ⟨by linarith, by linarith only [hd', hδ], by linarith only [hv', hδ]⟩
  rw [abs_of_nonneg (sub_nonneg.mpr h)] at hδ h₂
  have hh' : r + e < min u s := lt_min (by linarith only [hu, h₁]) (by linarith only [hδ])
  exact Or.inr ⟨sub_pos.mp h₂, by linarith only [hh', hd], by linarith only [hh', hv]⟩

theorem Typical.origin_margin (h : H.Typical X ω) (hf : SublinearFourth (H.designs X ω))
    (k m : ℕ) :
    ∀ᶠ i in atTop, ∀ r : ℝ, r + 1 ≤ log (H.timePath X i ω) ^ m → ¬H.originAligned X ω r i →
      log (H.timePath X i ω) ^ k * |H.scorePath 0 X i ω ^ 2 - r| < 1 := by
  filter_upwards [h.origin_estimate hf k m, h.info_top.eventually (eventually_gt_atTop 1),
    h.approx.log_top.eventually (eventually_ge_atTop 1)] with i hi hb hl r hr hn
  obtain ⟨e, hd, hd', hv, hv', he⟩ := hi
  have hx := direct_origin_iff (zero_lt_one.trans hb) (H.directPath X i ω) r
  have hy := latent_origin_iff hb (H.latentPath_mem X ω i) r
  by_contra! hh
  apply hn
  rw [originAligned, originD, originL, hx.1, hy.1, hx.2, hy.2]
  exact origin_separation (one_le_pow₀ hl) hr he hd hd' hv hv' hh

end Rati.SLT.DiscountProbe.ProbePlan

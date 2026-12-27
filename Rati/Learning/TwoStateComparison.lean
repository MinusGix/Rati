/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.TwoStateGuesses

/-!
# The exact simulation region between two-state experiments

One test per output of the reference experiment gives the entire
region of error pairs, including vertical and horizontal edges.
-/

noncomputable section
namespace Rati.Learning.Channel.TwoState
open Set Rati.Math

variable {Y Z : Type*} [Fintype Y] [Fintype Z] (K : Channel Bool Y ℝ)
    (L : Channel Bool Z ℝ) {d e : ℝ}

/-- The improvement in guessing the state with prior t on false. -/
def gap (t : ℝ) := curve L t - curve K t

theorem gap_le {t : ℝ} (v : t ∈ Icc 0 1) (hd : 0 ≤ d) (he : 0 ≤ e)
    (h : ∀ y, gap K L (cut K y) ≤ cut K y * d + (1 - cut K y) * e) :
    gap K L t ≤ t * d + (1 - t) * e := by
  obtain ⟨l,r,a,b,x,y,g⟩ := bracket K v
  have p : gap K L l ≤ l * d + (1 - l) * e := by
    rcases a with rfl|⟨i,rfl⟩
    · simpa [gap,curve_zero] using he
    exact h i
  have q : gap K L r ≤ r * d + (1 - r) * e := by
    rcases b with rfl|⟨i,rfl⟩
    · simpa [gap,curve_one] using hd
    exact h i
  rcases x.eq_or_lt with rfl|u
  · exact p
  apply le_of_mul_le_mul_left _ (sub_pos.mpr (u.trans_le y))
  unfold gap at p q ⊢
  linarith only [curve_le L x y,curve_eq K x y g,
    mul_le_mul_of_nonneg_left p (sub_nonneg.mpr y),
    mul_le_mul_of_nonneg_left q (sub_nonneg.mpr x)]

theorem all_gains (hd : 0 ≤ d) (he : 0 ≤ e)
    (h : ∀ y, gap K L (cut K y) ≤ cut K y * d + (1 - cut K y) * e)
    (a b : ℝ) (p : 0 ≤ a) (q : 0 ≤ b) :
    gain L a b ≤ gain K a b + (a * d + b * e) := by
  rcases (add_nonneg p q).eq_or_lt with z|z
  · have x : a = 0 := by linarith only [p,q,z]
    have y : b = 0 := by linarith only [p,q,z]
    simp [gain,x,y]
  let t := a / (a + b)
  have v : t ∈ Icc 0 1 :=
    ⟨div_nonneg p z.le,div_le_one_of_le₀ (le_add_of_nonneg_right q) z.le⟩
  have s := mul_le_mul_of_nonneg_left (gap_le K L v hd he h) z.le
  have l : (a + b) * t = a := mul_div_cancel₀ _ z.ne'
  have r : (a + b) * (1 - t) = b := by rw [mul_sub,l]; ring
  rw [gap,curve,curve,mul_sub,← gain_scale _ _ _ _ z.le,← gain_scale _ _ _ _ z.le,
    mul_add,← mul_assoc,← mul_assoc _ _ e,l,r] at s
  exact sub_le_iff_le_add'.mp s

variable {K L} {w : Bool → ℝ}

theorem gap_le_of_rows (h : K.SimulatesRows L w) {t : ℝ} (v : t ∈ Icc 0 1) :
    gap K L t ≤ t * w false + (1 - t) * w true := by
  let s := fun i : Bool => if i then t else 1 - t
  have a (i) : 0 ≤ s i := by
    cases i
    · exact sub_nonneg.mpr v.2
    exact v.1
  exact sub_le_iff_le_add'.mpr (gain_of_rows K L h s a)

theorem rows_iff_cut [Nonempty Z] (p : ∀ x, 0 ≤ w x) :
    K.SimulatesRows L w ↔ ∀ y, gap K L (cut K y) ≤
      cut K y * w false + (1 - cut K y) * w true :=
  ⟨fun h y => gap_le_of_rows h (cut_mem K y),fun h =>
    rows_of_gain K L p (all_gains K L (p _) (p _) h)⟩

/-- No divisions are needed. Test the two column entries in reverse
order as the rewards for correct guesses of false and true. -/
theorem rows_iff_guess [Nonempty Z] (p : ∀ x, 0 ≤ w x) :
    K.SimulatesRows L w ↔ ∀ y,
      L.optimum (guess (fun x => K x y)) - K.optimum (guess (fun x => K x y)) ≤
        K true y * w false + K false y * w true := by
  constructor
  · intro h y
    rw [gain_guess,gain_guess,add_sub_add_right_eq_sub]
    exact sub_le_iff_le_add'.mpr (gain_of_rows K L h (fun x => K x y)
      (fun x => (K x).nonneg y))
  intro h
  apply (rows_iff_cut p).mpr
  intro y
  have s := h y
  rw [gain_guess,gain_guess,add_sub_add_right_eq_sub] at s
  rcases (add_nonneg ((K false).nonneg y) ((K true).nonneg y)).eq_or_lt with z|z
  · simpa [gap,cut,← z,curve_zero] using p true
  have a : (K false y + K true y) * cut K y = K true y := mul_div_cancel₀ _ z.ne'
  have b : (K false y + K true y) * (1 - cut K y) = K false y := by rw [mul_sub,a]; ring
  apply le_of_mul_le_mul_left _ z
  rw [gap,curve,curve,mul_sub,← gain_scale _ _ _ _ z.le,← gain_scale _ _ _ _ z.le,
    mul_add,← mul_assoc,← mul_assoc _ _ (w true),a,b]
  exact s

theorem simulates_iff_cut [Nonempty Z] {ε : ℝ} :
    K.Simulates L ε ↔ 0 ≤ ε ∧ ∀ y, gap K L (cut K y) ≤ ε := by
  have eq (a : ℝ) : a * ε + (1 - a) * ε = ε := by ring
  constructor
  · intro h
    have p := deficiency_nonneg.trans (simulates_iff_deficiency.mp h)
    exact ⟨p,fun y =>
      ((rows_iff_cut (K := K) (L := L) (fun _ => p)).mp h y).trans_eq (eq _)⟩
  rintro ⟨p,f⟩
  exact (rows_iff_cut (K := K) (L := L) (fun _ => p)).mpr
    (fun y => (f y).trans_eq (eq _).symm)

/-- Evaluate the entire uniform deficiency by m weighted guesses
when the reference has m outputs. -/
theorem exact [Nonempty Y] [Nonempty Z] (K : Channel Bool Y ℝ) (L : Channel Bool Z ℝ) :
    K.deficiency L = max 0 (finMax fun y => gap K L (cut K y)) := by
  apply le_antisymm
  · exact simulates_iff_deficiency.mp (simulates_iff_cut.mpr
      ⟨le_max_left _ _,fun y =>
        (le_finMax (fun i => gap K L (cut K i)) y).trans (le_max_right _ _)⟩)
  obtain ⟨p,g⟩ := simulates_iff_cut.mp (best_simulation K L).1
  exact max_le p (finMax_le_iff.mpr g)

end Rati.Learning.Channel.TwoState

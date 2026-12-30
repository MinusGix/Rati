/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.LogicalInduction.QuoteDistance
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.MinMax
import Mathlib.Tactic.Linarith

/-!
# A continuous rational update for finite quote tests

A direction `u` gives positive weight only to rows within one point of
the largest score. Averaging them yields a hull point without breaking
ties in the proportional rule. The priority rule spends its unit mass in
row order without any division. Both rules clip each coordinate of the
direction to incorporate a tolerance `τ`.
The update uses no oracle for the closest mixture or separating portfolio.
-/

public section

namespace Rati.LogicalInduction.QuoteDescent

open Finset

variable {m k : ℕ}

/-- Normalize all weights together, or fill one unit of mass in row order. -/
inductive Blend
  | proportional
  | priority
  deriving DecidableEq, Repr

@[expose] def before (f : Fin (m + 1) → ℚ) (i : Fin (m + 1)) : ℚ :=
  ∑ j, if j < i then f j else 0

@[expose] def portion (f : Fin (m + 1) → ℚ) (i : Fin (m + 1)) : ℚ :=
  min (f i) (max 0 (1 - before f i))

private theorem cap_add (x a : ℚ) (ha : 0 ≤ a) :
    min 1 x + min a (max 0 (1 - x)) = min 1 (x + a) := by
  rcases le_total x 1 with h | h
  · rw [min_eq_right h, max_eq_right (sub_nonneg.mpr h), ← min_add_add_left,
      add_sub_cancel, min_comm]
  · rw [min_eq_left h, max_eq_left (sub_nonpos.mpr h), min_eq_right ha, add_zero,
      min_eq_left (h.trans (le_add_of_nonneg_right ha))]

/-- Taking in order only as much as fits gives the total capped at one. -/
theorem sum_portion (f : Fin (m + 1) → ℚ) (hf : ∀ i, 0 ≤ f i) :
    ∑ i, portion f i = min 1 (∑ i, f i) := by
  let upto (g : Fin (m + 1) → ℚ) (n : ℕ) := ∑ j, if j.val < n then g j else 0
  have succ (g : Fin (m + 1) → ℚ) (i : Fin (m + 1)) :
      upto g (i.val + 1) = upto g i.val + g i := by
    have e (j : Fin (m + 1)) : (if j.val < i.val + 1 then g j else 0) =
        (if j.val < i.val then g j else 0) + (if j = i then g j else 0) := by
      by_cases h : j = i
      · subst j
        simp
      · have ne : j.val ≠ i.val := fun eq => h (Fin.ext eq)
        simp [h, show j.val < i.val + 1 ↔ j.val < i.val by omega]
    simp [upto, e, sum_add_distrib]
  have capped (n : ℕ) (hn : n ≤ m + 1) : upto (portion f) n = min 1 (upto f n) := by
    induction n with
    | zero => simp [upto]
    | succ n ih =>
      let i : Fin (m + 1) := ⟨n,hn⟩
      rw [succ (portion f) i, succ f i, ih (Nat.le_of_succ_le hn)]
      exact cap_add (before f i) (f i) (hf i)
  simpa [upto] using capped (m + 1) le_rfl

section Update

variable (A : Fin (m + 1) → Fin (k + 1) → ℚ) (u : Fin (k + 1) → ℚ)

@[expose] def score (i : Fin (m + 1)) : ℚ := ∑ j, u j * A i j

@[expose] def peak : ℚ :=
  ((List.finRange (m + 1)).map (score A u)).foldr max (score A u 0)

@[expose] def raw (i : Fin (m + 1)) : ℚ := max 0 (1 + score A u i - peak A u)

@[expose] def mass : ℚ := ∑ i, raw A u i

@[expose] def prediction (rule : Blend) (A : Fin (m + 1) → Fin (k + 1) → ℚ)
    (u : Fin (k + 1) → ℚ) (j : Fin (k + 1)) : ℚ :=
  match rule with
  | .proportional => (∑ i, raw A u i * A i j) * (max 1 (mass A u))⁻¹
  | .priority => ∑ i, portion (raw A u) i * A i j

@[expose] def clip (x : ℚ) : ℚ := max (-1) (min 1 x)

/-- The quote minus a mixture of highly scored rows and a bounded correction. -/
@[expose] def step (rule : Blend) (A : Fin (m + 1) → Fin (k + 1) → ℚ)
    (v : Fin (k + 1) → ℚ) (τ : ℚ) (u : Fin (k + 1) → ℚ) (j : Fin (k + 1)) : ℚ :=
  v j - prediction rule A u j - τ * clip (u j)

theorem score_le_peak (i : Fin (m + 1)) : score A u i ≤ peak A u :=
  List.le_max_of_le' _ (List.mem_map_of_mem (List.mem_finRange i)) le_rfl

theorem one_le_mass : 1 ≤ mass A u := by
  have attains (l : List (Fin (m + 1))) :
      ∃ i, (l.map (score A u)).foldr max (score A u 0) = score A u i := by
    induction l with
    | nil => exact ⟨0, rfl⟩
    | cons i l ih =>
      obtain ⟨j,hj⟩ := ih
      rw [List.map_cons, List.foldr_cons, hj]
      rcases max_choice (score A u i) (score A u j) with h | h
      · exact ⟨i,h⟩
      · exact ⟨j,h⟩
  obtain ⟨i,hi⟩ := attains (List.finRange (m + 1))
  have e : raw A u i = 1 := by simp [raw, peak, hi]
  exact e.symm.trans_le (single_le_sum (f := raw A u) (fun _ _ => le_max_left ..) (mem_univ i))

/-- The prediction is an exact probability mixture. A row with positive
weight has score at least `peak - 1`. -/
theorem mixture (rule : Blend) (A : Fin (m + 1) → Fin (k + 1) → ℚ)
    (u : Fin (k + 1) → ℚ) :
    ∃ w : Fin (m + 1) → ℚ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧
      (∀ j, prediction rule A u j = ∑ i, w i * A i j) ∧
      ∀ i, 0 < w i → peak A u - 1 ≤ score A u i := by
  have supp (i) (hi : 0 < raw A u i) : peak A u - 1 ≤ score A u i := by
    by_contra! h
    exact hi.ne (max_eq_left (by linarith only [h])).symm
  cases rule with
  | proportional =>
    have pos : 0 < mass A u := zero_lt_one.trans_le (one_le_mass A u)
    refine ⟨fun i => raw A u i * (mass A u)⁻¹,
      fun i => mul_nonneg (le_max_left ..) (inv_nonneg.mpr pos.le), ?_, ?_, ?_⟩
    · rw [← sum_mul]
      exact mul_inv_cancel₀ pos.ne'
    · intro j
      simp only [prediction, max_eq_right (one_le_mass A u), sum_mul]
      exact sum_congr rfl fun i _ => mul_right_comm _ _ _
    · exact fun i hi => supp i (pos_of_mul_pos_left hi (inv_nonneg.mpr pos.le))
  | priority =>
    refine ⟨portion (raw A u), fun i => le_min (le_max_left ..) (le_max_left ..),
      ?_, fun _ => rfl, fun i hi => supp i (hi.trans_le (min_le_left ..))⟩
    rw [sum_portion (raw A u) (fun _ => le_max_left ..)]
    exact min_eq_left (one_le_mass A u)

end Update

private theorem mix_le {w f : Fin (m + 1) → ℚ} {c : ℚ} (hw : ∀ i, 0 ≤ w i)
    (one : ∑ i, w i = 1) (hf : ∀ i, f i ≤ c) : ∑ i, w i * f i ≤ c := by
  calc
    _ ≤ ∑ i, w i * c := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hf i) (hw i)
    _ = c := by rw [← sum_mul, one, one_mul]

private theorem mix_score (A : Fin (m + 1) → Fin (k + 1) → ℚ)
    (u : Fin (k + 1) → ℚ) (w : Fin (m + 1) → ℚ) :
    ∑ j, u j * (∑ i, w i * A i j) = ∑ i, w i * score A u i := by
  simp only [score, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

private theorem clip_abs (x : ℚ) : |clip x| ≤ 1 :=
  abs_le.mpr ⟨le_max_left .., max_le (by decide) (min_le_left ..)⟩

private theorem clip_loss (x : ℚ) : |x| - x * clip x ≤ 1 := by
  rcases le_or_gt x (-1) with h | h
  · rw [abs_of_nonpos (h.trans (by decide)), clip,
      max_eq_left ((min_le_right _ _).trans h), mul_neg_one, sub_self]
    exact zero_le_one
  rcases le_or_gt 1 x with e | e
  · rw [abs_of_nonneg (zero_le_one.trans e), clip, min_eq_left e,
      max_eq_right (by decide), mul_one, sub_self]
    exact zero_le_one
  rw [clip, min_eq_right e.le, max_eq_right h.le]
  exact (sub_le_self _ (mul_self_nonneg x)).trans (abs_le.mpr ⟨h.le, e.le⟩)

variable {A : Fin (m + 1) → Fin (k + 1) → ℚ} {v h y : Fin (k + 1) → ℚ} {d τ : ℚ}

/-- A unit portfolio's guaranteed margin decreases by at most the tolerance,
regardless of the direction used to select a mixture. -/
theorem edge (rule : Blend) (norm : ∑ j, |h j| ≤ 1)
    (profit : ∀ i, d ≤ ∑ j, h j * (v j - A i j))
    (hτ : 0 ≤ τ) (u : Fin (k + 1) → ℚ) :
    d - τ ≤ ∑ j, h j * step rule A v τ u j := by
  obtain ⟨w,hw,one,pred,_⟩ := mixture rule A u
  have bound : ∑ j, h j * prediction rule A u j ≤ (∑ j, h j * v j) - d := by
    simp_rw [pred]
    rw [mix_score]
    refine mix_le hw one fun i => ?_
    have e := profit i
    simp only [mul_sub, sum_sub_distrib] at e
    exact le_sub_comm.mp e
  have offset : ∑ j, h j * (τ * clip (u j)) ≤ τ := by
    have e := QuoteDistance.exposure_le (v := fun j => τ * clip (u j)) (P := fun _ => 0)
      (ε := τ) norm fun j => by
        rw [sub_zero, abs_mul, abs_of_nonneg hτ]
        exact mul_le_of_le_one_right hτ (clip_abs _)
    simpa only [sub_zero] using (le_abs_self _).trans e
  simp only [step, mul_sub, sum_sub_distrib]
  exact sub_le_sub (le_sub_comm.mp bound) offset

/-- Bounded payoffs and quotes give a coordinate bound independent of `u`. -/
theorem small (rule : Blend) (hA : ∀ i j, 0 ≤ A i j ∧ A i j ≤ 1) (hv : ∀ j, 0 ≤ v j ∧ v j ≤ 1)
    (hτ : 0 ≤ τ ∧ τ ≤ 1) (u : Fin (k + 1) → ℚ) (j : Fin (k + 1)) :
    |step rule A v τ u j| ≤ 2 := by
  obtain ⟨w,hw,one,pred,_⟩ := mixture rule A u
  have lo : 0 ≤ prediction rule A u j := (pred j).symm ▸
    sum_nonneg fun i _ => mul_nonneg (hw i) (hA i j).1
  have hi : prediction rule A u j ≤ 1 := (pred j).trans_le (mix_le hw one fun i => (hA i j).2)
  have c : |τ * clip (u j)| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg hτ.1]
    exact (mul_le_of_le_one_right hτ.1 (clip_abs _)).trans hτ.2
  rw [step, abs_le]
  constructor <;> linarith only [lo, hi, (hv j).1, (hv j).2, (abs_le.mp c).1, (abs_le.mp c).2]

/-- Against any comparison quote within tolerance of the hull, the excess
in direction `u` costs at most one for the mixture plus one per coordinate. -/
theorem reg (rule : Blend) (hτ : 0 ≤ τ ∧ τ ≤ 1) (hy : (QuoteDistance.optimal A y).δ ≤ τ)
    (u : Fin (k + 1) → ℚ) :
    ∑ j, u j * step rule A v τ u j ≤
      (∑ j, u j * (v j - y j)) + 1 + (Fintype.card (Fin (k + 1)) : ℚ) := by
  obtain ⟨w,hw,one,pred,supp⟩ := mixture rule A u
  have lower : peak A u - 1 ≤ ∑ j, u j * prediction rule A u j := by
    simp_rw [pred]
    rw [mix_score]
    calc
      _ = ∑ i, w i * (peak A u - 1) := by rw [← sum_mul, one, one_mul]
      _ ≤ _ := sum_le_sum fun i _ => by
        rcases (hw i).eq_or_lt with e | h
        · rw [← e, zero_mul, zero_mul]
        · exact mul_le_mul_of_nonneg_left (supp i h) h.le
  obtain ⟨q,hq,total,err⟩ := ((QuoteDistance.optimal A y).fits_iff τ).mp hy
  let p := fun j => ∑ i, q i * A i j
  have upper : ∑ j, u j * p j ≤ peak A u :=
    (mix_score A u q).trans_le (mix_le hq total (score_le_peak A u))
  have loss (j : Fin (k + 1)) : u j * y j - u j * (τ * clip (u j)) ≤ u j * p j + 1 := by
    have b : u j * (y j - p j) ≤ |u j| * τ := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (err j) (abs_nonneg _)
    have c := (mul_le_of_le_one_right hτ.1 (clip_loss (u j))).trans hτ.2
    linarith only [b, c]
  have e := sum_le_sum (s := univ) fun j _ => loss j
  simp only [step, mul_sub, sum_sub_distrib, sum_add_distrib, sum_const, card_univ,
    nsmul_eq_mul, mul_one] at e ⊢
  linarith only [e, lower, upper]

end Rati.LogicalInduction.QuoteDescent

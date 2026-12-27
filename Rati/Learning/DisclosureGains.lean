/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.Gains
import Rati.Learning.DisclosureGap

/-!
# Sharp loss from silence with a specified prior
-/

noncomputable section
namespace Rati.Learning.Channel

open Rati.Math Set

variable {Z : Type} [Fintype Z] [Nonempty Z] (s : Bool → ℝ)
  (hs : ∀ x, 0 ≤ s x ∧ s x ≤ 1) {w : Bool → ℝ}

/-- Largest multiplier of the opposite-silence guessing game
allowed by the state weights when both silence rates are positive.
At a zero rate the source is perfect and zero suffices. -/
def guessScale (w : Bool → ℝ) := min (w false / s true) (w true / s false)

include hs in
theorem guessScale_nonneg (h : ∀ x, 0 ≤ w x) : 0 ≤ guessScale s w :=
  le_min (div_nonneg (h _) (hs _).1) (div_nonneg (h _) (hs _).1)

include hs in
theorem scaled_guess (h : ∀ x, 0 ≤ w x) (x a : Bool) :
    guessScale s w * guess s x a ∈ Icc 0 (w x) := by
  rw [guess]
  split
  · refine ⟨mul_nonneg (guessScale_nonneg s hs h) (hs _).1,?_⟩
    rcases (hs (!x)).1.eq_or_lt with g|g
    · rw [← g,mul_zero]
      exact h _
    rw [← le_div_iff₀ g]
    cases x
    · exact min_le_left _ _
    exact min_le_right _ _
  rw [mul_zero]
  exact ⟨le_rfl,h _⟩

include hs in
theorem Regret.silent_weights (u : Bool → Z → ℝ) (h : ∀ x a, u x a ∈ Icc 0 (w x))
    (p : 0 < s false * s true) : silent u s ≤ s false * s true * guessScale s w := by
  have a : 0 < s false := pos_of_mul_pos_left p (hs true).1
  have b : 0 < s true := pos_of_mul_pos_right p (hs false).1
  have t (x) : silent u s ≤ s x * w x :=
    (silent_bound u s hs x).trans (mul_le_mul_of_nonneg_left
      ((sub_le_self _ (le_finMin_iff.mpr fun z => (h x z).1)).trans
        (finMax_le_iff.mpr fun z => (h x z).2)) (hs x).1)
  rw [guessScale,mul_min_of_nonneg _ _ p.le,mul_assoc,mul_div_cancel₀ _ b.ne',
    mul_comm (s false) (s true),mul_assoc,mul_div_cancel₀ _ a.ne']
  exact le_min (t _) (t _)

omit [Nonempty Z] in
theorem gain_guess (K : Channel Bool Z ℝ) (h : ∀ x, 0 ≤ w x) :
    guessScale s w * (s false * s true - overlap s K) ∈ (disclosure s hs).gains K w := by
  let v x a := guessScale s w * guess s x a
  have e (x a) : v x a = 0 + guessScale s w * guess s x a := (zero_add _).symm
  refine ⟨Bool,inferInstance,inferInstance,v,scaled_guess s hs h,?_⟩
  have g := guessScale_nonneg s hs h
  rw [row_affine K (fun _ => 0) g e,row_affine _ (fun _ => 0) g e,guess_value,guess_value,
    overlap_disclosure s s hs (fun x => (hs x).1),mul_comm (s true),min_self]
  ring

/-- One binary guessing problem, with a scale adjusted to the
specified prior, or the zero table, attains the largest decision gain
of *any* target experiment over this disclosure. -/
theorem disclosure_gains (K : Channel Bool Z ℝ) (h : ∀ x, 0 ≤ w x) :
    IsGreatest ((disclosure s hs).gains K w)
      (guessScale s w * max 0 (s false * s true - overlap s K)) := by
  constructor
  · rcases le_total 0 (s false * s true - overlap s K) with t|t
    · rw [max_eq_right t]
      exact gain_guess s hs K h
    rw [max_eq_left t,mul_zero]
    exact gains_zero _ _ h
  rintro _ ⟨A,f,n,u,b,rfl⟩
  have r := le_max_left (0 : ℝ) (s false * s true - overlap s K)
  rcases (mul_nonneg (hs false).1 (hs true).1).eq_or_lt with p|p
  · have a : (disclosure s hs).BlackwellDominates K := by
      rw [binary_disclosure_iff,← p]
      exact Finset.sum_nonneg fun z _ => le_min
        (mul_nonneg (hs true).1 ((K false).nonneg z))
        (mul_nonneg (hs false).1 ((K true).nonneg z))
    exact (sub_nonpos.mpr (a.optimum_le u)).trans (mul_nonneg (guessScale_nonneg s hs h) r)
  classical
  obtain ⟨d,e⟩ := finMax_exists (K.payoff u)
  let v x z := u x (d z)
  obtain ⟨g,t⟩ := Regret.reply v s hs
  have a : (disclosure s hs).payoff v g ≤ (disclosure s hs).optimum u :=
    payoff_le_optimum (disclosure s hs) u (d ∘ g)
  rw [t] at a
  change K.optimum u = K.score v at e
  rw [e]
  apply le_of_mul_le_mul_left _ p
  have q := Regret.silent_weights s hs v (w := w) (fun x z => b x (d z)) p
  linarith only [Regret.lower v s hs K,mul_le_mul_of_nonneg_left a p.le,
    mul_le_mul_of_nonneg_right (le_max_right 0 (s false * s true - overlap s K))
      (Regret.silent_nonneg v s hs),mul_le_mul_of_nonneg_right q r]

/-- A prior changes all losses against the same source by a
single factor, independent of which experiment it is compared to. -/
def alignment (w : Bool → ℝ) := guessScale s w * (s false + s true)

theorem disclosure_gains_eq (K : Channel Bool Z ℝ) (h : ∀ x, 0 ≤ w x) :
    IsGreatest ((disclosure s hs).gains K w)
      (alignment s w * (disclosure s hs).deficiency K) := by
  rcases (add_nonneg (hs false).1 (hs true).1).eq_or_lt with p|p
  · have t := disclosure_gains s hs K h
    have z : s false = 0 := by linarith only [p,(hs false).1,(hs true).1]
    have a : guessScale s w = 0 := by
      apply le_antisymm _ (guessScale_nonneg s hs h)
      exact (min_le_right _ _).trans_eq (by rw [z,div_zero])
    simpa only [alignment,a,zero_mul] using t
  rw [alignment,deficiency_from_disclosure,mul_assoc,mul_max_of_nonneg _ _ p.le,
    mul_zero,mul_div_cancel₀ _ p.ne']
  exact disclosure_gains s hs K h

include hs in
theorem alignment_nonneg (h : ∀ x, 0 ≤ w x) : 0 ≤ alignment s w :=
  mul_nonneg (guessScale_nonneg s hs h) (add_nonneg (hs false).1 (hs true).1)

/-- With both silence rates positive, one and the same prior
attains the worst-case gap for every target. -/
theorem worst_disclosure_prior (K : Channel Bool Z ℝ)
    (p : ∀ x, 0 < s x) :
    let w := fun x => s (!x) / (s false + s true)
    (∑ x, w x) = 1 ∧ IsGreatest ((disclosure s hs).gains K w) ((disclosure s hs).deficiency K) := by
  let w := fun x => s (!x) / (s false + s true)
  have t := add_pos (p false) (p true)
  have e (x : Bool) : w x / s (!x) = 1 / (s false + s true) := by
    unfold w
    rw [div_right_comm,div_self (p _).ne']
  have a : alignment s w = 1 := by
    unfold alignment guessScale
    rw [show w false / s true = _ from e false,show w true / s false = _ from e true,
      min_self,div_mul_cancel₀ _ t.ne']
  refine ⟨?_,?_⟩
  · change (∑ x, w x) = _
    simp [w,← add_div,t.ne']
  have k := disclosure_gains_eq s hs K (w := w) (fun x => (div_pos (p _) t).le)
  rwa [a,one_mul] at k

end Rati.Learning.Channel

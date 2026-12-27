/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.TwoStateHull

/-!
# Testing two-state problems by weighted binary guesses

Allow different errors in the two rows. Every nonnegative weighted
reward table is bounded by the sum of the two row charges, provided
that all two-action guesses obey these bounds.
-/

noncomputable section
namespace Rati.Learning.Channel.TwoState
open Set Rati.Math

variable {Y Z A : Type*} [Fintype Y] [Fintype Z] (K : Channel Bool Y ℝ)
    (L : Channel Bool Z ℝ) {d e : ℝ}

/-- Advantage over always guessing the second state. -/
def gain (a b : ℝ) := ∑ y, max (K false y * a - K true y * b) 0

def total (s : Finset A) (h : s.Nonempty) (a b : A → ℝ) :=
  ∑ y, envelope a b s h (K false y) (K true y)

theorem flat {s : Finset A} {a b : A → ℝ} {i : A} (h : s.Nonempty)
    (l : Last a b s i) (u : ∀ j ∈ s, b j ≤ b i) : total K s h a b = a i + b i := by
  have t (y) : envelope a b s h (K false y) (K true y) =
      K false y * a i + K true y * b i := envelope_at a b h l.1 _ _ fun j f =>
    add_le_add (mul_le_mul_of_nonneg_left (l.2 j f).1 ((K false).nonneg y))
      (mul_le_mul_of_nonneg_left (u j f) ((K true).nonneg y))
  simp only [total,t,Finset.sum_add_distrib,← Finset.sum_mul,ProbDist.sum_eq_one,one_mul]

theorem total_split {s u : Finset A} {a b : A → ℝ} {r t : ℝ}
    (hs : s.Nonempty) (hu : u.Nonempty)
    (p : ∀ (hs : s.Nonempty) (hu : u.Nonempty) (p q : ℝ), 0 ≤ q →
      envelope a b s hs p q = envelope a b u hu p q + max (p * r - q * t) 0) :
    total K s hs a b = total K u hu a b + gain K r t := by
  rw [total,total,gain,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun z _ => p _ _ _ _ ((K true).nonneg z)

theorem total_le (a b : A → ℝ) (hd : 0 ≤ d) (he : 0 ≤ e)
    (test : ∀ r t, 0 ≤ r → 0 ≤ t → gain L r t ≤ gain K r t + (r * d + t * e))
    {B : ℝ} (low : ∀ i, 0 ≤ a i) (high : ∀ i, b i ≤ B)
    (s : Finset A) (hs : s.Nonempty) {i : A} (l : Last a b s i) :
    total L s hs a b ≤ total K s hs a b + (a i * d + (B - b i) * e) := by
  classical
  induction s using Finset.strongInductionOn generalizing i with
  | _ s ih =>
    by_cases h : ∃ j ∈ s, b i < b j
    · obtain ⟨j,u,r,g,x,y,p⟩ := peel a b l h
      have hu : u.Nonempty := ⟨j,g.1⟩
      rw [total_split K hs hu p,total_split L hs hu p]
      linarith only [ih u r hu g,test _ _ (sub_nonneg.mpr x.le) (sub_nonneg.mpr y.le)]
    push Not at h
    rw [flat K hs l h,flat L hs l h]
    exact le_add_of_nonneg_right (add_nonneg (mul_nonneg (low _) hd)
      (mul_nonneg (sub_nonneg.mpr (high _)) he))

variable [Fintype A] [Nonempty A]

theorem optimum_total (u : Bool → A → ℝ) :
    K.optimum u = total K Finset.univ Finset.univ_nonempty (u false) (u true) := by
  rw [optimum_sum]
  simp only [total,envelope,finMax,Fintype.sum_bool,add_comm]

theorem optimum_le (hd : 0 ≤ d) (he : 0 ≤ e)
    (test : ∀ r t, 0 ≤ r → 0 ≤ t → gain L r t ≤ gain K r t + (r * d + t * e))
    {w : Bool → ℝ} {u : Bool → A → ℝ} (b : ∀ i j, u i j ∈ Icc 0 (w i)) :
    L.optimum u ≤ K.optimum u + (w false * d + w true * e) := by
  obtain ⟨i,h⟩ := last_exists (u false) (u true) Finset.univ_nonempty
  rw [optimum_total,optimum_total]
  exact (total_le K L _ _ hd he test (fun j => (b false j).1)
    (fun j => (b true j).2) _ _ h).trans (add_le_add le_rfl
      (add_le_add (mul_le_mul_of_nonneg_right (b false i).2 hd)
        (mul_le_mul_of_nonneg_right (sub_le_self _ (b true i).1) he)))

end Rati.Learning.Channel.TwoState

/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.TapeWords

/-!
# Trimming a conditional forecast without normalizing it separately

At a fixed public word the private prediction may have tiny mass.
Split the unnormalized slices, so no lower bound on the probability
of accepting a given forecast is needed.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Tape
open Real Set Rati.Learning

variable {E U Q X : Type} [Fintype E] [Fintype U] {κ : Law U} {μ : Law E}
    {n r : ℕ} {x : Fin n → U → E} {q : Fin n → U → Q} {η R A : ℝ}
    {a : (Fin n → U) → ℝ}

open Classical in
def piece (κ : Law U) (q : U → Q) (a : U → ℝ) (u v : U) :=
  if q v = q u then κ.p v * a v / κ.mass q (q u) else 0

section
variable (κ : Law U) (q : U → Q) (a : U → ℝ)

theorem piece_mean (v : U) : κ.p.expect (fun u => piece κ q a u v) = κ.p v * a v := by
  classical
  have t (u) : κ.p u * piece κ q a u v =
      (if q u = q v then κ.p u else 0) * (κ.p v * a v / κ.mass q (q v)) := by
    by_cases e : q u = q v
    · simp [piece,e]
    simp [piece,e,Ne.symm e]
  simp only [ProbDist.expect,t,← Finset.sum_mul]
  exact mul_div_cancel₀ _ (κ.mass_pos q v).ne'

theorem piece_nonneg (h : ∀ u, 0 ≤ a u) (u v : U) : 0 ≤ piece κ q a u v := by
  unfold piece
  split
  · exact div_nonneg (mul_nonneg (κ.p.nonneg _) (h _)) (κ.mass_nonneg _ _)
  exact le_rfl

theorem piece_support {u v : U} (b : 0 < piece κ q a u v) : q v = q u ∧ 0 < a v := by
  unfold piece at b
  split at b
  · exact ⟨by assumption,pos_of_mul_pos_right
      ((div_pos_iff_of_pos_right (κ.mass_pos q u)).mp b) (κ.p.nonneg _)⟩
  exact (lt_irrefl _ b).elim

omit [Fintype E] in
theorem piece_cell [DecidableEq E] (x : U → E) {B : ℝ} (h : ∀ u, a u ≤ B) (u : U) (t : E) :
    ∑ v, piece κ q a u v * (if x v = t then 1 else 0) ≤
      B * κ.posterior x q (q u) t := by
  rw [posterior,Law.mass,Finset.sum_div,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro v _
  by_cases e : q v = q u
  · by_cases l : x v = t
    · simp only [piece,e,l,↓reduceIte,mul_one]
      rw [← mul_div_assoc,mul_comm B]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (h _) (κ.p.nonneg _))
        (κ.mass_nonneg _ _)
    simp [piece,e,l]
  simp [piece,e]

end

open Classical in
theorem piece_cap_of_bound {B : ℝ} (p₀ : 0 ≤ B) (m : ∀ v, a v ≤ B)
    (b : ∀ u, 0 < a u → (∑ i, score κ μ (x i) (q i) (u i)) ≤ A)
    (u : Fin n → U) (t : Fin n → E) :
    ∑ v, piece (κ.iid n) (applyWord q) a u v * (if applyWord x v = t then 1 else 0) ≤
      B * exp A * (μ.iid n).p t := by
  let p := piece (κ.iid n) (applyWord q) a u
  by_cases l : ∃ v, 0 < p v ∧ applyWord x v = t
  · obtain ⟨v,k,rfl⟩ := l
    obtain ⟨e,j⟩ := piece_support (κ.iid n) (applyWord q) a k
    refine (piece_cell (κ.iid n) (applyWord q) a (applyWord x)
      m u (applyWord x v)).trans ?_
    rw [← e,← exp_score,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (b v j)) p₀) ((μ.iid n).p.nonneg _)
  refine le_trans (Finset.sum_nonpos fun v _ => ?_)
    (mul_nonneg (mul_nonneg p₀ (exp_pos _).le) ((μ.iid n).p.nonneg _))
  by_cases e : applyWord x v = t
  · rw [ite_eq_left e,mul_one]
    exact le_of_not_gt fun h => l ⟨v,h,e⟩
  simp [e]

open Classical in
theorem piece_cap (m : Normalized (fun _ => κ) r η a)
    (b : ∀ u, 0 < a u → (∑ i, score κ μ (x i) (q i) (u i)) ≤ A)
    (u : Fin n → U) (t : Fin n → E) :
    ∑ v, piece (κ.iid n) (applyWord q) a u v * (if applyWord x v = t then 1 else 0) ≤
      2 * exp A * (μ.iid n).p t :=
  piece_cap_of_bound zero_le_two (fun v => (m.1 v).1.2) b u t

end Rati.Condensation.Law.Marginal.Tape

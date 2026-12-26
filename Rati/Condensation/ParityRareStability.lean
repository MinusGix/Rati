/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityFlagEntropy
import Rati.Condensation.ParityReduction

/-!
# A stability inequality for every cheap table

At high noise we bound the size of both flags using the singleton
budgets. The resulting converse includes a positive penalty for the
error of predicting the rare event from the two majority flags.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak
open Real Set
open Cells TwoReader Rati.Learning

namespace RareEvent
variable {n : Noise} {I J : Type} [Fintype I] [Fintype J] (E : RareEvent n I J)

theorem stability (weak : corr n ≤ 1 / 32) (small : E.mass ≤ 2 * information n)
    (a : E.singleton ≤ information n) (b : E.swap.singleton ≤ information n)
    (c : contribution E.retained ≤ information n) :
    information n - contribution E.retained + E.error / 20 ≤
      2 * information n * scale n * (1 + 64 * scale n) := by
  have h := E.gain_bound weak small
  have u := E.cap_width weak small a b
  have i := (info_pos n).le
  have e := E.error_nonneg
  have t := E.width_nonneg
  have g : information n - contribution E.retained + E.error / 16 ≤
      information n * (2 * E.width + 32 * E.width ^ 2) := by
    apply h.trans
    exact mul_le_mul_of_nonneg_left (by linarith only [E.size_le_width,
      show E.swap.size ≤ E.width from le_max_right _ _]) i
  have lo := mul_le_mul_of_nonneg_right (E.width_small weak small) t
  have w : E.width ≤ 4 / 3 * scale n := by
    have f := mul_le_mul_of_nonneg_right (info_small weak)
      (show 0 ≤ 2 * E.width + 32 * E.width ^ 2 by positivity)
    linarith only [g,f,lo,c,u,t]
  have sq := pow_le_pow_left₀ t w 2
  linarith only [g,mul_le_mul_of_nonneg_left u i,mul_le_mul_of_nonneg_left sq i,
    mul_le_mul_of_nonneg_right (info_small weak) e,e]

variable {S : Type} (n : Noise) (x : Axis I) (y : Axis J) (s : I × J → S) (z : S)

open Classical in
/-- The indicator that the label is different from z. -/
def away : RareEvent n I J :=
  ⟨x,y,fun w => if s w = z then 0 else 1, fun w => by split <;> simp⟩

theorem away_mass :
    (away n x y s z).mass = 1 - (Axis.table n x y).mass s z := by
  rw [mass, ProbDist.expect, ← (Axis.table n x y).p.sum_eq_one, Law.mass,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro w _
  by_cases h : s w = z <;> simp [away,h,P]

theorem away_retained :
    (away n x y s z).retained = piece (Axis.table n x y) s z := by
  funext w
  by_cases h : s w = z <;> simp [retained, away, piece, h, P]

theorem singleton_le :
    (away n x y s z).singleton ≤ (Axis.table n x y).given s Prod.fst := by
  classical
  let f := fun w => decide (s w ≠ z)
  let μ := Axis.table n x y
  let D := away n x y s z
  have le : μ.given f Prod.fst ≤ μ.given s Prod.fst := by
    rw [Law.given,Law.given]
    apply sub_le_sub_right
    apply μ.H_mono
    intro w v eq
    obtain ⟨l,r⟩ := Prod.mk.inj eq
    simp [f,l,r]
  apply le_trans _ le
  have r (i : I) : μ.mass (fun w => (f w,w.1)) (true,i) = μ.mass Prod.fst i * D.freq i := by
    rw [show μ.mass Prod.fst i = x.marginal.p i from Axis.fst n x y i,
      Law.mass, Fintype.sum_prod_type, Finset.sum_eq_single i]
    · rw [freq, ProbDist.expect, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : s (i,j) = z
      · simp [f,h,D,away]
      simp [f,h,D,away,cond_eq,μ, Axis.table_apply,ratio,mul_assoc]
    · exact fun j _ ne => by simp [ne]
    · simp
  rw [μ.given_binary f _ D.freq r]
  exact le_of_eq (Finset.sum_congr rfl fun i _ => by
    rw [show μ.mass Prod.fst i = x.marginal.p i from Axis.fst n x y i]; rfl)

theorem swap_singleton_le :
    (away n x y s z).swap.singleton ≤ (Axis.table n x y).given s Prod.snd := by
  refine (singleton_le n y x (s ∘ Prod.swap) z).trans_eq ?_
  exact ((Axis.swap n x y).given (s ∘ Prod.swap) Prod.fst).symm

/-- Keep the joint term separate so that its slack remains available
when the row information has been refined. -/
theorem retained_le_joint [Finite S] :
    let μ := Axis.table n x y
    contribution (away n x y s z).retained ≤
      information n + μ.given s Prod.fst + μ.given s Prod.snd - μ.H s := by
  dsimp only
  let := Fintype.ofFinite S
  let μ := Axis.table n x y
  have nonneg (a : S) : 0 ≤ contribution (piece μ s a) := by
    let D := away n x y s a
    rw [show piece μ s a = D.retained from (away_retained n x y s a).symm]
    have r (i) : 0 ≤ row D.retained i := Finset.sum_nonneg (fun _ _ => D.retained_nonneg _)
    have c (j) : 0 ≤ col D.retained j := Finset.sum_nonneg (fun _ _ => D.retained_nonneg _)
    simpa using forbidden D.retained D.retained_nonneg ∅ (by simp) _ _
      (∑ w, D.retained w) (fun i => ⟨r i,le_rfl⟩) (fun j => ⟨c j,le_rfl⟩) le_rfl
  rw [away_retained]
  have h := Finset.single_le_sum (f := fun a => contribution (piece μ s a))
    (fun a _ => nonneg a) (Finset.mem_univ z)
  exact h.trans_eq (Cells.joint s n x y)

theorem joint_le [Finite S] :
    contribution (away n x y s z).retained ≤ Axis.cost n x y s :=
  (retained_le_joint n x y s z).trans (le_max_right _ _)

/-- A table better than the constant has an overwhelmingly frequent
label. This statement is uniform in the report and message alphabets. -/
theorem frequent_of_info (le : 2 * information n ≤ binEntropy n.p)
    (cheap : Axis.cost n x y s < information n) :
    ∃ a, (away n x y s a).mass ≤ 2 * information n := by
  obtain ⟨U,V,_,_,μ,ν,f,h,mass,_⟩ := Axis.to_masks n x y s
  have lt := h.trans_lt cheap
  rw [objective, max_lt_iff, max_lt_iff] at lt
  obtain ⟨e,h⟩ := common_label_of_le (law n μ ν).push_id f le
    (by simp only [Function.comp_id]; linarith only [lt.1.1,lt.1.2])
  refine ⟨f e,?_⟩
  rw [away_mass, ← mass]
  linarith only [h, log_le_sub_one_of_pos ((law n μ ν).mass_pos f e)]

theorem frequent (weak : corr n ≤ 1 / 32) (cheap : Axis.cost n x y s < information n) :
    ∃ a, (away n x y s a).mass ≤ 2 * information n := by
  refine frequent_of_info n x y s ?_ cheap
  have h := info_small weak
  unfold information at *
  linarith [one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)]

theorem table_stability [Finite S] (weak : corr n ≤ 1 / 32)
    (cheap : Axis.cost n x y s < information n) :
    ∃ a, (away n x y s a).mass ≤ 2 * information n ∧
      information n - Axis.cost n x y s + (away n x y s a).error / 20 ≤
        2 * information n * scale n * (1 + 64 * scale n) := by
  obtain ⟨a,m⟩ := frequent n x y s weak cheap
  refine ⟨a,m,?_⟩
  have h := cheap
  rw [Axis.cost, max_lt_iff, max_lt_iff] at h
  have c := joint_le n x y s a
  exact (add_le_add_left (sub_le_sub_left c _) _).trans
    ((away n x y s a).stability weak m ((singleton_le n x y s a).trans h.1.1.le)
      ((swap_singleton_le n x y s a).trans h.1.2.le) (c.trans cheap.le))

end RareEvent
end Rati.Condensation.NoisyParity.Masks.Weak

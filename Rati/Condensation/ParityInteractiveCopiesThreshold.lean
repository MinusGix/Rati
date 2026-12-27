/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveCopiesSchedule
import Rati.Condensation.ParityInteractiveCopiesForecast

/-!
# The ratio that determines when a schedule helps
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive.Copies
open Real Set Priority Priority.Diagonal TwoReader

open Disclosure
namespace Uncertain

/-- The second reply reaches its maximum loss first, at row share α.
The first one saturates at β. Only the interval in between matters
for the ratio. -/
def capRatio (α β t d : ℝ) := min (t*α) d / min (t*β) d

theorem capRatio_eq {α β t d : ℝ} (x : 0 < t) (y : 0 < d) (p : 0 < α) (f : α ≤ β) :
    capRatio α β t d = max (α/β) (min (t*α/d) 1) := by
  have q := p.trans_le f
  have a := mul_le_mul_of_nonneg_left f x.le
  unfold capRatio
  rcases le_total d (t*α) with u|u
  · rw [min_eq_right u,min_eq_right (u.trans a),div_self y.ne',
      min_eq_right ((one_le_div y).mpr u),max_eq_right ((div_le_one q).mpr f)]
  rw [min_eq_left u,min_eq_left ((div_le_one y).mpr u)]
  rcases le_total d (t*β) with v|v
  · rw [min_eq_right v,max_eq_right ((div_le_div_iff₀ q y).mpr (by
      linarith only [mul_le_mul_of_nonneg_right v p.le]))]
  rw [min_eq_left v,mul_div_mul_left _ _ x.ne',max_eq_left]
  exact (div_le_div_iff₀ y q).mpr (by linarith only [mul_le_mul_of_nonneg_left v p.le])

def bothShare (q : ℝ) := (1-q)/(2-q)

theorem shares (n : Noise) :
    n.p < bothShare (rate n) ∧ bothShare (rate n) < 1/2 ∧
    1/2 < 1/(1+rate n) ∧ 1/(1+rate n) < 1 ∧
    1/2 < 1/(2-rate n) ∧ 1/(2-rate n) < 1 := by
  obtain ⟨a,b⟩ := rate_mem n
  have t : 0 < 2-rate n := by linarith only [b]
  unfold bothShare
  rw [lt_div_iff₀ t,div_lt_iff₀ t,lt_div_iff₀ (by positivity : 0 < 1+rate n),
    div_lt_one (by positivity : 0 < 1+rate n),lt_div_iff₀ t,div_lt_one t]
  exact ⟨by linarith only [rate_lt_corr n,mul_pos n.pos a],
    by linarith only [a],by linarith only [b],by linarith only [a],
    by linarith only [a],by linarith only [b]⟩

theorem threshold_eq (n : Noise) (t d : ℝ) :
    let q := rate n
    threshold n t d = if n.p ≤ heavy.limit.p then
      (1-q)/q^2 * capRatio (bothShare q) (1/(1+q)) t d
    else 1/(1-q) * capRatio (bothShare q) (1/(2-q)) t d := by
  let q := rate n
  obtain ⟨u,v⟩ := rate_mem n
  have r : 0 < 1-q := by unfold q; linarith only [v]
  have a : bothCap q t d = q^2 * min (t * bothShare q) d := by
    rw [mul_min_of_nonneg _ _ (sq_nonneg q),bothCap,rareLoss,bothShare]
    congr 1 <;> ring
  have b : heavyCap q t d = q^3 * min (t * (1/(1+q))) d := by
    rw [mul_min_of_nonneg _ _ (pow_nonneg (rate_mem n).1.le _),heavyCap,heavyLoss]
    congr 1 <;> ring
  have c : rareCap q t d = q^2 * (1-q) * min (t * (1/(2-q))) d := by
    rw [mul_min_of_nonneg _ _ (mul_nonneg (sq_nonneg q) r.le),rareCap,rareLoss]
    congr 1 <;> ring
  change 0 < q at u
  simp only [threshold,losses,capRatio,show rate n = q from rfl]
  split
  · rw [a,b,← mul_assoc,mul_div_mul_comm]
    congr 1
    field_simp
  rw [a,c,mul_div_mul_comm]
  congr 1
  field_simp

theorem capRatio_noisy {n : Noise} {β : ℝ} (h : 1 / 2 ≤ β) :
    capRatio (bothShare (rate n)) β (total 0) (disagreement n 0) = 1 := by
  have a := shares n
  have u := n.pos
  rw [capRatio,total,disagreement]
  rw [min_eq_right (by linarith only [a.1]),min_eq_right (by linarith only [a.1,a.2.1,h])]
  exact div_self (by linarith only [u])

theorem capRatio_all {n : Noise} {β : ℝ} (h : β ≤ 1) :
    capRatio (bothShare (rate n)) β (total 1) (disagreement n 1) = bothShare (rate n)/β := by
  have a := shares n
  norm_num [capRatio,total,disagreement,min_eq_left h,
    min_eq_left (show bothShare (rate n) ≤ 1 by linarith only [a.2.1])]

theorem threshold_noisy (n : Noise) :
    let q := rate n
    threshold n (total 0) (disagreement n 0) =
      if n.p ≤ heavy.limit.p then (1-q)/q^2 else 1/(1-q) := by
  obtain ⟨_,_,u,_,v,_⟩ := shares n
  rw [threshold_eq,capRatio_noisy u.le,capRatio_noisy v.le,mul_one,mul_one]

theorem threshold_all (n : Noise) :
    let q := rate n
    threshold n (total 1) (disagreement n 1) =
      if n.p ≤ heavy.limit.p then (1-q)^2*(1+q)/((2-q)*q^2) else 1 := by
  obtain ⟨_,_,_,u,_,v⟩ := shares n
  rw [threshold_eq,capRatio_all u.le,capRatio_all v.le,bothShare]
  obtain ⟨a,b⟩ := rate_mem n
  have x : 0 < 1-rate n := by linarith only [b]
  have y : 0 < 2-rate n := by linarith only [b]
  dsimp only
  split <;> field_simp

theorem late_two {n : Noise} {t d : ℝ} (x : 0 < t) (y : 0 < d) (h : heavy.limit.p < n.p) :
    threshold n t d < 2 := by
  obtain ⟨a,b,_,_,u,_⟩ := shares n
  have f := n.pos.trans a
  have g := b.trans u
  have k : 0 < 1-rate n := by linarith only [(rate_mem n).2]
  rw [threshold_eq,ite_eq_right h.not_ge,capRatio_eq x y f g.le]
  refine lt_of_le_of_lt (mul_le_of_le_one_right (by positivity)
    (max_le ((div_le_one (f.trans g)).mpr g.le) (min_le_right _ _))) ?_
  rw [div_lt_iff₀ k]
  linarith only [(rate_mem n).2]

end Uncertain

end Rati.Condensation.NoisyParity.Masks.Interactive.Copies

/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.TwoStateBounds
import Rati.Learning.RowErrors
import Rati.Learning.SilenceRisk

/-!
# A single binary guessing problem for each observation

At observation y, use the prior making the two states equally
likely after seeing y. The unnormalized version below just uses
the two entries of that column in reverse order.
-/

noncomputable section
namespace Rati.Learning.Channel.TwoState
open Set Rati.Math

variable {Y Z : Type*} [Fintype Y] [Fintype Z] (K : Channel Bool Y ℝ)
    (L : Channel Bool Z ℝ)

theorem gain_overlap (s : Bool → ℝ) :
    gain K (s true) (s false) = s true - overlap s K := by
  have h (y) : max (K false y * s true - K true y * s false) 0 =
      s true * K false y - min (s true * K false y) (s false * K true y) := by
    rw [mul_comm (K false y),mul_comm (K true y)]
    grind
  simp only [gain,h,Finset.sum_sub_distrib,← Finset.mul_sum,ProbDist.sum_eq_one,
    mul_one,overlap]

theorem gain_guess (s : Bool → ℝ) :
    K.optimum (guess s) = gain K (s true) (s false) + s false := by
  rw [gain_overlap,guess_value]
  ring

theorem gain_scale (c a b : ℝ) (p : 0 ≤ c) :
    gain K (c * a) (c * b) = c * gain K a b := by
  rw [gain,gain,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_max_of_nonneg _ _ p,mul_zero,mul_sub,mul_left_comm c,mul_left_comm c]

theorem gain_of_rows {e : Bool → ℝ} (h : K.SimulatesRows L e) (s : Bool → ℝ)
    (p : ∀ x, 0 ≤ s x) :
    gain L (s true) (s false) ≤ gain K (s true) (s false) +
      (s true * e false + s false * e true) := by
  have b (x a) : guess s x a ∈ Icc 0 (s (!x)) := by
    unfold guess
    split <;> simp [p]
  have g := h.optimum_le (w := fun x => s (!x)) b
  rw [gain_guess,gain_guess,Fintype.sum_bool] at g
  simp only [Bool.not_true,Bool.not_false] at g
  linarith only [g]

theorem rows_of_gain [Nonempty Z] {w : Bool → ℝ} (p : ∀ x, 0 ≤ w x)
    (h : ∀ a b, 0 ≤ a → 0 ≤ b →
      gain L a b ≤ gain K a b + (a * w false + b * w true)) : K.SimulatesRows L w := by
  apply (rows_iff p).mpr
  intro u v b
  rw [Fintype.sum_bool,add_comm (u true * _)]
  exact optimum_le K L (p _) (p _) h b

def cut (y : Y) := K true y / (K false y + K true y)

theorem cut_mem (y : Y) : cut K y ∈ Icc 0 1 :=
  ⟨div_nonneg ((K true).nonneg _) (add_nonneg ((K false).nonneg _) ((K true).nonneg _)),
   div_le_one_of_le₀ (le_add_of_nonneg_left ((K false).nonneg _))
     (add_nonneg ((K false).nonneg _) ((K true).nonneg _))⟩

def curve (t : ℝ) := gain K t (1 - t)

theorem curve_value (t : ℝ) :
    curve K t = ∑ y, max ((K false y + K true y) * (t - cut K y)) 0 := by
  refine Finset.sum_congr rfl fun y _ => ?_
  have s : (K false y + K true y) * cut K y = K true y := by
    rcases (add_nonneg ((K false).nonneg y) ((K true).nonneg y)).eq_or_lt with g|g
    · rw [← g,zero_mul]
      linarith only [g,(K false).nonneg y,(K true).nonneg y]
    exact mul_div_cancel₀ _ g.ne'
  rw [mul_sub (_ + _) t,s]
  congr 1
  ring

theorem curve_zero : curve K 0 = 0 := by
  simp [curve,gain,(K true).nonneg]

theorem curve_one : curve K 1 = 1 := by
  simp [curve,gain,(K false).nonneg,ProbDist.sum_eq_one]

variable {l t r : ℝ}

theorem curve_le (a : l ≤ t) (b : t ≤ r) :
    (r - l) * curve K t ≤ (r - t) * curve K l + (t - l) * curve K r := by
  simp only [curve_value,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro y _
  let m := K false y + K true y
  let u := cut K y
  rw [mul_max_of_nonneg _ _ (sub_nonneg.mpr (a.trans b)),mul_zero,max_le_iff]
  constructor
  · have left := mul_le_mul_of_nonneg_left (le_max_left (m * (l - u)) 0) (sub_nonneg.mpr b)
    have right := mul_le_mul_of_nonneg_left (le_max_left (m * (r - u)) 0) (sub_nonneg.mpr a)
    exact le_trans (by dsimp [m,u]; exact le_of_eq (by ring)) (add_le_add left right)
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr b) (le_max_right _ _))
    (mul_nonneg (sub_nonneg.mpr a) (le_max_right _ _))

theorem curve_eq (a : l ≤ t) (b : t ≤ r) (h : ∀ y, cut K y ≤ l ∨ r ≤ cut K y) :
    (r - l) * curve K t = (r - t) * curve K l + (t - l) * curve K r := by
  simp only [curve_value,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro y _
  have p := add_nonneg ((K false).nonneg y) ((K true).nonneg y)
  rcases h y with g|g
  · have m (x) (e : cut K y ≤ x) := max_eq_left (mul_nonneg p (sub_nonneg.mpr e))
    rw [m t (g.trans a),m l g,m r (g.trans (a.trans b))]
    ring
  have m (x) (e : x ≤ cut K y) := max_eq_right (mul_nonpos_of_nonneg_of_nonpos p
    (sub_nonpos.mpr e))
  rw [m t (b.trans g),m l ((a.trans b).trans g),m r g]
  ring

/-- Locate the two adjacent reference breakpoints, including
the trivial games at prior zero and one. -/
theorem bracket (a : t ∈ Icc 0 1) :
    ∃ l r, (l = 0 ∨ ∃ y, l = cut K y) ∧ (r = 1 ∨ ∃ y, r = cut K y) ∧
      l ≤ t ∧ t ≤ r ∧ ∀ y, cut K y ≤ l ∨ r ≤ cut K y := by
  classical
  let c := Finset.univ.image (cut K)
  let lo := insert 0 (c.filter fun x => x ≤ t)
  let hi := insert 1 (c.filter fun x => t ≤ x)
  obtain ⟨l,v,f⟩ := lo.exists_max_image _root_.id ⟨0,Finset.mem_insert_self _ _⟩
  obtain ⟨r,w,g⟩ := hi.exists_min_image _root_.id ⟨1,Finset.mem_insert_self _ _⟩
  simp only [lo,hi,c,Finset.mem_insert,Finset.mem_filter,Finset.mem_image,Finset.mem_univ,
    true_and] at v w
  refine ⟨l,r,v.imp_right (fun h => h.1.imp (fun _ e => e.symm)),
    w.imp_right (fun h => h.1.imp (fun _ e => e.symm)),?_,?_,?_⟩
  · exact v.elim (fun e => e.trans_le a.1) And.right
  · exact w.elim (fun e => a.2.trans_eq e.symm) And.right
  intro y
  have m : cut K y ∈ c := Finset.mem_image_of_mem _ (Finset.mem_univ y)
  rcases le_total (cut K y) t with k|k
  · exact Or.inl (f _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨m,k⟩)))
  exact Or.inr (g _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨m,k⟩)))

end Rati.Learning.Channel.TwoState

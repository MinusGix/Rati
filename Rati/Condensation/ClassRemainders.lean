/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ResidualCounts

/-!
# A uniformly bounded signed correction on the classes of long words

The correction has mean zero and the same residue as each class
size. On small classes it equals the size exactly. All other
classes have enough atoms to absorb it.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Arithmetic
open Finset Function Rati.Learning

open BitPoly
variable {E : Type} [Fintype E] {σ : Law E} {m n : ℕ} {g : ℤ}

def Remainders (σ : Law E) (g : ℤ) :=
  ∃ n : ℕ, 0 < n ∧ ∃ z : ℝ → ℤ,
    (∑ a ∈ univ.image (σ.iid n).p, a * (z a : ℝ)) = 0 ∧
    ∀ a, g ∣ ((cell (σ.iid n) a).card:ℤ) - z a ∧
      (z a = (cell (σ.iid n) a).card ∨
        (g+8) * (|z a|+1) ≤ ((cell (σ.iid n) a).card:ℤ))

private theorem small_remainder
    {c : (Fin m → E) → ℤ} (a : ∀ i, c (fun _ => i) = 1)
    {t : (Fin n → E) → ℤ}
    (b : ∀ y, (cell (σ.iid n) ((σ.iid n).p y)).card ≤ Fintype.card E → t y = 1)
    (z : ℝ) (l : 2 * (cell (σ.iid (m + n)) z).card < m + n) :
    countSum (σ.iid (m + n)) (joined c t) z = (cell (σ.iid (m + n)) z).card := by
  classical
  rw [← count_one]
  refine sum_congr rfl fun w h => ?_
  obtain ⟨⟨x,y⟩,rfl⟩ := (append E m n).surjective w
  have v := mem_cell.mp h
  rw [append_prob] at v
  have f (u) (k : u ∈ cell (σ.iid n) ((σ.iid n).p y)) :
      ∃ i, x = (fun _ => i) ∧ u = (fun _ => i) := by
    obtain ⟨i,e⟩ := small_cell_constant (w := append E m n (x,u))
      (mem_cell.mpr (by rw [append_prob,mem_cell.mp k,v])) l
    exact ⟨i,by rw [← append_first x u,e]; rfl,by rw [← append_last x u,e]; rfl⟩
  obtain ⟨i,e,_⟩ := f y (mem_cell.mpr rfl)
  have s : cell (σ.iid n) ((σ.iid n).p y) ⊆ univ.image (fun i : E => fun _ : Fin n => i) := by
    intro u k
    obtain ⟨j,_,p⟩ := f u k
    exact mem_image.mpr ⟨j,mem_univ _,p.symm⟩
  rw [joined,append_first,append_last,e,a,one_mul]
  exact b y ((card_le_card s).trans (card_image_le.trans_eq card_univ))

theorem remainders (p : 0 < g) {c : (Fin m → E) → ℤ}
    (u : (σ.iid m).p.expect (fun x => (c x : ℝ)) = 0)
    (e : ∀ i, c (fun _ => i) = 1) (d : ∀ x, g ∣ 1 - c x) : Remainders σ g := by
  let C := Fintype.card E
  let B := ∑ x, |c x| * (C + g)
  let n := 2 * ((g+8)*(B+1)).toNat + 1
  obtain ⟨t,k,o⟩ := tail_score (σ.iid n) C p
  let L := σ.iid (m + n)
  refine ⟨m + n,by unfold n; omega,countSum L (joined c t),?_,fun a => ⟨?_,?_⟩⟩
  · rw [weighted_counts]
    rw [← (σ.iid_append m n).mean,prod_expect]
    simp only [joined,append_first,append_last,Int.cast_mul,ProbDist.expect_const_mul,
      ProbDist.expect_mul_const,u,zero_mul]
  · have r : (fun _ : Fin (m + n) → E => (1:ℤ)) =
        joined (fun _ : Fin m → E => 1) (fun _ : Fin n → E => 1) := by
      funext w
      simp [joined]
    unfold L
    rw [← count_one,r,count_joined,count_joined,← sum_sub_distrib]
    apply dvd_sum
    intro x _
    rw [one_mul,count_one]
    exact (show g ∣ _ from by
      rw [← sub_add_sub_cancel _ (countSum (σ.iid n) t (a / (σ.iid m).p x)) _]
      exact dvd_add (o _).2 (by rw [← one_sub_mul]; exact dvd_mul_of_dvd_left (d x) _))
  rcases lt_or_ge (2*(cell L a).card) (m + n) with h|h
  · exact Or.inl (small_remainder e k a h)
  have r : |countSum L (joined c t) a| ≤ B := by
    unfold L
    rw [count_joined]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (o _).1 (abs_nonneg _)
  right
  refine (mul_le_mul_of_nonneg_left (add_le_add_left r 1) (show 0 ≤ g+8 by omega)).trans ?_
  unfold L at h
  unfold n at h ⊢
  omega

theorem Mixed.remainders (u : Mixed σ) {N : ℕ} (l : 0 < N)
    (h : (N : ℝ)⁻¹ ∈ sourceRing σ) : Remainders σ N := by
  obtain ⟨m,f,p,b⟩ := (score h).mul u.score_one
  refine Arithmetic.remainders (by exact_mod_cast l : (0:ℤ) < N)
    (c := fun x => 1 - N * f x) ?_ ?_ ?_
  · simp only [Int.cast_sub,Int.cast_one,Int.cast_mul,Int.cast_natCast,
      ProbDist.expect_sub,ProbDist.expect_const,ProbDist.expect_const_mul,p,mul_one,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr l.ne' : (N : ℝ) ≠ 0),sub_self]
  · exact fun i => by rw [b trivial i,mul_zero,sub_zero]
  intro x
  rw [sub_sub_cancel]
  exact dvd_mul_right _ _

end Rati.Condensation.Law.Marginal.Arithmetic

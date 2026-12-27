/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveTight
import Rati.Condensation.ParityInteractivePivot

/-!
# Following a majority label at every turn
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive
open Real Set Priority Local Parallel Dialogue TwoReader

variable {n : Noise} {I J S T : Type} [Fintype I] [Fintype J] [Finite S]
  {x : Axis I} {y : Axis J} {s : I × J → S} {u : I → Bool} {v : J → Bool}
  {q r : ℝ}

/-- The final transcript has to pay for any earlier cut, even when
other messages are interleaved. -/
theorem Reads.lower (m : Reads s u v) (n : Noise) (a : width x u ≤ 1) (b : width y v ≤ 1) :
    Priority.left n.p (width x u) (width y v) ≤ Axis.cost n x y s := by
  have h := layer_le n x y le_rfl le_rfl a b m m
  simp only [layer,sub_self,zero_mul,min_eq_right (width_nonneg y v),mul_zero,add_zero] at h
  linarith only [h,cost_fst n x y s]

theorem first_cheap (cheap : Counterexample n x y s)
    (h : width x u ≤ 1) (k : width y v ≤ 1) (m : Reads s u v) :
    Priority.left n.p (width x u) (width y v) ≤ Dialogue.value n :=
  (m.lower n h k).trans cheap.cheap

theorem layers_cheap {a : I → Bool} {b : J → Bool}
    (cheap : Counterexample n x y s)
    (i : u ≤ a) (j : v ≤ b) (h : width x a ≤ 1) (k : width y b ≤ 1)
    (m : Reads s u v) (l : Reads s a b) :
    layer n (width x a) (width y b) (width x u) (width y v) ≤ 2 * Dialogue.value n :=
  (layer_le n x y i j h k m l).trans
    (mul_le_mul_of_nonneg_left ((cost_fst n x y s).trans cheap.cheap) (by norm_num))

/-- If no label can continue the silent branch, all labels cost the
bit entropy in each row. A small old group pays an extra amount
which covers the discount due to the other side's previous exits. -/
theorem majority [Finite T] (p : Target n q r)
    (cheap : Counterexample n x y s)
    (a : width x u ≤ 1 / 3) (b : width y v ≤ 1 / 3)
    (l : Reads s u v) (f : I → T) (t : T)
    (size : 2 * x.marginal.mass f t = width x u)
    (read : Reads (s ∘ Prod.swap) v f) :
    ∃ z, 1 / 2 < x.marginal.mass f z := by
  by_contra! low
  let _ := Fintype.ofFinite T
  let k := fun i => (conditional n x i).H f
  have o (i : Bool) : binEntropy n.p ≤ k i := by
    unfold k
    rw [row_eq]
    exact row_floor n x f low i
  have c := small_bonus n x f low t (size.trans_le a)
  rw [size] at c
  have g := account n y x (s := s ∘ Prod.swap) (u := v) (a := v) le_rfl
    (by linarith only [b]) k (fun _ => 0) (fun i z => Law.H_mono _ (read i z))
    (fun i _ => Law.H_nonneg _ _) c o (γ := 0) (fun i => by simpa using o (!i))
  have d := (cost_fst n y x (s ∘ Prod.swap)).trans cheap.swap.cheap
  have small := first_cheap cheap (by linarith only [a]) (by linarith only [b]) l
  have e := p.close (width_nonneg x u) b small
  have w : binEntropy n.p < (1-width y v)*(3/2)*log 2 := by
    apply (binEntropy_lt_log_two.mpr (by linarith only [n.small])).trans_le
    have m : 1 ≤ (1-width y v)*(3/2) := by linarith only [b]
    exact le_mul_of_one_le_left (log_pos (by norm_num : (1 : ℝ) < 2)).le m
  have j := mul_le_mul_of_nonneg_right e (Diagonal.entropy_pos n).le
  have h := p.full
  rw [bit_reply] at h
  have z : width x u = 0 := by
    by_contra! k
    have i := mul_lt_mul_of_pos_left w (lt_of_le_of_ne (width_nonneg x u) k.symm)
    linarith only [g,d,i,j,h]
  have t : width y v = q := by
    apply le_antisymm (by linarith only [e,z])
    apply le_of_mul_le_mul_right _ (Diagonal.entropy_pos n)
    rw [z] at g
    linarith only [g,d,h]
  exact cheap.swap.exhausted p t z l read (.inl low)

/-- One surviving rectangle already accounts for this much
dependence, regardless of what the other branches reveal. -/
theorem final_bound (x : Axis I) (y : Axis J) (n : Noise)
    (h : width x u ≤ 1) (k : width y v ≤ 1)
    {z : S} (cell : ∀ w, s w = z ↔ u w.1 = false ∧ v w.2 = false) :
    joint n.p (width x u) (width y v) ≤ Axis.cost n x y s := by
  have eq {K : Type} (f : K → Bool) : hit f false = fun i => !f i := by
    funext i
    cases g : f i <;> simp [hit,g]
  have a := term_bound n x y u v s z (false,false)
    (fun w => by simp [cell w,send])
  simp only [term,eq,rate_compl] at a
  have m := rect_minimum n (rate_mem x u false).1 (rate_mem x u true).1 h
    (rate_mem y v false).1 (rate_mem y v true).1 k
  exact m.trans (a.trans (le_max_right _ _))

end Rati.Condensation.NoisyParity.Masks.Interactive

/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityBinaryFar

/-!
# The two nearly full marked lines
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Binary
open Real Set Weak Weak.FlagBound Rati.Learning

namespace Channel

variable {n : Noise} {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
    (T : Channel n I J S)

/-- The remaining candidates have exactly one nearly full marked line
per reader, both of width x. -/
structure Pair (x : ℝ) (i : I) (j : J) : Prop where
  size : x ∈ Icc (0.05 : ℝ) 0.08
  left : T.Single x i
  right : T.swap.Single x j
  row : T.line i T.z ≤ 0.06
  col : T.swap.line j T.z ≤ 0.06
  rare : T.mass ≤ 0.155

variable {T} {x c δ r k : ℝ} {i : I} {j : J}

theorem Pair.flip (p : T.Pair x i j) : T.swap.Pair x j i :=
  ⟨p.size,p.right,p.left,p.col,p.row,T.swap_mass.trans_le p.rare⟩

theorem Pair.pos (p : T.Pair x i j) : 0 < x := lt_of_lt_of_le (by norm_num) p.size.1

private theorem almost (w : T.Under n.target) (h : Span n)
    (hx : x ∈ Icc (0.05 : ℝ) 0.08)
    (l : T.Single x i) (s : T.swap.Single x j) : T.line i T.z ≤ 0.06 := by
  by_contra! high
  exact l.reject s (Cases.gap h) w (by norm_num at hx ⊢; exact hx) T.free (l.many high.le)
    T.swap.plain

theorem Under.pair (w : T.Under n.target) (h : Span n)
    (hx : x ∈ Ioc (0 : ℝ) 0.11) (l : T.Single x i) (s : T.swap.Single x j) : T.Pair x i j := by
  have mem : x ∈ Icc (0.05:ℝ) 0.08 := by
    refine ⟨(w.not_tiny h hx.1 l s).le,?_⟩
    by_contra! big
    exact w.no_far (at_gate h) (by norm_num [Far]; constructor <;> linarith [hx.2]) l s
  have a := almost w h mem l s
  have b := almost w.flip h mem s l
  refine ⟨mem,l,s,a,b,?_⟩
  by_contra! high
  exact l.reject s (Cases.nearMass h) w (by norm_num at mem ⊢; exact mem) T.free
    (l.holes a) (s.holes b) (crowded := fun _ => high.le)

/-- A full binary entropy charge, with any deficit paid from the
nonnegative joint remainder. -/
def Fund (T : Channel n I J S) (x δ c : ℝ) (i : I) :=
  x * δ * binEntropy c ≤ x * δ * entropy (T.line i) + T.room

theorem Pair.budget (p : T.Pair x i j) (e : T.Corner x r i j)
    (hc : c ∈ Icc (0 : ℝ) 0.1176) (fit : c ≤ x * r) (hd : 0 ≤ δ)
    (price : δ * binEntropy c ≤ k * c) (nn : 0 ≤ k) (le : k ≤ 1.386)
    (cap : (k + 0.6932) * r ≤ 2.51) :
    T.Fund x δ c i ∨ T.swap.Fund x δ c j := by
  have b := price.trans (mul_le_mul_of_nonneg_left fit nn)
  have a := mul_le_mul_of_nonneg_left cap p.pos.le
  have m : 5.02 * T.mass ≤ (1-c)*(1-c) := by
    have lo : (0.8824:ℝ) ≤ 1-c := by linarith only [hc.2]
    linarith only [p.rare,mul_self_le_mul_self (by norm_num) lo]
  rw [Fund,Fund,swap_room]
  exact e.bill ⟨hc.1,by linarith only [hc.2]⟩ fit hd
    (b.trans (mul_le_mul_of_nonneg_right le (hc.1.trans fit)))
    (by norm_num) m (by linarith only [a,b]) p.left.quiet p.right.quiet

theorem Pair.paid (p : T.Pair x i j) (h : T.Fund x δ c i) {limit q : ℚ}
    (price : (q : ℝ) ≤ binEntropy c) (cap : (limit : ℝ) ≤ δ) :
    T.Pays ⟨0,0.06,0,q,0,limit⟩ (T.room / x) := by
  intro a ha
  rw [(p.left.only a).mp ha]
  refine ⟨((p.left.holes p.row) i p.left.active).1,?_⟩
  intro u hu
  have l : u ≤ δ := hu.2.trans cap
  have le : u * binEntropy c ≤ u * entropy (T.line i) + T.room / x := by
    rcases le_total (binEntropy c) (entropy (T.line i)) with cheap|full
    · exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left cheap hu.1)
        (div_nonneg T.room_nn p.pos.le)
    apply le_of_mul_le_mul_left _ p.pos
    rw [mul_add,mul_div_cancel₀ _ p.pos.ne']
    unfold Fund at h
    linarith only [h,mul_nonneg p.pos.le (mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr full))]
  simpa using (mul_le_mul_of_nonneg_left price hu.1).trans le

theorem Pair.reject (p : T.Pair x i j) (w : T.Under n.target) (h : Span n)
    {u v q limit : ℚ} {mode : Meeting}
    (bad : Excludes
      ⟨⟨0, 0.06, 1, 0, 0, 5⟩, ⟨0, 0.06, 0, q, 0, limit⟩, false, false, mode, false⟩ u v)
    (hx : x ∈ Icc (u : ℝ) v)
    (f : T.Fits mode) (f' : T.swap.Fits mode)
    (price : (q : ℝ) ≤ binEntropy c) (cap : (limit : ℝ) ≤ δ)
    (fund : T.Fund x δ c i ∨ T.swap.Fund x δ c j) : False := by
  rcases fund with a|b
  · exact p.right.reject p.left (bad h) w.flip hx f' (p.right.holes p.col)
      (p.paid a price cap) (by rw [mul_zero,zero_add,mul_div_cancel₀ _ p.pos.ne',swap_room])
  exact p.left.reject p.right (bad h) w hx f (p.left.holes p.row)
    (p.flip.paid b price cap) (by rw [mul_zero,zero_add,mul_div_cancel₀ _ p.pos.ne',swap_room])

end Channel

end Rati.Condensation.NoisyParity.Masks.Binary

/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.TwoStatePrior

/-!
# Three actions suffice even with restricted priors

Pay for either correct guess, with a third action for intermediate
likelihoods. Its two rewards are chosen so the optimal value is the
sum of two binary guessing values.
-/

noncomputable section
namespace Rati.Learning.Channel.TwoState
open Set Rati.Math

variable {Y Z : Type*} [Fintype Y] [Fintype Z] (K : Channel Bool Y ℝ)
    (L : Channel Bool Z ℝ) {a b r t : ℝ}

/-- Guess false, guess true, or take a third action that
guesses true for the first bet and false for the second. -/
def three (a b r t : ℝ) (x : Bool) : Option Bool → ℝ
  | some false => if x then 0 else a * r + b * t
  | some true => if x then a * (1 - r) + b * (1 - t) else 0
  | none => if x then a * (1 - r) else b * t

theorem three_bounds {w : Bool → ℝ} (p : 0 ≤ a) (q : 0 ≤ b) (u : r ∈ Icc 0 1)
    (v : t ∈ Icc 0 1) (f : a * r + b * t = w false)
    (g : a * (1 - r) + b * (1 - t) = w true) (x : Bool) (d : Option Bool) :
    three a b r t x d ∈ Icc 0 (w x) := by
  have l := mul_nonneg p u.1
  have h := mul_nonneg q v.1
  have m := mul_nonneg p (sub_nonneg.mpr u.2)
  have n := mul_nonneg q (sub_nonneg.mpr v.2)
  rcases d with _|(_|_) <;> cases x <;>
    simp only [three,mem_Icc,Bool.false_eq_true,ite_false,ite_true] <;>
    constructor <;> linarith only [l,h,m,n,f,g]

private theorem reward (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (e : r ≤ t) :
    (finMax fun d => q * three a b r t true d + p * three a b r t false d) =
      q * (a * (1 - r) + b * (1 - t)) +
        a * max (p * r - q * (1 - r)) 0 + b * max (p * t - q * (1 - t)) 0 := by
  let c := p * r - q * (1 - r)
  let f := p * t - q * (1 - t)
  let s := fun d => q * three a b r t true d + p * three a b r t false d
  let z := q * (a * (1 - r) + b * (1 - t))
  have l : s (some false) = z + a * c + b * f := by simp [s,three,z,c,f]; ring
  have h : s (some true) = z := by simp [s,three,z]
  have m : s none = z + b * f := by simp [s,three,z,f]; ring
  have o : c ≤ f := by
    unfold c f
    linarith only [mul_le_mul_of_nonneg_left e (add_nonneg hp hq)]
  change finMax s = z + a * max c 0 + b * max f 0
  rw [mul_max_of_nonneg _ _ ha,mul_max_of_nonneg _ _ hb,mul_zero,mul_zero]
  apply le_antisymm
  · refine finMax_le_iff.mpr ?_
    rintro (_|(_|_)) <;> simp only [l,h,m] <;> grind
  rcases le_total 0 c with x|x
  · rw [max_eq_left (mul_nonneg ha x),max_eq_left (mul_nonneg hb (x.trans o)),← l]
    exact le_finMax s _
  rw [max_eq_right (mul_nonpos_of_nonneg_of_nonpos ha x),add_zero]
  rcases le_total 0 f with y|y
  · rw [max_eq_left (mul_nonneg hb y),← m]
    exact le_finMax s _
  rw [max_eq_right (mul_nonpos_of_nonneg_of_nonpos hb y),add_zero,← h]
  exact le_finMax s _

theorem three_value (ha : 0 ≤ a) (hb : 0 ≤ b) (e : r ≤ t) :
    K.optimum (three a b r t) =
      (a * (1 - r) + b * (1 - t)) + a * curve K r + b * curve K t := by
  rw [optimum_sum]
  simp only [Fintype.sum_bool,reward _ _ ((K false).nonneg _) ((K true).nonneg _) ha hb e,
    curve,gain,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,ProbDist.sum_eq_one,
    one_mul]

theorem three_gap (ha : 0 ≤ a) (hb : 0 ≤ b) (e : r ≤ t) :
    L.optimum (three a b r t) - K.optimum (three a b r t) =
      a * gap K L r + b * gap K L t := by
  rw [three_value K ha hb e,three_value L ha hb e,gap,gap]
  ring

variable [Nonempty Z] {W : Set (Bool → ℝ)} {ε : ℝ}

/-- Simultaneous comparison over any convex family, using just
three actions. The priors may include point masses. -/
theorem three_iff (c : Convex ℝ W) (p : ∀ w ∈ W, ∀ x, 0 ≤ w x) :
    K.SimulatesOn L W ε ↔ ∀ u ∈ tests (A := Option Bool) W,
      L.optimum u ≤ K.optimum u + ε := by
  classical
  refine ⟨fun h u g => finMax_le_iff.mpr fun d => ?_,fun h => ?_⟩
  · obtain ⟨f,r⟩ := h.transfer g d
    exact r.trans (add_le_add_left (le_finMax (K.payoff u) f) _)
  apply (family_iff K L c p).mpr
  intro w m i j r a b g f s t
  have q := h (three a b (knot K i) (knot K j))
    ⟨w,m,three_bounds g f (knot_mem K i) (knot_mem K j) s t⟩
  exact (three_gap K L g f r).symm.trans_le (sub_le_iff_le_add'.mpr q)

/-- For a compact family the worst permitted decision problem
really can be taken to have just three actions. -/
theorem sharp_three {Y Z : Type} [Fintype Y] [Fintype Z] [Nonempty Z]
    (K : Channel Bool Y ℝ) (L : Channel Bool Z ℝ)
    (c : Convex ℝ W) (p : ∀ w ∈ W, ∀ x, 0 ≤ w x) (k : IsCompact W) (n : W.Nonempty) :
    ∃ u ∈ tests (A := Option Bool) W,
      IsLeast {ε | K.SimulatesOn L W ε} (L.optimum u - K.optimum u) ∧
      IsGreatest (K.gainsOn L W) (L.optimum u - K.optimum u) := by
  obtain ⟨w,b⟩ := n
  have ne : (tests (A := Option Bool) W).Nonempty :=
    ⟨fun _ _ => 0,w,b,fun x _ => ⟨le_rfl,p _ b x⟩⟩
  obtain ⟨u,a,h⟩ := (compact_tests (A := Option Bool) p k).exists_isMaxOn ne
    ((continuous_optimum L).sub (continuous_optimum K)).continuousOn
  have r : K.SimulatesOn L W (L.optimum u - K.optimum u) :=
    (three_iff K L c p).mpr fun v g => sub_le_iff_le_add'.mp (h g)
  have s : L.optimum u - K.optimum u ∈ K.gainsOn L W := by
    obtain ⟨v,g,t⟩ := a
    exact mem_iUnion₂.mpr ⟨v,g,mem_gains K L t⟩
  exact ⟨u,a,⟨r,fun _ e => SimulatesOn.bound e s⟩,s,r.bound⟩

end Rati.Learning.Channel.TwoState

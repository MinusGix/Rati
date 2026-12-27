/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.FractionGap

/-!
# A fixed positive fraction at the unrestricted limiting price

A nonconstant common part can supply extra label randomness at
exponentially small total cost. For a constant common part the label
itself must be constant. This criterion also covers arbitrary finite
independent private masks.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Function Marginal
variable {E F G X S D Y : Type} [Fintype E] [Fintype F] [Fintype G] [Fintype D]
    {μ : Law E} {ν : Law F} {ρ : Law G} {p : G → E} {t : G → D}
    {n r : ℕ} {z : F → Fin n → E} {x : Bool → E → X}
    {s : F → S} {K : Channel E D ℝ} {y : Bool → F → Y} {v : ℝ}
open Filter
variable {τ : ℝ}

theorem fraction_inside (a : 0 < τ) (b : τ ≤ 1) :
    ∀ᶠ n : ℕ in atTop, ∃ r : ℕ, 2 ≤ r ∧ r ≤ n ∧ n * (τ/2) ≤ r ∧ (r:ℝ) ≤ τ * n := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (4/τ))] with n h
  have c : 4 ≤ τ * n := (div_le_iff₀' a).mp h
  let r := ⌊τ * n⌋₊
  have l : τ * n < r + 1 := Nat.lt_floor_add_one _
  have u : (r:ℝ) ≤ τ * n := Nat.floor_le (by positivity)
  have t : (r:ℝ) ≤ n := u.trans (mul_le_of_le_one_left (by positivity) b)
  refine ⟨r,?_,by exact_mod_cast t,by linarith only [c,l],u⟩
  exact_mod_cast (show (2:ℝ) ≤ r by linarith only [c,l])

theorem fraction_upper
    (a : directPrice μ x K = 0 ∧ (info μ x = 0 → entropy (K.marginal μ.p) = 0)) :
    ∃ δ c A : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 < c ∧ 0 < A ∧
      ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, (r:ℝ) ≤ δ * n →
        ExactCode μ x K n r (A * exp (-(c * n)) / n) := by
  obtain ⟨h,g⟩ := direct_zero_iff.mp a.1
  rcases (nonneg_info μ x).eq_or_lt with z|z
  · obtain ⟨G,_,ρ,p,t,u,rfl⟩ := μ.realize_channel K
    have k := a.2 z.symm
    rw [label_entropy] at k
    have o := a.1
    rw [direct_observe,price,sub_eq_zero] at o
    refine ⟨1,1,1,zero_lt_one,le_rfl,zero_lt_one,zero_lt_one,
      Eventually.of_forall fun n r _ => (exact_product x u t n r).mono ?_ le_rfl⟩
    exact (o.trans_le ((ρ.given_le_H _ _).trans_eq k)).trans (by positivity)
  obtain ⟨δ,c,C,l,b,i,f,e⟩ := fact_rate x (z.trans_eq (perfect_information h)) g
  have t := b.trans (by norm_num : (1:ℝ)/2 ≤ 1)
  refine ⟨δ/2,c*(δ/2),C,half_pos l,(half_le_self l.le).trans t,by positivity,f,?_⟩
  filter_upwards [fraction_inside l t] with n q
  obtain ⟨k,k₁,_,k₂,k₃⟩ := q
  intro r m
  have y : r ≤ k := by exact_mod_cast m.trans (by rwa [mul_comm] : δ / 2 * n ≤ k)
  have w := e k₁ k₃
  rw [perfect_common h,zero_add] at w
  refine w.mono (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (neg_le_neg ?_)) f.le) (by positivity)) y
  rw [mul_assoc,mul_comm (δ/2)]
  exact mul_le_mul_of_nonneg_left k₂ i.le

/-- The fraction is chosen once, before any price tolerance. -/
def FixedFraction (codes : ℕ → ℕ → ℝ → Prop) (v : ℝ) :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    ∀ r : ℕ, (r:ℝ) ≤ δ * n → codes n r (v+ε)

theorem refined_fraction_iff {A B : ℕ → Type} [∀ n, Fintype (A n)] {ρ : ∀ n, Law (A n)}
    {p : ∀ n, A n → Fin n → E} {w : ∀ n, (ρ n).Push (μ.iid n) (p n)}
    {u : ∀ n, Bool → A n → B n}
    (reads : ∀ n i, FactorsThrough (words n x i ∘ p n) (u n i))
    (same : ∀ n, info (ρ n) (u n) ≤ info (μ.iid n) (words n x)) :
    FixedFraction (fun n => ExactCodeOn (w n) (u n) K) (singleRate μ x) ↔
      directPrice μ x K = 0 ∧ (info μ x = 0 → entropy (K.marginal μ.p) = 0) := by
  constructor
  · rintro ⟨δ,d,f⟩
    by_contra no
    have h := lt_min d zero_lt_one
    obtain ⟨c,b,q⟩ := fraction_gap (half_pos h) no
    obtain ⟨n,⟨r,g,k,l,m⟩,a⟩ :=
      ((fraction_inside h (min_le_right _ _)).and (f _ (half_pos b))).exists
    have e := a r (m.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg n)))
    exact (half_lt_self b).not_ge (le_of_add_le_add_left (q g k l (reads n) (same n) e))
  intro a
  obtain ⟨δ,c,C,l,_,i,f,e⟩ := fraction_upper a
  refine ⟨δ,l,fun ε t => ?_⟩
  filter_upwards [e,tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (C/ε)),eventually_gt_atTop 0] with n k b m
  intro r j
  apply ExactCode.refine _ _ (reads n) (same n)
  have h := (div_le_iff₀' t).mp b
  refine (k r j).mono (le_add_of_nonneg_of_le (singleRate_nonneg μ x) ?_) le_rfl
  rw [div_le_iff₀ (Nat.cast_pos.mpr m)]
  exact (mul_le_of_le_one_right f.le (exp_le_one_iff.mpr
    (neg_nonpos.mpr (by positivity)))).trans h

theorem fraction_iff :
    FixedFraction (ExactCode μ x K) (singleRate μ x) ↔
      directPrice μ x K = 0 ∧ (info μ x = 0 → entropy (K.marginal μ.p) = 0) :=
  refined_fraction_iff (w := fun n => (μ.iid n).push_id) (u := fun n => words n x)
    (fun _ _ _ _ e => e) (fun _ => le_rfl)

theorem masked_fraction_iff {U V : ℕ → Type} [∀ n, Fintype (U n)] [∀ n, Fintype (V n)]
    (α : ∀ n, Law (U n)) (β : ∀ n, Law (V n)) :
    FixedFraction (fun n => ExactCodeOn ((μ.iid n).prod_fst ((α n).prod (β n)))
      (masked (words n x)) K) (singleRate μ x) ↔
      directPrice μ x K = 0 ∧ (info μ x = 0 → entropy (K.marginal μ.p) = 0) :=
  refined_fraction_iff (fun _ _ _ _ e => congrArg Prod.fst e)
    (fun _ => (info_masked _ _ _ _).le)

end Rati.Condensation.TwoReader.Experiment

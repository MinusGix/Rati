/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.CoordinateIteration

/-!
# Recovering a binary vector from noisy coordinate samples

Nature chooses a uniform vector of hidden bits. Each independent
observation gives the name of a random coordinate and one output of
a binary-input channel on that coordinate. A randomized decision
may use all observations jointly.

The product estimate covers simultaneous success, the success of
an individual bit and intermediate losses through the same inequality.
All bounds are for a fixed sample size and arbitrary sampling weights.
-/

noncomputable section
namespace Rati.Learning.Coordinate
open Real Set

variable {I Y : Type} [Fintype I] [DecidableEq I] [Fintype Y] (α : ProbDist I ℝ)
  (K : Channel Bool Y ℝ)
  {A : Type} [Fintype A] (N : ℕ) (M : Channel (Fin N → I × Y) A ℝ)

/-- Pay one on a correct decision and discount each error independently. -/
def credit (q : I → ℝ) (θ c : I → Bool) :=
  ∏ i, if c i = θ i then (1 : ℝ) else 1 - q i

omit [DecidableEq I] in
theorem credit_nonneg {q : I → ℝ} (hq : ∀ i, q i ≤ 1) (θ c : I → Bool) :
    0 ≤ credit q θ c :=
  Finset.prod_nonneg fun i _ => by split <;> linarith only [hq i]

private theorem fixed {q : I → ℝ} (hq : ∀ i, q i ∈ Icc (0 : ℝ) 1)
    {u : I → Bool → ℝ} (hu : ∀ i b, 0 ≤ u i b) (c : I → Bool) :
    ∑ θ, mass u θ * credit q θ c ≤ potential q u := by
  simp only [mass,credit,← Finset.prod_mul_distrib]
  let f (i : I) (b : Bool) := u i b * (if c i = b then (1 : ℝ) else 1 - q i)
  rw [← Fintype.prod_sum f]
  apply Finset.prod_le_prod₀
  · intro i _
    exact Finset.sum_nonneg fun b _ =>
      mul_nonneg (hu i b) (by split <;> linarith only [(hq i).2])
  intro i _
  have h := guess (hu i) (q i) (hq i).1 (c i)
  rw [Fintype.sum_bool]
  unfold f
  cases e : c i <;> rw [e] at h <;> simp only [Bool.not_true,Bool.not_false,
    Bool.true_eq_false,Bool.false_eq_true,ite_true,ite_false,mul_one] at * <;> linarith only [h]

/-- Expected payoff with a uniform hidden vector and any randomized decision. -/
def average (f : (I → Bool) → A → ℝ) :=
  ProbDist.uniform.expect fun θ =>
    ((sample α K).iid N θ).expect fun w => (M w).expect (f θ)

theorem average_mono {f g : (I → Bool) → A → ℝ}
    (h : ∀ θ a, f θ a ≤ g θ a) : average α K N M f ≤ average α K N M g :=
  ProbDist.expect_mono _ fun θ => ProbDist.expect_mono _ fun _ =>
    ProbDist.expect_mono _ (h θ)

theorem average_const (r : ℝ) : average α K N M (fun _ _ => r) = r := by
  simp [average]

theorem uniform_mass (θ : I → Bool) :
    (ProbDist.uniform (R := ℝ)) θ = mass (fun _ _ => 1/2) θ := by
  simp only [ProbDist.uniform_apply,Fintype.card_fun,Fintype.card_bool,Nat.cast_pow,
    Nat.cast_ofNat,mass,Finset.prod_const,Finset.card_univ,one_div,inv_pow]

/-- Finite-sample product bound for all coordinate discounts. -/
theorem product_bound (g : A → I → Bool) {q : I → ℝ}
    (hq : ∀ i, q i ∈ Icc (0 : ℝ) 1) :
    average α K N M (fun θ a => credit q θ (g a)) ≤
      ∏ i, (1 - q i * factor α K i ^ N / 4) := by
  let f := fun w θ => (M w).expect fun a => credit q θ (g a)
  have base (w) (u : I → Bool → ℝ) (hu : ∀ i b, 0 ≤ u i b) :
      ∑ θ, mass u θ * f w θ ≤ potential q u := by
    refine le_trans ?_ ((M w).expect_const (potential q u)).le
    unfold f ProbDist.expect
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro a _
    simp_rw [mul_left_comm (mass u _) (M w a),← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (fixed hq hu _) ((M w).nonneg a)
  have le := iterate α K hq (u := fun _ _ => 1/2) (fun _ _ => by norm_num) N f base
  refine le_trans ?_ (le.trans ?_)
  · unfold average
    simp only [ProbDist.expect,Finset.mul_sum,uniform_mass]
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro w _
    apply Finset.sum_le_sum
    intro θ _
    rw [← Finset.mul_sum,← Finset.mul_sum,← mul_assoc]
    exact le_rfl
  apply le_of_eq
  apply Finset.prod_congr rfl
  intro i _
  unfold value uncertainty
  ring

theorem average_sub (f g : (I → Bool) → A → ℝ) :
    average α K N M (fun θ a => f θ a - g θ a) =
      average α K N M f - average α K N M g := by
  simp only [average,ProbDist.expect_sub]

theorem average_scale (c : ℝ) (f : (I → Bool) → A → ℝ) :
    average α K N M (fun θ a => c * f θ a) = c * average α K N M f := by
  simp only [average,ProbDist.expect_const_mul]

theorem average_sum (f : I → (I → Bool) → A → ℝ) :
    average α K N M (fun θ a => ∑ i, f i θ a) = ∑ i, average α K N M (f i) := by
  have aux {X : Type} [Fintype X] (P : ProbDist X ℝ) (h : I → X → ℝ) :
      P.expect (fun x => ∑ i, h i x) = ∑ i, P.expect (h i) := by
    simp only [ProbDist.expect,Finset.mul_sum]
    rw [Finset.sum_comm]
  simp only [average,aux]

/-- Success on the entire vector under the uniform prior. -/
theorem simultaneous (g : A → I → Bool) :
    average α K N M (fun θ a => if g a = θ then 1 else 0) ≤
      ∏ i, (1 - factor α K i ^ N / 4) := by
  have h := product_bound α K N M g (q := fun _ => 1) (fun _ => by simp)
  simpa [credit,Finset.prod_ite_zero,funext_iff] using h

/-- Failure on just one coordinate under the same prior. -/
theorem single (g : A → I → Bool) (i : I) :
    factor α K i ^ N / 4 ≤ average α K N M (fun θ a => if g a i = θ i then 0 else 1) := by
  let q := fun j => if j = i then (1 : ℝ) else 0
  have h := product_bound α K N M g (q := q) (fun _ => by unfold q; split <;> simp)
  have eq : (fun θ a => credit q θ (g a)) =
      (fun θ a => 1 - if g a i = θ i then (0 : ℝ) else 1) := by
    funext θ a
    rw [credit,Finset.prod_eq_single i]
    · by_cases e : g a i = θ i <;> simp [q,e]
    · intro j _ ne
      simp [q,ne]
    simp
  rw [eq,average_sub α K N M,average_const,Finset.prod_eq_single i] at h
  · simp only [q,ite_true,one_mul] at h
    linarith only [h]
  · intro j _ ne
    simp [q,ne]
  simp

/-- Hamming loss with arbitrary nonnegative weights. -/
def loss (d : I → ℝ) (θ c : I → Bool) :=
  ∑ i, d i * if c i = θ i then (0 : ℝ) else 1

theorem weighted (g : A → I → Bool) {d : I → ℝ} (hd : ∀ i, 0 ≤ d i) :
    ∑ i, d i * (factor α K i ^ N / 4) ≤
      average α K N M (fun θ a => loss d θ (g a)) := by
  unfold loss
  rw [average_sum α K N M (fun i θ a => d i * if g a i = θ i then 0 else 1)]
  apply Finset.sum_le_sum
  intro i _
  rw [average_scale]
  exact mul_le_mul_of_nonneg_left (single α K N M g i) (hd i)

/-- Laplace transform bound. This also controls the probability of
getting close to the vector while allowing a few mistakes. -/
theorem transform (g : A → I → Bool) {d : I → ℝ} (hd : ∀ i, 0 ≤ d i) :
    average α K N M (fun θ a => exp (-loss d θ (g a))) ≤
      ∏ i, (1 - (1 - exp (-d i)) * factor α K i ^ N / 4) := by
  let q i := 1 - exp (-d i)
  have hq (i) : q i ∈ Icc (0 : ℝ) 1 := by
    constructor
    · exact sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (hd i)))
    exact sub_le_self 1 (exp_pos _).le
  refine le_trans ?_ (product_bound α K N M g hq)
  apply average_mono
  intro θ a
  rw [loss,← Finset.sum_neg_distrib,exp_sum]
  apply le_of_eq
  apply Finset.prod_congr rfl
  intro i _
  by_cases e : g a i = θ i <;> simp [e]

theorem average_half (f g : (I → Bool) → A → ℝ) :
    average α K N M (fun θ a => (f θ a + g θ a) / 2) =
      (average α K N M f + average α K N M g) / 2 := by
  have half {B : Type} [Fintype B] (p : ProbDist B ℝ) (x y : B → ℝ) :
      p.expect (fun b => (x b + y b) / 2) = (p.expect x + p.expect y) / 2 := by
    simp only [div_eq_mul_inv,ProbDist.expect_mul_const,ProbDist.expect_add]
  simp only [average,half]

end Rati.Learning.Coordinate

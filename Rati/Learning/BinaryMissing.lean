/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.BinaryWitness
import Rati.Learning.RareOverlap

/-!
# No reading can certify the rare bit

If every reading possible with the rare bit can also arise from
the other bit, the second moment of the likelihood ratio for a
pair of nearby populations grows at most quadratically in the
difference of their biases. Common null readings are harmless.
-/

noncomputable section
namespace Rati.Learning.SampleConversion.BinarySource
open Set Real Filter Topology CountSimulation Channel.MixtureBudget ProbDist
open Channel.BinaryMixture Rati.Math.Triangular

variable {A Θ : Type*} [Fintype A] (K : Channel Bool A ℝ) (U : Channel Θ Bool ℝ)
    {a b p q c d : ℝ} {m n : ℕ} {M N : ℕ → ℕ}

theorem ratio_cell (ha : 0 ≤ a) (hb : 0 ≤ b) (hz : a = 0 → b = 0)
    (hq : q ∈ Icc (0 : ℝ) (1 / 2)) (p : ℝ) :
    ((1-p)*a + p*b)^2 / ((1-q)*a+q*b) ≤
      2*((1-p)*a+p*b) - ((1-q)*a+q*b) + 2*(p-q)^2 * ((b-a)^2/a) := by
  rcases ha.eq_or_lt with he|he
  · simp [hz he.symm,← he]
  have hh : a ≤ 2 * ((1-q)*a + q*b) := by
    linarith only [mul_nonneg hq.1 hb, mul_le_mul_of_nonneg_right hq.2 ha]
  have hp : 0 < (1-q)*a+q*b := by linarith
  have hu := mul_le_mul_of_nonneg_right hh
    (mul_nonneg (sq_nonneg (p-q)) (sq_nonneg (b-a)))
  rw [div_le_iff₀ hp]
  field_simp
  linarith only [hu]

def coefficient (j : Bool) :=
  ∑ i, (K j i - K (!j) i)^2 / K (!j) i

theorem coefficient_nonneg (j : Bool) : 0 ≤ coefficient K j :=
  Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) ((K (!j)).nonneg i)

theorem mixture_at (j : Bool) (x : Θ) (i : A) :
    K.comp U x i = (1-U x j)*K (!j) i + U x j*K j i := by
  cases j <;> simp [Channel.comp_apply,complement,add_comm]

theorem likelihood (j : Bool) (hz : certified K j = 0)
    (x y : Θ) (hy : U y j ≤ 1 / 2) :
    (∀ i, K.comp U y i = 0 → K.comp U x i = 0) ∧
      Rare.secondMoment (K.comp U x) (K.comp U y) ≤
        1 + 2*(U x j-U y j)^2 * coefficient K j := by
  have h := (certified_zero K j).mp hz
  constructor
  · intro i hi
    rw [mixture_at K U j] at hi ⊢
    have hp : K (!j) i = 0 := by
      rcases ((K (!j)).nonneg i).eq_or_lt with hl|hl
      · exact hl.symm
      exact False.elim ((add_pos_of_pos_of_nonneg
        (mul_pos (by linarith only [hy] : 0 < 1-U y j) hl)
        (mul_nonneg ((U y).nonneg j) ((K j).nonneg i))).ne' hi)
    rw [hp,h i hp,mul_zero,mul_zero,add_zero]
  have he (i) :
      K.comp U x i ^ 2 / K.comp U y i ≤ 2 * K.comp U x i - K.comp U y i +
        2*(U x j-U y j)^2 * ((K j i-K (!j) i)^2/K (!j) i) := by
    rw [mixture_at K U j x i,mixture_at K U j y i]
    exact ratio_cell ((K (!j)).nonneg i) ((K j).nonneg i) (h i)
      ⟨(U y).nonneg j,hy⟩ _
  have hs := Finset.sum_le_sum (s:=Finset.univ) fun i _ => he i
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,
    sum_eq_one,sum_eq_one,show (2:ℝ)*1-1=1 by norm_num] at hs
  exact hs

theorem product_bound (P Q : ProbDist A ℝ) (hd : 0 ≤ d)
    (hm : (m : ℝ) ≤ c * (n : ℝ) ^ 2) (hc : 0 ≤ c)
    (hl : n * p = 1 / 4) (hu : n * q ∈ Icc (0 : ℝ) (1 / 4))
    (he : Rare.secondMoment P Q ≤ 1 + 2 * (p - q) ^ 2 * d) :
    Rare.secondMoment (P.iid m) (Q.iid m) ≤ exp (2*c*d) := by
  have ht : (n:ℝ)^2 * (p-q)^2 ≤ 1 := by
    rw [← mul_pow,mul_sub,hl]
    nlinarith only [hu.1,hu.2]
  have h1 : 0 ≤ Rare.secondMoment P Q :=
    Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (Q.nonneg _)
  have h2 : Rare.secondMoment P Q ≤ exp (2 * (p - q) ^ 2 * d) :=
    he.trans (by rw [add_comm]; exact add_one_le_exp _)
  rw [Rare.secondMoment_iid]
  refine (pow_le_pow_left₀ h1 h2 m).trans ?_
  rw [← exp_nat_mul,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right hm (mul_nonneg (sq_nonneg (p-q)) hd),
    mul_le_mul_of_nonneg_right ht (mul_nonneg hc hd)]

/-- The target event can be either bit. Its probability need only
cover a short open interval above zero. -/
theorem missing (j : Bool) (hz : certified K j = 0) (hd : 0 < d)
    (ha : ∀ t ∈ Ioo (0 : ℝ) d, ∃ x, U x j = t)
    (hn : Tendsto N atTop atTop) (h : Vanishing (K.comp U) U M N) :
    Superquadratic M N := by
  apply (superquadratic_iff hn).mpr
  intro c hc
  let r := 2*c*coefficient K j
  let ε := 1 / (256 * exp r)
  have hr : 0 ≤ r := mul_nonneg (by positivity) (coefficient_nonneg K j)
  have hep : 0 < ε := by unfold ε; positivity
  have heu : ε ≤ 1/4 := by
    unfold ε
    rw [div_le_iff₀ (by positivity : 0 < 256 * exp r)]
    linarith only [one_le_exp_iff.mpr hr]
  have ht : Tendsto (fun i => (N i:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hn
  filter_upwards [ht.eventually (eventually_gt_atTop (1/4/d)),h ε hep,
    ht.eventually (eventually_ge_atTop 1)] with i hi he h₁
  by_contra! hm
  have hpos : 0 < (N i:ℝ) := by linarith
  have hu : 1/4 / (N i:ℝ) < d :=
    (div_lt_iff₀ hpos).mpr (by rw [mul_comm]; exact (div_lt_iff₀ hd).mp hi)
  obtain ⟨x,hx⟩ := ha (1/4 / (N i:ℝ)) ⟨by positivity,hu⟩
  obtain ⟨y,hy⟩ := ha (ε / (N i:ℝ)) ⟨by positivity,
    (div_le_div_of_nonneg_right heu hpos.le).trans_lt hu⟩
  have hx' : N i * U x j = 1/4 := by rw [hx,mul_div_cancel₀ _ hpos.ne']
  have hy' : N i * U y j = ε := by rw [hy,mul_div_cancel₀ _ hpos.ne']
  have hh : U y j ≤ 1/2 := by
    rw [hy,div_le_iff₀ hpos]
    linarith only [heu,h₁]
  obtain ⟨hs,hu'⟩ := likelihood K U j hz x y hh
  exact Rare.moment_obstruction j x y hr hx' hy'.le hs
    (product_bound _ _ (coefficient_nonneg K j) hm hc hx' (by rw [hy']; exact ⟨hep.le,heu⟩) hu') he

end Rati.Learning.SampleConversion.BinarySource

/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.TagAverages
import Rati.Learning.BinaryStrength
import Rati.Learning.Payoff

/-!
# A bit with a public reliability tag

The tag distribution is fixed, independently of the bit.
Every finite decision problem has value equal to the average
of a continuous function of reliability. The chance of a
perfect tag, in contrast, counts an endpoint exactly.
-/

noncomputable section
namespace Rati.Learning.SampleConversion.BinarySource.Tags
open Set Real Filter Topology ProbDist Rati.Math

open BinaryLink

variable {T A : Type*} [Fintype T] [Fintype A] [Nonempty A]
  (P : ProbDist T ℝ) {u : T → ℝ} (hu : ∀ i, u i ∈ Icc (0 : ℝ) 1)

def chance (r : ℝ) (x b : Bool) := if b = x then (1+r)/2 else (1-r)/2

theorem chance_nonneg {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (x b : Bool) :
    0 ≤ chance r x b := by
  unfold chance
  split <;> linarith only [hr.1,hr.2]

def report (hu : ∀ i, u i ∈ Icc (0 : ℝ) 1) : Channel Bool (T × Bool) ℝ where
  kernel x := {
    prob z := P z.1 * chance (u z.1) x z.2
    nonneg z := mul_nonneg (P.nonneg _) (chance_nonneg (hu _) _ _)
    sum_eq_one := by
      rw [Fintype.sum_prod_type,← P.sum_eq_one]
      refine Finset.sum_congr rfl fun i _ => ?_
      cases x <;> simp [chance] <;> ring }

theorem fair (z : T × Bool) : reference (report P hu) z = P z.1 / 2 := by
  rcases z with ⟨i,b⟩
  cases b <;> simp [reference,report,chance] <;> ring

theorem strength_eq : strength (report P hu) = P.expect (fun i => u i ^ 2) := by
  rw [← half_strength,fraction_half,triangular,Fintype.sum_prod_type,Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he (b : Bool) :
      Rati.Math.Triangular.term (report P hu false (i,b)) (report P hu true (i,b)) =
        P i * u i ^ 2 := by
    simp only [report,Rati.Math.Triangular.term_scale]
    have h₁ : (1+u i)/2+(1-u i)/2 = 1 := by ring
    have h₂ : (1-u i)/2+(1+u i)/2 = 1 := by ring
    apply congrArg (fun z => P i * z)
    cases b <;> simp [Rati.Math.Triangular.term,chance,h₁,h₂] <;> ring
  rw [Fintype.sum_bool,he,he]
  ring

theorem certified_eq_endpoint : certified (report P hu) true = endpoint P u := by
  classical
  rw [certified,Fintype.sum_prod_type,endpoint,expect]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases (P.nonneg i).eq_or_lt with hp | hp
  · simp [report,← hp]
  have hn : P i * ((1 + u i) / 2) ≠ 0 :=
    (mul_pos hp (half_pos (by linarith only [(hu i).1]))).ne'
  by_cases he : u i = 1
  · norm_num [report,chance,he,hp.ne']
  have hh : P i * ((1 - u i) / 2) ≠ 0 :=
    (mul_pos hp (half_pos (sub_pos.mpr ((hu i).2.lt_of_ne he)))).ne'
  rw [Fintype.sum_bool]
  change (if P i*((1-u i)/2) = 0 then P i*((1+u i)/2) else 0) +
    (if P i*((1+u i)/2) = 0 then P i*((1-u i)/2) else 0) = _
  simp [hh,hn,he]

theorem strength_ge : endpoint P u ≤ strength (report P hu) := by
  rw [strength_eq,endpoint]
  refine P.expect_mono fun i => ?_
  split
  · rename_i he
    simp [he]
  exact sq_nonneg _

def value (g : Bool → A → ℝ) (r : ℝ) :=
  ∑ b, finMax fun a => ∑ x, chance r x b * g x a

theorem continuous_value (g : Bool → A → ℝ) : Continuous (value g) := by
  unfold value
  refine continuous_finsetSum _ fun b _ => ?_
  refine Continuous.finset_sup'_apply
    (f:=fun a r => ∑ x, chance r x b * g x a) Finset.univ_nonempty fun a _ => ?_
  refine continuous_finsetSum _ fun x _ => ?_
  unfold chance
  by_cases h : b = x <;> simp only [h,↓reduceIte] <;> fun_prop

theorem optimum (g : Bool → A → ℝ) :
    (report P hu).optimum g = P.expect (fun i => value g (u i)) := by
  rw [Channel.optimum_sum,Fintype.sum_prod_type,expect]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [value,Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← finMax_mul_nonneg (P.nonneg i)]
  simp only [report,Finset.mul_sum,mul_assoc]

theorem certify_cost {Θ : Type*} {U : Channel Θ Bool ℝ} (h : BiasRange U 0 (1 / 2))
    {M N : ℕ → ℕ} (hn : Tendsto N atTop atTop) {w : ℝ} (hw : 0 < w)
    (he : endpoint P u = w) :
    Vanishing ((report P hu).comp U) U M N ↔ AtLeast M N (1 / w) := by
  have hi : min (fraction (report P hu) 0) (fraction (report P hu) (1/2)) = w := by
    rw [half_strength, fraction_zero, certified_eq_endpoint, min_eq_left (strength_ge P hu), he]
  rw [h.sharp (hi.symm ▸ hw) hn,hi]

theorem uncertain_cost {Θ : Type*} {U : Channel Θ Bool ℝ} (h : BiasRange U 0 (1 / 2))
    {M N : ℕ → ℕ} (hn : Tendsto N atTop atTop)
    (hp : 0 < strength (report P hu)) (ht : ∀ i, u i < 1) :
    Vanishing ((report P hu).comp U) U M N ↔ Superquadratic M N := by
  have he : endpoint P u = 0 :=
    (P.expect_congr (f:=fun i => if u i = 1 then (1:ℝ) else 0)
      (g:=fun _ => 0) (fun i => ite_eq_right (ht i).ne)).trans (P.expect_const 0)
  have hd : report P hu false ≠ report P hu true := by
    intro e
    rw [← half_strength, fraction_half, e] at hp
    simp [triangular, Rati.Math.Triangular.term_self] at hp
  rw [survey_recovery _ h hn,certified_eq_endpoint,he,min_eq_left hp.le,
    ite_eq_right (lt_irrefl _),and_iff_right hd]

theorem accuracy {a : ℝ} (ha : ∀ i, a ≤ u i) :
    (report P hu).Simulates Channel.id ((1 - a) / 2) := by
  refine ⟨Channel.ofDet Prod.snd,fun x => ?_⟩
  rw [ClippedCoin.tv_bool,Channel.comp_apply,Fintype.sum_prod_type]
  have ht (x : Bool) :
      ∑ i, ∑ b : Bool, report P hu x (i,b) * Channel.ofDet Prod.snd (i,b) true =
        P.expect (fun i => chance (u i) x true) := by
    simp [report,expect]
  rw [ht,← P.expect_const (Channel.id (Θ:=Bool) (R:=ℝ) x true),← expect_sub]
  have hc (i) : |Channel.id (Θ:=Bool) (R:=ℝ) x true - chance (u i) x true| ≤ (1-a)/2 := by
    cases x <;> simp [Channel.id,chance,abs_le] <;>
      constructor <;> linarith only [(hu i).2,ha i]
  rw [expect]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hh := P.expect_mono (g:=fun _ => (1-a)/2) hc
  rw [expect_const,expect] at hh
  simpa only [abs_mul,abs_of_nonneg (P.nonneg _)] using hh

theorem distance {v : T → ℝ} (hv : ∀ i, v i ∈ Icc (0 : ℝ) 1) (x : Bool) :
    tvDist (report P hu x) (report P hv x) = (1/2) * P.expect (fun i => |u i - v i|) := by
  rw [tvDist,Fintype.sum_prod_type,expect]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have he (b : Bool) :
      |report P hu x (i,b) - report P hv x (i,b)| = P i * |u i-v i| / 2 := by
    change |P i * chance (u i) x b - P i * chance (v i) x b| = _
    rw [← mul_sub,abs_mul,abs_of_nonneg (P.nonneg _),mul_div_assoc]
    congr 1
    unfold chance
    by_cases e : b = x
    · rw [ite_eq_left e,ite_eq_left e,← sub_div,add_sub_add_left_eq_sub,abs_div]
      norm_num
    rw [ite_eq_right e,ite_eq_right e,← sub_div,sub_sub_sub_cancel_left,abs_div,abs_sub_comm]
    norm_num
  rw [Fintype.sum_bool,he,he]
  ring

end Rati.Learning.SampleConversion.BinarySource.Tags

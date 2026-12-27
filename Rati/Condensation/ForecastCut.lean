/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.BinaryPrediction
import Rati.Condensation.DivergenceRefinement
import Rati.Condensation.LocalIndependence

/-!
# Selecting predictable binary forecasts

Pick a threshold away from most probability mass. Perturbations
with small mean square then change the bit only rarely.
-/

noncomputable section
namespace Rati.Condensation.Law.Forecast
open Real Set Function Rati.Learning

variable {F E S T B : Type} [Fintype F] {ν : Law F} {ε η τ : ℝ} {n : ℕ}

/-- For any prescribed entropy tolerance there is a positive
error tolerance that works for every signal alphabet. -/
theorem tolerance (e : 0 < ε) : ∃ η : ℝ, 0 < η ∧ η ≤ 1/2 ∧ binEntropy η < ε := by
  have a := (isOpen_lt binEntropy_continuous continuous_const).mem_nhds
    (show (0:ℝ) ∈ {x | binEntropy x < ε} by simpa using e)
  obtain ⟨r,u,h⟩ := Metric.mem_nhds_iff.mp a
  have t : 0 < min (r/2) (1/2) := by positivity
  refine ⟨min (r/2) (1/2),t,min_le_right _ _,h ?_⟩
  change min (r/2) (1/2) ∈ Metric.ball (0:ℝ) r
  rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos t]
  exact (min_le_left _ _).trans_lt (half_lt_self u)

theorem select (I : Finset (Fin n)) (g : Finset (Fin n) → ℝ) (u : g ∅ = 0) (a : ℝ) :
    ∃ A ⊆ I, a * A.card ≤ g A ∧ ∀ i ∈ I, g (insert i A) - g A ≤ max a 0 := by
  classical
  let f := fun B => g B - a * B.card
  obtain ⟨A,m,d⟩ := Finset.exists_max_image I.powerset f ⟨∅,by simp⟩
  have l := Finset.mem_powerset.mp m
  have b := d ∅ (by simp)
  rw [show f ∅ = 0 by simp [f,u]] at b
  refine ⟨A,l,sub_nonneg.mp b,fun i e => ?_⟩
  by_cases h : i ∈ A
  · rw [Finset.insert_eq_of_mem h,sub_self]
    exact le_max_right _ _
  have w := d (insert i A) (Finset.mem_powerset.mpr (Finset.insert_subset e l))
  unfold f at w
  rw [Finset.card_insert_of_notMem h,Nat.cast_add,Nat.cast_one] at w
  exact le_max_of_le_left (by linarith only [w])

def near (d t x : ℝ) : ℝ := if |x - t| < d then 1 else 0

private theorem count {m : ℕ} {d : ℝ} (h : 0 < d) (x : ℝ) :
    ∑ i : Fin m, near d (2*d*i.val) x ≤ 1 := by
  have l {i j : Fin m} (a : |x - 2*d*i.val| < d) (b : |x - 2*d*j.val| < d) : i.val ≤ j.val := by
    by_contra! e
    have c : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast e
    linarith only [(abs_lt.mp a).1,(abs_lt.mp b).2,mul_le_mul_of_nonneg_left c h.le]
  by_cases u : ∃ i : Fin m, |x - 2*d*i.val| < d
  · obtain ⟨i,a⟩ := u
    rw [Finset.sum_eq_single i]
    · simp [near,a]
    · intro j _ ne
      have c : ¬ |x - 2*d*j.val| < d := fun b =>
        ne (Fin.ext (le_antisymm (l b a) (l a b)))
      simp [near,c]
    · simp
  push Not at u
  simp [near,fun i => not_lt.mpr (u i)]

theorem cut (e : 0 < ε) (b : 0 < η) :
    ∃ d : ℝ, 0 < d ∧ ∀ {F : Type} [Fintype F] (ν : Law F) (f : F → ℝ),
      ∃ t ∈ Icc (0 : ℝ) ε, ν.p.expect (near d t ∘ f) ≤ η := by
  obtain ⟨m,h⟩ := exists_nat_gt (1/η)
  have g : (0 : ℝ) < m := (one_div_pos.mpr b).trans h
  let d := ε / (2*m)
  have p : 0 < d := by unfold d; positivity
  refine ⟨d,p,fun {_ _} ν f => ?_⟩
  let a (i : Fin m) := ν.p.expect (near d (2*d*i.val) ∘ f)
  have k : ∑ i, a i ≤ 1 := by
    simp only [a,ProbDist.expect,comp_apply]
    rw [Finset.sum_comm,← ν.p.sum_eq_one]
    apply Finset.sum_le_sum
    intro v _
    rw [← Finset.mul_sum]
    exact mul_le_of_le_one_right (ν.p.nonneg _) (count p (f v))
  have l : ∃ i, a i ≤ η := by
    by_contra! c
    have t := Finset.sum_le_sum (s := Finset.univ) fun i _ => (c i).le
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at t
    exact ((div_lt_iff₀ b).mp h).not_ge (t.trans k)
  obtain ⟨i,y⟩ := l
  refine ⟨2*d*i.val,⟨by positivity,?_⟩,y⟩
  have u : (i.val : ℝ) ≤ m := by exact_mod_cast i.isLt.le
  refine (mul_le_mul_of_nonneg_left u (by positivity : 0 ≤ 2*d)).trans_eq ?_
  unfold d
  field_simp

def above (t x : ℝ) : Bool := decide (t ≤ x)

theorem mistake {d : ℝ} (p : 0 < d) (t x y : ℝ) :
    (if above t x = above t y then (0 : ℝ) else 1) ≤ near d t x + (d^2)⁻¹ * (2*(x-y)^2) := by
  have k : 0 ≤ (d^2)⁻¹ * (2*(x-y)^2) := by positivity
  by_cases g : |x - t| < d
  · rw [show near d t x = 1 by simp [near,g]]
    split <;> linarith
  · rw [show near d t x = 0 by simp [near,g]]
    split
    · simpa using k
    next h =>
      have u : d ≤ |x-y| := by
        apply (not_lt.mp g).trans
        by_cases a : t ≤ x
        · have b : y < t := lt_of_not_ge fun b => h (by simp [above,a,b])
          rw [abs_of_nonneg (sub_nonneg.mpr a)]
          exact le_trans (by linarith only [b] : x-t ≤ x-y) (le_abs_self _)
        have b : t ≤ y := not_not.mp fun b => h (by simp [above,a,b])
        rw [abs_of_nonpos (sub_nonpos.mpr (not_le.mp a).le)]
        exact le_trans (by linarith only [b] : -(x-t) ≤ -(x-y)) (neg_le_abs _)
      rw [zero_add,← div_eq_inv_mul,le_div_iff₀ (sq_pos_of_pos p)]
      have a : d^2 ≤ (x-y)^2 := sq_le_sq.mpr (by rwa [abs_of_pos p])
      linarith only [a,sq_nonneg (x-y)]

/-- Choose one binary question about the refined posterior.
Every coarser reader whose view includes the baseline can predict
this same bit, with uncertainty controlled by its information loss. -/
theorem question (e : 0 < ε) (u : 0 < τ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {F E S T : Type} [Fintype F] [Finite E] (ν : Law F)
      (z : F → E) (s : F → S) (t : F → T) (a : E),
      ∃ r ∈ Icc (0 : ℝ) ε,
      let b := fun v => above r (ν.posterior z t (t v) a - ν.posterior z s (s v) a)
      ∀ {B : Type} (f : F → B), FactorsThrough s f → FactorsThrough f t →
        ν.given b f ≤ τ + C * (ν.given z f - ν.given z t) := by
  obtain ⟨η,p,k,o⟩ := tolerance u
  obtain ⟨d,m,h⟩ := cut e (half_pos p)
  let C := log 2 / (η / 2) * (d^2)⁻¹
  have g : 0 < log 2 := log_pos (by norm_num)
  refine ⟨C,by unfold C; positivity,fun {F E S T} _ _ ν z s t a => ?_⟩
  let x := fun v => ν.posterior z t (t v) a - ν.posterior z s (s v) a
  obtain ⟨r,l,q⟩ := h ν x
  refine ⟨r,l,?_⟩
  intro b B f c j
  let y := fun v => ν.posterior z f (f v) a - ν.posterior z s (s v) a
  have w : FactorsThrough (above r ∘ y) f := by
    intro v v' eq
    simp only [comp_apply,y,eq,c eq]
  let D := ν.given z f - ν.given z t
  have nn : 0 ≤ D := sub_nonneg.mpr (ν.given_le _ j)
  by_cases low : ν.given b f < binEntropy η
  · exact (low.trans o).le.trans (le_add_of_nonneg_right
      (mul_nonneg (by unfold C; positivity) nn))
  let guess := extend f (above r ∘ y) (fun _ => false)
  have good (v) : guess (f v) = above r (y v) := w.extend_apply _ v
  have v : η ≤ ν.error b f guess := ν.binary_error_floor b f k (not_lt.mp low) _
  have a1 : ν.error b f guess ≤ η/2 + (d^2)⁻¹ * D := by
    refine le_trans ?_ (add_le_add q (mul_le_mul_of_nonneg_left
      (Relative.change_sq j ν z a) (by positivity)))
    rw [← ProbDist.expect_const_mul,← ProbDist.expect_add,error]
    refine ν.p.expect_mono fun v => ?_
    rw [good]
    have u := mistake m r (x v) (y v)
    rw [show x v - y v = ν.posterior z t (t v) a - ν.posterior z f (f v) a by
      unfold x y; ring] at u
    by_cases y' : above r (x v) = above r (y v) <;>
      simpa only [show b v = above r (x v) from rfl,y',ite_true,ite_false,comp_apply] using u
  have d1 : η/2 ≤ (d^2)⁻¹ * D := by linarith only [a1,v]
  have d2 := mul_le_mul_of_nonneg_left d1 (div_pos g (half_pos p)).le
  rw [div_mul_cancel₀ _ (half_pos p).ne',← mul_assoc] at d2
  exact ((ν.binary_prediction b f guess).trans binEntropy_le_log_two).trans
    (d2.trans (le_add_of_nonneg_left u.le))

end Rati.Condensation.Law.Forecast

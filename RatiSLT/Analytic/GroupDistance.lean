/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Math.CompactExtrema
import RatiSLT.Analytic.CovarianceBall

/-!
# The size of a simultaneous reference excursion

A rival can displace a group only by beating every member on the
same data. If G a is its centered log likelihood ratio against
member a, the largest simultaneous margin over the covariance
ellipsoid equals the distance from zero to the convex hull of G in
L². The minimizing mixture can be a nontrivial convex combination.
No invertibility or distinctness of the reference scores is needed.

This file proves the duality by projecting onto a finite simplex.
It also identifies the unique direction of contact at positive
distance and characterizes strictly exposed single-member contacts.
-/

noncomputable section

namespace Rati.SLT.Phase.Stream.LIL.Hull

open MeasureTheory ProbabilityTheory Filter Topology Real Set Function Rati.Math

variable {X A : Type*} [MeasurableSpace X] {q : Measure X} [IsProbabilityMeasure q]
  {f g h : X → ℝ}

omit [IsProbabilityMeasure q] in
theorem cross_eq_zero (hf : Score q f) : cross q f f = 0 ↔ f =ᵐ[q] 0 := by
  have he := integral_eq_zero_iff_of_nonneg_ae
    (ae_of_all q fun x => show 0 ≤ f x * f x from mul_self_nonneg _)
    (hf.second.integrable_mul hf.second)
  exact he.trans (by simp [EventuallyEq])

omit [IsProbabilityMeasure q] in
theorem cross_sub (hf : Score q f) (hg : Score q g) (hh : Score q h) :
    cross q (f-g) h = cross q f h - cross q g h := by
  simp only [cross, Pi.sub_apply, sub_mul]
  exact integral_sub (hf.second.integrable_mul hh.second) (hg.second.integrable_mul hh.second)

omit [IsProbabilityMeasure q] in
theorem cross_mul (q : Measure X) (f g : X → ℝ) (a : ℝ) :
    cross q f (fun x => a*g x) = a*cross q f g := by
  unfold cross
  simp_rw [mul_left_comm (f _) a]
  exact integral_const_mul ..

omit [IsProbabilityMeasure q] in
theorem cross_congr (hfg : f =ᵐ[q] g) (h : X → ℝ) : cross q f h = cross q g h :=
  integral_congr_ae (hfg.mul .rfl)

/-- Equality in the unit-ball support bound forces a unique direction
in L², even when coefficient vectors representing it are nonunique. -/
theorem contact (hf : Score q f) (hh : Score q h) (hv : cross q h h ≤ 1)
    {d : ℝ} (hd : 0 < d) (he : d ^ 2 = cross q f f) (ht : d ≤ cross q f h) :
    f =ᵐ[q] fun x => d*h x := by
  have hn := cross_nonneg q (fun x => f x + -d * h x)
  have hz : cross q (fun x => f x + -d * h x) (fun x => f x + -d * h x) = 0 := by
    apply hn.antisymm'
    rw [cross_combine hf hh, cross_comm q h f, ← he]
    nlinarith only [mul_le_mul_of_nonneg_left hv (sq_nonneg d),
      mul_le_mul_of_nonneg_left ht hd.le]
  filter_upwards [(cross_eq_zero (hf.combine hh _)).mp hz] with x hx
  simpa [neg_mul, ← sub_eq_add_neg, sub_eq_zero] using hx

variable [Fintype A] {G : A → X → ℝ} {u : Simplex A}

def square (q : Measure X) (G : A → X → ℝ) (u : A → ℝ) :=
  cross q (combination G u) (combination G u)

/-- Least standard deviation among convex combinations of the
centered log contrasts against all members of a group. -/
def width (q : Measure X) (G : A → X → ℝ) :=
  √(cMin (fun u : Simplex A => square q G u.1))

theorem nonneg (q : Measure X) (G : A → X → ℝ) : 0 ≤ width q G :=
  sqrt_nonneg _

variable (hG : ∀ a, Score q (G a))
include hG

theorem continuous_square : Continuous (square q G) := by
  have he : square q G = fun u => ∑ i, u i * gram q G u i :=
    funext (norm_gram hG)
  rw [he]
  have hc := (gram q G).continuous_of_finiteDimensional
  exact continuous_finsetSum _ fun i _ => (continuous_apply i).mul
    ((continuous_apply i).comp hc)

omit hG [IsProbabilityMeasure q] [MeasurableSpace X] in
theorem point [DecidableEq A] (G : A → X → ℝ) (a : A) :
    combination G (Pi.single a 1) = G a := by
  ext x
  simp [combination, Pi.single_apply]

theorem nearest [Nonempty A] : ∃ u : Simplex A,
    square q G u.1 = width q G ^ 2 ∧ ∀ v : Simplex A, square q G u.1 ≤ square q G v.1 := by
  have hc : Continuous (fun v : Simplex A => square q G v.1) :=
    (continuous_square hG).comp continuous_subtype_val
  obtain ⟨v,hv⟩ := cMin_exists hc
  refine ⟨v, ?_, fun w => hv.ge.trans (cMin_le hc w)⟩
  rw [width,hv]
  exact (sq_sqrt (cross_nonneg ..)).symm

omit hG [IsProbabilityMeasure q] [MeasurableSpace X] in
private theorem move [DecidableEq A] (G : A → X → ℝ) (u : A → ℝ) (a : A) (t : ℝ) :
    combination G ((1-t) • u + t • Pi.single a 1) =
      fun x => combination G u x + t * (G a x - combination G u x) := by
  ext x
  simp only [combination, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
    Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  simp [Pi.single_apply]
  ring

/-- Characterization of a nearest point by its normal inequality.
The derivative is obtained directly from the covariance polynomial. -/
theorem normal (hm : ∀ v : Simplex A, square q G u.1 ≤ square q G v.1)
    (a : A) : square q G u.1 ≤ cross q (G a) (combination G u.1) := by
  classical
  let g := combination G u.1
  have hg : Score q g := combination_score hG _
  have hf := (hG a).sub hg
  have he : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ 2 * cross q (G a - g) g +
      t * cross q (G a - g) (G a - g) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    let v : Simplex A := ⟨(1-t) • u.1 + t • Pi.single a 1, by
      refine ⟨fun i => add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2.le) (u.2.1 i))
        (mul_nonneg ht.1.le ?_), ?_⟩
      · rw [Pi.single_apply]; split <;> norm_num
      simp [Finset.sum_add_distrib, ← Finset.mul_sum, u.2.2, Pi.single_apply]⟩
    have hb := hm v
    change cross q g g ≤ cross q (combination G ((1-t) • u.1 + t • Pi.single a 1))
      (combination G ((1-t) • u.1 + t • Pi.single a 1)) at hb
    rw [move] at hb
    have ha := cross_combine hg hf t
    simp only [Pi.sub_apply] at ha
    dsimp only [g] at ha hb ⊢
    rw [ha] at hb
    apply nonneg_of_mul_nonneg_right _ ht.1
    linarith
  have ht : Tendsto (fun t : ℝ => 2 * cross q (G a - g) g +
      t * cross q (G a - g) (G a - g)) (𝓝[>] 0) (𝓝 (2 * cross q (G a - g) g)) := by
    have hl : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (hl.mul_const (cross q (G a - g) (G a - g))).const_add
      (2 * cross q (G a - g) g)
  have hn := ge_of_tendsto ht he
  rw [cross_sub (hG a) hg hg] at hn
  change cross q g g ≤ cross q (G a) g
  linarith


/-- A point mass gives the usual pairwise standard deviation. -/
theorem le_member (a : A) : width q G ≤ √(cross q (G a) (G a)) := by
  classical
  have hc : Continuous (fun v : Simplex A => square q G v.1) :=
    (continuous_square hG).comp continuous_subtype_val
  have hp : (pureStrat a).1 = Pi.single a (1 : ℝ) := by ext; simp [Pi.single_apply]
  refine sqrt_le_sqrt ((cMin_le hc (pureStrat a)).trans_eq ?_)
  rw [hp, square, point]

variable [Nonempty A]

theorem zero_iff : width q G = 0 ↔
    ∃ v : Simplex A, combination G v.1 =ᵐ[q] 0 := by
  obtain ⟨u,hu,hm⟩ := nearest hG
  constructor
  · intro hz
    exact ⟨u, (cross_eq_zero (combination_score hG _)).mp
      (by rw [hz, zero_pow (by decide : 2 ≠ 0)] at hu; exact hu)⟩
  rintro ⟨v,hv⟩
  have he : square q G v.1 = 0 := (cross_eq_zero (combination_score hG _)).mpr hv
  have hn := hm v
  rw [he,hu] at hn
  exact sq_eq_zero_iff.mp (hn.antisymm (sq_nonneg _))

/-- Every unit fluctuation direction is resisted by at least one
member at cost no greater than the distance to the hull. -/
theorem upper (hh : Score q h) (hv : cross q h h ≤ 1) :
    ∃ a, cross q (G a) h ≤ width q G := by
  obtain ⟨u,hu,_⟩ := nearest hG
  obtain ⟨a,_,ha⟩ := Finset.univ.exists_min_image (fun a => cross q (G a) h)
    Finset.univ_nonempty
  refine ⟨a, le_trans (b := cross q (combination G u.1) h) ?_ ?_⟩
  · rw [cross_combination hG hh]
    calc
      _ = ∑ i, u.1 i * cross q (G a) h := by rw [← Finset.sum_mul, u.2.2, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_left (ha i hi) (u.2.1 i)
  exact le_of_sq_le_sq ((cross_bound (combination_score hG u.1) hh hv).trans_eq hu)
    (nonneg q G)

/-- The residual from a closest mixture gives an attaining direction.
At width zero the direction may be zero. -/
theorem attain :
    ∃ h, Score q h ∧ cross q h h ≤ 1 ∧ ∀ a, width q G ≤ cross q (G a) h := by
  obtain ⟨u,hu,hm⟩ := nearest hG
  let d := width q G
  let g := combination G u.1
  have he : cross q g g = d^2 := hu
  refine ⟨_, (combination_score hG u.1).scale d⁻¹, ?_, ?_⟩
  · rw [cross_scale]
    change d⁻¹ ^ 2 * cross q g g ≤ 1
    rw [he, ← mul_pow]
    by_cases hd : d = 0
    · simp [hd]
    rw [inv_mul_cancel₀ hd, one_pow]
  intro a
  rw [cross_mul]
  by_cases hd : d = 0
  · change d ≤ d⁻¹ * _
    simp [hd]
  have hn := mul_le_mul_of_nonneg_left (normal hG hm a) (inv_nonneg.mpr (nonneg q G))
  refine le_trans (le_of_eq ?_) hn
  rw [hu, sq, inv_mul_cancel_left₀ hd]

/-- **Max-min duality.** The smallest standard deviation over the
simplex equals the largest common lower bound of the coordinates
of an excursion on the joint covariance ellipsoid. -/
theorem minimax : IsGreatest {d : ℝ | ∃ y ∈ ellipsoid q G, ∀ a, d ≤ y a} (width q G) := by
  constructor
  · obtain ⟨h,hh,hv,he⟩ := attain hG
    exact ⟨_, direction_mem hG hh hv, he⟩
  rintro d ⟨y,hy,he⟩
  obtain ⟨u,rfl,hv⟩ := (ellipsoid_iff hG).mp hy
  obtain ⟨a,ha⟩ := upper hG (combination_score hG u) hv
  exact (he a).trans ((gram_eq hG u a).le.trans ha)


omit hG [Nonempty A] [Fintype A] [IsProbabilityMeasure q] in
/-- The exposed member may be duplicated. Competing members with
different scores are strictly further along the same normal. -/
def Exposed (q : Measure X) (G : A → X → ℝ) (a : A) :=
  ∀ b, G b =ᵐ[q] G a ∨ cross q (G a) (G a) < cross q (G b) (G a)

omit [Nonempty A] in
theorem pure_iff (a : A) :
    width q G = √(cross q (G a) (G a)) ↔
      ∀ b, cross q (G a) (G a) ≤ cross q (G b) (G a) := by
  classical
  let _ : Nonempty A := ⟨a⟩
  have hp : combination G (pureStrat a).1 = G a := by
    ext x
    simp [combination]
  obtain ⟨u,hu,hm⟩ := nearest hG
  constructor
  · intro hw b
    rw [hw,sq_sqrt (cross_nonneg ..)] at hu
    have he : square q G (pureStrat a).1 = square q G u.1 := by
      rw [hu, square, hp]
    have h := normal hG (u := pureStrat a) (fun v => he.le.trans (hm v)) b
    rwa [square, hp] at h
  intro h
  refine le_antisymm (le_member hG a) ?_
  let d := √(cross q (G a) (G a))
  rcases (sqrt_nonneg (cross q (G a) (G a))).eq_or_lt with hd|hd
  · rw [← hd]; exact nonneg q G
  have hd' : 0 < d := hd
  have he : d ^ 2 = cross q (G a) (G a) := sq_sqrt (cross_nonneg ..)
  have hv : cross q (fun x => d⁻¹*G a x) (fun x => d⁻¹*G a x) ≤ 1 := by
    rw [cross_scale, ← he, ← mul_pow, inv_mul_cancel₀ hd'.ne', one_pow]
  obtain ⟨b,hb⟩ := upper hG ((hG a).scale _) hv
  rw [cross_mul] at hb
  have ht := mul_le_mul_of_nonneg_left (h b) (inv_nonneg.mpr hd'.le)
  rw [← he, sq, inv_mul_cancel_left₀ hd'.ne'] at ht
  exact ht.trans hb

omit [Nonempty A] in
theorem of_exposed {a : A} (ha : Exposed q G a) :
    width q G = √(cross q (G a) (G a)) := by
  apply (pure_iff hG a).mpr
  intro b
  rcases ha b with he|hl
  · rw [cross_congr he]
  exact hl.le

omit [Nonempty A] in
/-- In any direction attaining the critical width at an exposed
member, *all* other distinct members lose by strictly more. -/
theorem strict_contact {a : A} (ha : Exposed q G a)
    (hd : 0 < width q G) (hh : Score q h) (hv : cross q h h ≤ 1)
    (ht : width q G ≤ cross q (G a) h) (b : A) :
    G b =ᵐ[q] G a ∨ width q G < cross q (G b) h := by
  have he : width q G ^ 2 = cross q (G a) (G a) := by
    rw [of_exposed hG ha, sq_sqrt (cross_nonneg ..)]
  have hf := contact (hG a) hh hv hd he ht
  rcases ha b with hb|hb
  · exact .inl hb
  rw [← he, cross_comm q (G b), cross_congr hf, cross_comm, cross_mul, sq] at hb
  exact .inr (lt_of_mul_lt_mul_left hb hd.le)

/-- Normals on a single line admit an exposed member at every
positive width. This includes arbitrary ties and duplicate labels. -/
theorem exposed_on_line {s : A → ℝ} (h : ∀ a, G a =ᵐ[q] fun x => s a * f x)
    (hd : 0 < width q G) : ∃ a, Exposed q G a := by
  obtain ⟨g,hg,hv,hh⟩ := attain hG
  let r := cross q f g
  have hr (a : A) : width q G ≤ s a * r := by
    have ha := hh a
    rwa [cross_congr (h a), cross_comm, cross_mul, cross_comm] at ha
  obtain ⟨a,_,ha⟩ := Finset.univ.exists_min_image (fun a => s a * r) Finset.univ_nonempty
  have hf : 0 < cross q f f := by
    have hn := hd.trans_le (le_member hG a)
    rw [cross_congr (h a), cross_comm, cross_congr (h a), cross_scale, sqrt_pos] at hn
    exact pos_of_mul_pos_right hn (sq_nonneg _)
  refine ⟨a,fun b => ?_⟩
  by_cases he : s a = s b
  · exact .inl ((h b).trans (by simpa only [he] using (h a).symm))
  have ha' := hd.trans_le (hr a)
  have hne : r ≠ 0 := right_ne_zero_of_mul ha'.ne'
  have hl := (ha b (Finset.mem_univ b)).lt_of_ne (fun h => he (mul_right_cancel₀ hne h))
  have hs : s a * s a < s b * s a := by
    rcases mul_pos_iff.mp ha' with ⟨ha,hr⟩ | ⟨ha,hr⟩
    · exact mul_lt_mul_of_pos_right (lt_of_mul_lt_mul_right hl hr.le) ha
    exact mul_lt_mul_of_neg_right (lt_of_not_ge fun h => hl.not_ge
      (mul_le_mul_of_nonpos_right h hr.le)) ha
  right
  rw [cross_congr (h a), cross_comm, cross_congr (h a), cross_scale, sq,
    cross_congr (h b), cross_comm q _ (G a), cross_congr (h a), cross_mul,
    cross_comm q (fun x => s a * f x), cross_mul, ← mul_assoc]
  exact mul_lt_mul_of_pos_right hs hf


omit [Nonempty A] in
/-- On a line, group width is the distance of zero from the interval
of signed contrasts. In particular opposite directions can protect
the group even when no individual member is protected. -/
theorem width_on_line {s : A → ℝ} (hf : Score q f) (hn : cross q f f = 1)
    (h : ∀ a, G a =ᵐ[q] fun x => s a * f x) (a b : A)
    (ha : ∀ i, s a ≤ s i) (hb : ∀ i, s i ≤ s b) :
    width q G = max 0 (max (s a) (-s b)) := by
  let _ : Nonempty A := ⟨a⟩
  have he (i : A) (g : X → ℝ) : cross q (G i) g = s i * cross q f g := by
    rw [cross_congr (h i), cross_comm, cross_mul, cross_comm]
  apply le_antisymm
  · obtain ⟨g,hg,hv,hg'⟩ := attain hG
    have hd : |cross q f g| ≤ 1 := by
      rw [← sqrt_one, Real.le_sqrt (abs_nonneg _) zero_le_one, sq_abs]
      exact (cross_bound hf hg hv).trans_eq hn
    by_cases hp : 0 < width q G
    swap
    · exact (not_lt.mp hp).trans (le_max_left ..)
    rcases le_total 0 (cross q f g) with hpos|hneg
    · have ht := hg' a
      rw [he] at ht
      have hi := pos_of_mul_pos_left (hp.trans_le ht) hpos
      have hh := mul_le_mul_of_nonneg_left (abs_le.mp hd).2 hi.le
      rw [mul_one] at hh
      exact ((ht.trans hh).trans (le_max_left ..)).trans (le_max_right ..)
    have ht := hg' b
    rw [he, ← neg_mul_neg] at ht
    have hi := pos_of_mul_pos_left (hp.trans_le ht) (neg_nonneg.mpr hneg)
    have hh := mul_le_mul_of_nonneg_left (neg_le.mpr (abs_le.mp hd).1) hi.le
    rw [mul_one] at hh
    exact ((ht.trans hh).trans (le_max_right ..)).trans (le_max_right ..)
  refine max_le (nonneg _ _) (max_le ?_ ?_)
  · obtain ⟨i,hi⟩ := upper hG hf hn.le
    rw [he,hn,mul_one] at hi
    exact (ha i).trans hi
  obtain ⟨i,hi⟩ := upper hG (hf.scale (-1)) (by rw [cross_scale, hn]; norm_num)
  rw [he,cross_mul,hn,mul_one,mul_neg_one] at hi
  exact (neg_le_neg (hb i)).trans hi

end Rati.SLT.Phase.Stream.LIL.Hull

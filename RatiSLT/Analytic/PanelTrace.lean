/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.GaussianWindow
import RatiSLT.Analytic.GroupThreshold

/-!
# Conditional testing throughout a posterior reversal

Each report draws a new basin. Membership in a designated group
activates a signal, otherwise the reader sees a draw from a fixed
background. The reader knows the training path and neither sees the
basin nor the activation bit.

For two distinct signal laws let r be one if they differ on a
background zero and two otherwise. Adding log N / r to every outside
free energy transforms the testing problem for N independent reports
to the problem of tracking one group mass. Every limiting mass
determines the exact limiting testing distance, including both
endpoints and the Poisson or Gaussian curve in between.

This result does not require that the original group mass tend to
zero, or even have a limit.
-/

noncomputable section
namespace Rati.SLT.Phase.Panel.Conditional

open MeasureTheory ProbabilityTheory Filter Topology Real Set SingularLearningTheory Function

open Rati.Learning

variable {Y : Type*} [Fintype Y] {t : ℝ} (ν p q : ProbDist Y ℝ)

def row (ν p : ProbDist Y ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :=
  ProbDist.mix t ht.1 ht.2 ν p

def distance (ht : t ∈ Icc (0 : ℝ) 1) (m : ℕ) :=
  tvDist ((row ν p ht).iid m) ((row ν q ht).iid m)

private theorem coordinate (u v : ProbDist Y ℝ) (y : Y) :
    (u y - v y) ^ 2 / 4 ≤ u.hellingerSq v := by
  have he : u y - v y = (√(u y) - √(v y)) * (√(u y) + √(v y)) := by
    rw [mul_comm,← sq_sub_sq,sq_sqrt (u.nonneg _),sq_sqrt (v.nonneg _)]
  have hs (w : ProbDist Y ℝ) : √(w y) ≤ 1 := sqrt_le_one.mpr (w.le_one y)
  rw [he,mul_pow,div_le_iff₀ (by norm_num : (0 : ℝ) < 4),ProbDist.hellingerSq_eq]
  apply mul_le_mul (Finset.single_le_sum (f := fun a => (√(u a) - √(v a)) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ y)) _ (sq_nonneg _) (by positivity)
  nlinarith [hs u,hs v,sqrt_nonneg (u y),sqrt_nonneg (v y)]

/-- A lower information bound uniform over the whole gate interval. -/
theorem information (hne : p ≠ q) :
    ∃ a : ℝ, 0 < a ∧ ∀ t : ℝ, ∀ ht : t ∈ Icc (0 : ℝ) 1,
      a * t ^ Gate.order ν p q ≤ (row ν p ht).hellingerSq (row ν q ht) := by
  classical
  by_cases hn : Novel ν p q
  · rw [Gate.order,ite_eq_left hn]
    obtain ⟨y,hy,h⟩ := hn
    refine ⟨(√(p y) - √(q y)) ^ 2,sq_pos_of_ne_zero (sub_ne_zero.mpr
      ((sqrt_inj (p.nonneg y) (q.nonneg y)).not.mpr h)),fun t ht => ?_⟩
    rw [ProbDist.hellingerSq_eq]
    refine le_trans ?_ (Finset.single_le_sum
      (f := fun i => (√(row ν p ht i) - √(row ν q ht i)) ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ y))
    simp only [row,ProbDist.mix_apply,hy,mul_zero,zero_add,pow_one,sqrt_mul ht.1,
      ← mul_sub,mul_pow,sq_sqrt ht.1]
    exact le_of_eq (mul_comm _ _)
  obtain ⟨y,h⟩ : ∃ y, p y ≠ q y := by_contra fun h => hne (ProbDist.ext
    (funext fun y => not_ne_iff.mp (not_exists.mp h y)))
  rw [Gate.order,ite_eq_right hn]
  refine ⟨(p y - q y) ^ 2 / 4,div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr h)) (by norm_num),
    fun t ht => le_trans (le_of_eq ?_) (coordinate _ _ y)⟩
  simp only [row,ProbDist.mix_apply]
  ring

variable {p q} {s : ℕ → ℝ} {N : ℕ → ℕ}

theorem full {α : Type*} {l : Filter α} {s : α → ℝ} {N : α → ℕ}
    (hne : p ≠ q) (hs : ∀ n, s n ∈ Icc (0 : ℝ) 1)
    (he : Tendsto (fun n => N n * s n ^ Gate.order ν p q) l atTop) :
    Tendsto (fun n => distance ν p q (hs n) (N n)) l (𝓝 1) := by
  obtain ⟨a,ha,h⟩ := information ν p q hne
  have ht : Tendsto (fun n => N n * (row ν p (hs n)).hellingerSq (row ν q (hs n)))
      l atTop := by
    refine tendsto_atTop_mono (fun n => ?_) (he.const_mul_atTop ha)
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h _ (hs n)) (Nat.cast_nonneg _)
  have hu := tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (ht.atTop_div_const two_pos))
  have hz : Tendsto (fun n => 1 - distance ν p q (hs n) (N n)) l (𝓝 0) := by
    refine squeeze_zero (fun _ => sub_nonneg.mpr (tvDist_le_one _ _)) (fun n => ?_) hu
    simp only [comp_apply,← neg_div]
    exact ProbDist.panel_test _ _ _
  simpa only [sub_sub_cancel,sub_zero] using hz.const_sub 1

private def fixed (hs : ∀ n, s n ∈ Icc (0 : ℝ) 1) : Gate (Measure.dirac ()) where
  prob x := s x.1
  mem x := hs x.1
  measurable n := aemeasurable_const (b := s n)

private theorem average (hs : ∀ n, s n ∈ Icc (0 : ℝ) 1) (n m : ℕ) :
    ((((fixed hs).report ν p n).replicate m).average) = (row ν p (hs n)).iid m := by
  ext y
  change (∫ _ : Unit, (row ν p (hs n)).iid m y ∂Measure.dirac ()) = _
  simp

theorem curve (hne : p ≠ q) (hs : ∀ n, s n ∈ Icc (0 : ℝ) 1)
    (hp : ∀ᶠ n in atTop, 0 < s n) (hz : Tendsto s atTop (𝓝 0)) :
    Curve (fun n => distance ν p q (hs n)) (fun n => s n ^ Gate.order ν p q)
      (Gate.limitingTV ν p q 1) := by
  classical
  let _ : MeasurableSpace Y := ⊤
  have : MeasurableSingletonClass Y := ⟨fun _ => trivial⟩
  have ht : (fixed hs).Tracks s 1 := by
    refine ⟨one_pos,hp,hz,tendsto_const_nhds.congr' ?_⟩
    filter_upwards [horizon.eventually hp] with x hx
    exact (div_self hx.ne').symm
  have hh := ht.curve hne ν
  have he : Gate.intensityScale ν p q s = fun n => s n ^ Gate.order ν p q := by
    unfold Gate.intensityScale Gate.order
    split <;> simp
  rw [he] at hh
  have hd : (fixed hs).distinguish ν p q = fun n => distance ν p q (hs n) := by
    funext n m
    rw [Gate.distinguish,average,average,distance]
  rwa [hd] at hh

section Tilt

variable {I : Type*} [Fintype I] [Nonempty I] {A : Finset I}

open scoped Classical in
/-- The charge is added to the *outside* basins. -/
def adjust (A : Finset I) (g : ℝ) (E : I → ℝ) (i : I) := E i + if i ∈ A then 0 else g

def extra (r N : ℕ) : ℝ := log N / r

def load (r : ℕ) (A : Finset I) (E : I → ℝ) (N : ℕ) :=
  mass (adjust A (extra r N) E) A

private theorem normalizer (E : I → ℝ) (g : ℝ) :
    let b := mass (adjust A g E) A
    (∑ i, exp (-(E i))) / (∑ i, exp (-(adjust A g E i))) =
      b + exp g * (1-b) := by
  classical
  intro b
  have hs : ∑ i ∈ Aᶜ, posterior (adjust A g E) i = 1 - b := by
    exact eq_sub_of_add_eq' ((Finset.sum_add_sum_compl A (posterior (adjust A g E)).prob).trans
      (posterior (adjust A g E)).sum_eq_one)
  rw [← hs,Finset.mul_sum,Finset.sum_div,← Finset.sum_add_sum_compl A
    (fun i => exp (-(E i)) / (∑ j, exp (-(adjust A g E j))))]
  unfold b mass
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [posterior_apply,show adjust A g E i = E i by simp [adjust,hi]]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [posterior_apply,show adjust A g E i = E i + g by simp [adjust,Finset.mem_compl.mp hi],
    ← mul_div_assoc,← exp_add,show g + -(E i + g) = -E i by ring]

/-- An exact identity also when the group contains every basin. -/
theorem exposure (E : I → ℝ) (g : ℝ) :
    let b := mass (adjust A g E) A
    exp g * mass E A = b / (1-b + exp (-g)*b) := by
  classical
  intro b
  let z := ∑ i, exp (-(E i))
  let z' := ∑ i, exp (-(adjust A g E i))
  have ht : 1 - b + exp (-g) * b = z / z' / exp g := by
    rw [show z / z' = b + exp g * (1-b) from normalizer E g,exp_neg]
    field_simp
    ring
  have hb : b = mass E A * (z / z') := by
    change ∑ i ∈ A, exp (-(adjust A g E i)) / z' =
      (∑ i ∈ A, exp (-(E i)) / z) * (z / z')
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [show adjust A g E i = E i by simp [adjust,hi]]
    have hz : 0 < z := partition_pos E
    field_simp
  have hz : 0 < z := partition_pos E
  have hz' : 0 < z' := partition_pos _
  rw [ht,hb]
  field_simp

private theorem positive (E : I → ℝ) (g : ℝ) :
    0 < 1 - mass (adjust A g E) A + exp (-g) * mass (adjust A g E) A := by
  have h := mass_bounds (adjust A g E) A
  rcases h.1.eq_or_lt with he|he
  · rw [← he]
    norm_num
  exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr h.2) (mul_pos (exp_pos _) he)

variable {E : ℕ → I → ℝ} {r : ℕ} (hr : 0 < r) (hN : Tendsto N atTop atTop)

include hr hN in
theorem extra_top : Tendsto (fun n => extra r (N n)) atTop atTop :=
  (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hN)).atTop_div_const
    (by exact_mod_cast hr : (0 : ℝ) < r)

include hr hN in
theorem scale :
    ∀ᶠ n in atTop, (exp (extra r (N n)) * mass (E n) A) ^ r =
      N n * mass (E n) A ^ r := by
  filter_upwards [hN.eventually_gt_atTop 0] with n hn
  have hp : (0 : ℝ) < r := by exact_mod_cast hr
  rw [mul_pow,← exp_nat_mul, extra,mul_div_cancel₀ _ hp.ne',exp_log (by positivity)]

include hr hN in
theorem below {z : ℝ} (hz : z < 1)
    (ht : Tendsto (fun n => load r A (E n) (N n)) atTop (𝓝 z)) :
    Tendsto (fun n => mass (E n) A) atTop (𝓝 0) ∧
      Tendsto (fun n => N n * mass (E n) A ^ r) atTop (𝓝 ((z / (1-z)) ^ r)) := by
  have hn : Tendsto (fun n => exp (-extra r (N n))) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (extra_top hr hN))
  have hd := (ht.const_sub 1).add (hn.mul ht)
  rw [zero_mul,add_zero] at hd
  have hx : Tendsto (fun n => exp (extra r (N n)) * mass (E n) A) atTop (𝓝 (z / (1-z))) :=
    (ht.div hd (sub_ne_zero.mpr hz.ne')).congr fun n => (exposure _ _).symm
  refine ⟨?_,(hx.pow r).congr' (scale hr hN)⟩
  have hh := hn.mul hx
  rw [zero_mul] at hh
  exact hh.congr fun n => by rw [← mul_assoc,← exp_add,neg_add_cancel,exp_zero,one_mul]

include hr hN in
theorem above (ht : Tendsto (fun n => load r A (E n) (N n)) atTop (𝓝 1)) :
    Tendsto (fun n => N n * mass (E n) A ^ r) atTop atTop := by
  have hn : Tendsto (fun n => exp (-extra r (N n))) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (extra_top hr hN))
  have hd := (ht.const_sub 1).add (hn.mul ht)
  rw [sub_self,zero_mul,zero_add] at hd
  have hx : Tendsto (fun n => exp (extra r (N n)) * mass (E n) A) atTop atTop := by
    refine tendsto_atTop.mpr fun b => ?_
    have hu := (hd.const_mul b).eventually_lt_const (by simp : b * 0 < 1/2)
    filter_upwards [hu,ht.eventually_const_lt (by norm_num : (1:ℝ)/2 < 1)] with n he hl
    rw [exposure]
    exact (le_div_iff₀ (positive _ _)).mpr (he.trans hl).le
  exact ((tendsto_pow_atTop hr.ne').comp hx).congr' (scale hr hN)

end Tilt

/-- Convert the limiting tilted mass into the TV distance between
the two competing panels. -/
def response (ν p q : ProbDist Y ℝ) (z : ℝ) :=
  if z = 1 then 1 else Gate.limitingTV ν p q 1 ((z / (1-z)) ^ Gate.order ν p q)

section Transfer

variable {I : Type*} [Fintype I] [Nonempty I] {A : Finset I} {E : ℕ → I → ℝ}

def test (A : Finset I) (E : I → ℝ) (ν p q : ProbDist Y ℝ) (N : ℕ) :=
  distance ν p q (mass_bounds E A) N

theorem transfer (hne : p ≠ q) (ha : A.Nonempty) (hN : Tendsto N atTop atTop)
    {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1)
    (ht : Tendsto (fun n => load (Gate.order ν p q) A (E n) (N n)) atTop (𝓝 z)) :
    Tendsto (fun n => test A (E n) ν p q (N n)) atTop (𝓝 (response ν p q z)) := by
  have hr := Gate.order_pos ν p q
  unfold response
  split
  next he =>
    subst z
    exact full ν hne (fun n => mass_bounds (E n) A) (above hr hN ht)
  next he =>
    have hl := lt_of_le_of_ne hz.2 he
    obtain ⟨hs,hx⟩ := below hr hN hl ht
    exact ((curve ν hne (fun n => mass_bounds (E n) A)
      (.of_forall fun n => mass_pos _ ha) hs).limit_iff
        (pow_nonneg (div_nonneg hz.1 (sub_nonneg.mpr hz.2)) _)).mpr hx

theorem trace (hne : p ≠ q) (ha : A.Nonempty) (hN : Tendsto N atTop atTop)
    {S : Set ℝ} (hs : S ⊆ Icc (0 : ℝ) 1)
    (ht : CompactTrace (fun n => load (Gate.order ν p q) A (E n) (N n)) S) :
    CompactTrace (fun n => test A (E n) ν p q (N n)) (response ν p q '' S) := by
  apply ht.image
  intro z hz φ hφ h
  exact transfer ν (E := E ∘ φ) hne ha (hN.comp hφ.tendsto_atTop) (hs hz) h

private theorem universal (hne : p ≠ q) :
    ∃ X s, Curve X s (Gate.limitingTV ν p q 1) := by
  let s := fun n : ℕ => 1 / ((n : ℝ)+1)
  have he (n) : s n ∈ Icc (0 : ℝ) 1 :=
    ⟨by unfold s; positivity, div_le_one_of_le₀ (by simp) (by positivity)⟩
  exact ⟨_,_,curve ν hne he (.of_forall fun _ => by unfold s; positivity)
    tendsto_one_div_add_atTop_nhds_zero_nat⟩

theorem strict (hne : p ≠ q) : StrictMonoOn (response ν p q) (Icc (0 : ℝ) 1) := by
  obtain ⟨_,_,h⟩ := universal ν hne
  intro x hx y hy hxy
  have hl := hxy.trans_le hy.2
  have hn := div_nonneg hx.1 (sub_nonneg.mpr hx.2)
  rw [response,ite_eq_right hl.ne,response]
  split
  · exact (h.range _ (pow_nonneg hn _)).2
  next hne' =>
    apply h.increasing (pow_nonneg hn _) (pow_nonneg
      (div_nonneg hy.1 (sub_nonneg.mpr hy.2)) _)
    apply pow_lt_pow_left₀ _ hn (Gate.order_pos ν p q).ne'
    rw [div_lt_div_iff₀ (sub_pos.mpr hl) (sub_pos.mpr (lt_of_le_of_ne hy.2 hne'))]
    linarith

theorem range (hne : p ≠ q) :
    response ν p q '' Icc (0 : ℝ) 1 = Icc (0 : ℝ) 1 := by
  obtain ⟨_,_,h⟩ := universal ν hne
  have h₀ : Gate.limitingTV ν p q 1 0 = 0 := by
    apply le_antisymm _ (h.range 0 le_rfl).1
    by_contra! hp
    obtain ⟨u,hu,heu⟩ := h.covers _ ⟨hp,(h.range 0 le_rfl).2⟩
    exact heu.not_gt (h.increasing (le_refl (0 : ℝ)) hu.le hu)
  apply Set.Subset.antisymm
  · rintro _ ⟨z,hz,rfl⟩
    unfold response
    split
    · exact ⟨zero_le_one,le_rfl⟩
    exact Ico_subset_Icc_self (h.range _
      (pow_nonneg (div_nonneg hz.1 (sub_nonneg.mpr hz.2)) _))
  rintro z ⟨h₁,h₂⟩
  rcases h₁.eq_or_lt with rfl|h₁
  · exact ⟨0,⟨le_rfl,zero_le_one⟩,by simp [response,zero_pow (Gate.order_pos ν p q).ne',h₀]⟩
  rcases h₂.eq_or_lt with rfl|h₂
  · exact ⟨1,⟨zero_le_one,le_rfl⟩,by simp [response]⟩
  obtain ⟨u,hu,heu⟩ := h.covers z ⟨h₁,h₂⟩
  let a := u ^ ((Gate.order ν p q : ℝ)⁻¹)
  have ha : 0 < a := by unfold a; positivity
  have hl : a/(1+a) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hd : a/(1+a) / (1-a/(1+a)) = a := by
    rw [div_eq_iff (sub_ne_zero.mpr hl.ne')]
    field_simp
    ring
  refine ⟨a/(1+a),⟨by positivity,hl.le⟩,?_⟩
  rw [response,ite_eq_right hl.ne,hd,show a ^ Gate.order ν p q = u from
    rpow_inv_natCast_pow hu.le (Gate.order_pos ν p q).ne',heu]

/-- Complete reversals of the adjusted mass yield every asymptotic
testing distance for the actual reader. -/
theorem reversal (hne : p ≠ q) (ha : A.Nonempty) (hN : Tendsto N atTop atTop)
    (ht : CompactTrace (fun n => load (Gate.order ν p q) A (E n) (N n)) (Icc (0 : ℝ) 1)) :
    CompactTrace (fun n => test A (E n) ν p q (N n)) (Icc (0 : ℝ) 1) := by
  rw [← range ν hne]
  exact trace ν hne ha hN (Set.Subset.refl _) ht

/-- The recovery of the transformed posterior limit from TV works
for any energies, with no a priori convergence of either process. -/
theorem limit_iff (hne : p ≠ q) (ha : A.Nonempty) (hN : Tendsto N atTop atTop)
    {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun n => test A (E n) ν p q (N n)) atTop (𝓝 (response ν p q z)) ↔
      Tendsto (fun n => load (Gate.order ν p q) A (E n) (N n)) atTop (𝓝 z) := by
  refine ⟨fun ht => ?_,transfer ν hne ha hN hz⟩
  refine Filter.tendsto_of_subseq_tendsto fun φ hφ => ?_
  obtain ⟨a,ha',ψ,hψ,hu⟩ := isCompact_Icc.tendsto_subseq
    (x := fun n => load (Gate.order ν p q) A (E (φ n)) (N (φ n)))
    (fun _ => mass_bounds _ _)
  have he := hφ.comp hψ.tendsto_atTop
  have hv := transfer ν (E := E ∘ (φ ∘ ψ)) hne ha (hN.comp he) ha' hu
  have heq := (strict ν hne).injOn ha' hz (tendsto_nhds_unique hv (ht.comp he))
  exact ⟨ψ,heq ▸ hu⟩

theorem separates_iff (ha : A.Nonempty) (hN : Tendsto N atTop atTop) :
    Tendsto (fun n => test A (E n) ν p q (N n)) atTop (𝓝 1) ↔
      p ≠ q ∧ Tendsto (fun n => load (Gate.order ν p q) A (E n) (N n)) atTop (𝓝 1) := by
  by_cases he : p = q
  · subst q
    simp [test,distance,tvDist_self,tendsto_const_nhds_iff]
  rw [and_iff_right he]
  simpa only [response,ite_true] using
    limit_iff ν (E := E) he ha hN (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one,le_rfl⟩)

end Transfer

end Rati.SLT.Phase.Panel.Conditional

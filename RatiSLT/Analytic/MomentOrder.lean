/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.Coexistence

/-!
# The first visible moment of a posterior readout

On a competing face the numerator after centering is a signed sum
of moment generating functions. The first coefficient which survives
on the span of the innovations is a homogeneous polynomial of the
Gaussian field. It has a density even if the joint field is degenerate.
All lower coefficients vanish exactly on the finite-sample fields.

We estimate the full remainder uniformly on bounded sets. The bound
has the same observation-independent constant for all fields in the
ball, including fields selected after seeing the data.
-/

noncomputable section
namespace Rati.SLT.Phase.Basin

open MeasureTheory ProbabilityTheory Filter Topology Real Set SingularLearningTheory Function
open Rotation

variable {X I Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  {q : Measure X} [IsProbabilityMeasure q] {P : Measure Ω} [IsProbabilityMeasure P]
  {Xs : ℕ → Ω → X} {B : Basin q}

namespace Atlas
variable (A : B.Atlas)

theorem radial_zero (z : A.R.ChartFunctions) : A.radialMoment z 0 = 1 := by
  have ht := B.amplitude_pos.ne'
  rw [radialMoment, Nat.cast_zero, zero_div, add_zero, pow_zero, ← A.amplitude_eq, div_self ht]

theorem radial_one (z : A.R.ChartFunctions) : A.radialMoment z 1 = 2 * A.correction z := by
  rw [radialMoment, Nat.cast_one, pow_one, A.correction_eq, A.responseCoefficient_apply]
  ring

theorem radial_smul (z : A.R.ChartFunctions) (s : ℝ) (k : ℕ) :
    A.radialMoment (s • z) k = s^k * A.radialMoment z k := by
  rw [radialMoment, smul_pow, map_smul, smul_eq_mul, radialMoment]
  ring

theorem continuous_radial (k : ℕ) : Continuous (fun z => A.radialMoment z k) := by
  unfold radialMoment
  fun_prop

theorem arc_radial (k : ℕ) : AlongArcs (fun z => A.radialMoment z k) := by
  intro x y t _
  unfold radialMoment
  exact (analyticAt_const.mul (((Radial.projection A.R.toResolutionAtlas).analyticAt _).comp
    ((analytic_arc x y t).pow k))).div_const

end Atlas

namespace Coexistence

variable [Fintype I] {D : I → Basin q} (A : ∀ i, (D i).Atlas)
  {S : Set I} {β : ℝ} {v u : I → ℝ}

/-- Signed, unnormalised moment on the joint field. -/
def moment (c : I → ℝ) (k : ℕ) (z : ChartSpace A) :=
  ∑ i, c i * (A i).radialMoment (z i) k

/-- Cancellation at a single order. Each order may use its own conull
observation set. -/
def Vanishes (c : I → ℝ) (k : ℕ) : Prop :=
  ∃ V ∈ ae q, ∀ (n : ℕ) (x : Fin n → X), (∀ j, x j ∈ V) →
    ∀ w : Fin n → ℝ, moment A c k (∑ j, w j • innovations A (x j)) = 0

/-- The first surviving moment, starting at order zero for uncentered
functionals. -/
structure First (c : I → ℝ) (k : ℕ) : Prop where
  lower : ∀ j < k, Vanishes A c j
  visible : ¬ Vanishes A c k

theorem moment_zero (c : I → ℝ) (z : ChartSpace A) : moment A c 0 z = ∑ i, c i := by
  simp only [moment, Atlas.radial_zero, mul_one]

theorem moment_smul (c : I → ℝ) (k : ℕ) (z : ChartSpace A) (s : ℝ) :
    moment A c k (s • z) = s^k * moment A c k z := by
  simp only [moment, Pi.smul_apply, Atlas.radial_smul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem continuous_moment (c : I → ℝ) (k : ℕ) : Continuous (moment A c k) :=
  continuous_finsetSum _ fun i _ => continuous_const.mul
    (((A i).continuous_radial k).comp (continuous_apply i))

theorem arc_moment (c : I → ℝ) (k : ℕ) : AlongArcs (moment A c k) := by
  intro x y t ht
  simp only [moment, ChartLaw.point_arc]
  exact Finset.analyticAt_fun_sum _ fun i _ => analyticAt_const.mul
    ((A i).arc_radial k _ _ _ ht)

theorem center_eq (D : I → Basin q) (S : Set I) (β : ℝ) (v u : I → ℝ) :
    center D S β v u = (∑ i, u i * base D S β v i) / ∑ i, base D S β v i := by
  simp only [center, read, Gibbs.law, base, Finset.sum_div, mul_div_assoc]

theorem base_pos (D : I → Basin q) (hs : S.Nonempty) (β : ℝ) (v : I → ℝ) :
    0 < ∑ i, base D S β v i := Gibbs.total_pos hs _

theorem centered_sum (D : I → Basin q) (hs : S.Nonempty) (β : ℝ) (v u : I → ℝ) :
    ∑ i, centered D S β v u i = 0 := by
  simp only [centered, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, center_eq,
    div_mul_cancel₀ _ (base_pos D hs β v).ne', sub_self]

/-- Every nontrivial zero-sum contrast is the centered numerator
of a binary observation at any desired interior baseline. Only the
prior offsets need to be chosen. -/
theorem binary (D : I → Basin q) (hs : S.Nonempty) (β : ℝ) {c : I → ℝ}
    (hc : ∀ i, c i ≠ 0 ↔ i ∈ S) (hz : ∑ i, c i = 0) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    ∃ v u : I → ℝ, (∀ i, u i = 0 ∨ u i = 1) ∧ center D S β v u = p ∧
      centered D S β v u = c := by
  let u (i : I) : ℝ := if 0 < c i then 1 else 0
  let a (i : I) := c i / (u i - p)
  let v (i : I) := -log (a i) - ((D i).lam * log β - log (D i).amplitude)
  have he (i : I) : (u i - p) * base D S β v i = c i := by
    by_cases hi : i ∈ S
    swap
    · simp [base, Gibbs.weight, hi, not_ne_iff.mp (mt (hc i).mp hi)]
    have ha : 0 < a i := by
      unfold a u
      split
      · next h => exact div_pos h (sub_pos.mpr hp.2)
      · next h =>
        exact div_pos_of_neg_of_neg (lt_of_le_of_ne (not_lt.mp h) ((hc i).mpr hi))
          (sub_neg.mpr hp.1)
    rw [base, Gibbs.weight, ite_eq_left hi, show -v i -
      ((D i).lam * log β - log (D i).amplitude) = log (a i) by unfold v; ring,
      exp_log ha, show a i = c i / (u i - p) from rfl, mul_div_cancel₀]
    exact fun hh => ha.ne' (by simp [a, hh])
  have hm : center D S β v u = p := by
    rw [center_eq, div_eq_iff (base_pos D hs β v).ne', ← sub_eq_zero, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    exact (Finset.sum_congr rfl fun i _ => by rw [← sub_mul, he]).trans hz
  refine ⟨v, u, fun i => ?_, hm, funext fun i => ?_⟩
  · unfold u
    split <;> simp
  rw [centered, hm, he]

theorem invariant_iff :
    Invariant A S β v u ↔ ∀ k, Vanishes A (centered D S β v u) k := by
  constructor
  · rintro ⟨V, hv, he⟩ k
    exact ⟨V, hv, fun n x hx w => he n x hx w k⟩
  intro hh
  choose V hv he using hh
  refine ⟨⋂ k, V k, ?_, fun n x hx w k => he k n x (fun j => mem_iInter.mp (hx j) k) w⟩
  exact (ae_all_iff.mpr hv).mono fun _ hh => mem_iInter.mpr hh

variable {A} {c : I → ℝ} {k : ℕ} {μ : Measure (ChartSpace A)} [IsProbabilityMeasure μ]

theorem First.unique {j : ℕ} (h : First A c k) (h' : First A c j) : k = j :=
  le_antisymm (le_of_not_gt fun he => h'.visible (h.lower j he))
    (le_of_not_gt fun he => h.visible (h'.lower k he))

theorem First.positive (h : First A (centered D S β v u) k) (hs : S.Nonempty) : 0 < k := by
  by_contra! hn
  obtain rfl := Nat.eq_zero_of_le_zero hn
  exact h.visible ⟨univ, univ_mem, fun n x _ w =>
    (moment_zero _ _ _).trans (centered_sum D hs _ _ _)⟩

theorem exists_first :
    ¬ Invariant A S β v u ↔ ∃! k, First A (centered D S β v u) k := by
  classical
  rw [invariant_iff, not_forall]
  constructor
  · intro hh
    have h : First A (centered D S β v u) (Nat.find hh) :=
      ⟨fun j hj => not_not.mp (Nat.find_min hh hj), Nat.find_spec hh⟩
    exact ⟨_, h, fun _ hj => hj.unique h⟩
  rintro ⟨j, hj, -⟩
  exact ⟨j, hj.visible⟩

omit [IsProbabilityMeasure P] in
theorem Vanishes.sample (h : Vanishes A c k) (hiid : IsIIDSample q Xs P) :
    ∀ᵐ ω ∂P, ∀ n, moment A c k (fields A Xs n ω) = 0 := by
  obtain ⟨V, hv, he⟩ := h
  have hi : ∀ᵐ ω ∂P, ∀ j, Xs j ω ∈ V :=
    ae_all_iff.mpr fun j => (hiid.measurePreserving j).quasiMeasurePreserving.ae hv
  filter_upwards [hi] with ω hω n
  have ht := he n (fun j => Xs j ω) (fun j => hω j) (fun _ => (√n)⁻¹)
  rw [← Finset.smul_sum, Fin.sum_univ_eq_sum_range (fun j => innovations A (Xs j ω))] at ht
  rwa [fields_eq]

theorem vanishes_iff (h : ChartLaw A Xs P μ) (hiid : IsIIDSample q Xs P) :
    Vanishes A c k ↔ ∀ᵐ z ∂μ, moment A c k z = 0 :=
  (h.closed_iff hiid (S := {z | moment A c k z = 0})
    (isClosed_eq (continuous_moment _ _ _) continuous_const)).symm

theorem density_iff (h : ChartLaw A Xs P μ) (hiid : IsIIDSample q Xs P) (hk : 0 < k) :
    μ.map (moment A c k) ≪ volume ↔ ¬ Vanishes A c k := by
  have hz : moment A c k 0 = 0 := by
    simpa only [zero_smul, zero_pow hk.ne', zero_mul] using
      moment_smul A c k 0 0
  rw [h.density_iff_nonconstant (continuous_moment _ _ _) (arc_moment _ _ _), hz,
    vanishes_iff h hiid]

/-- Every odd order has a symmetric law, independently of the
correlation between the competing fields. -/
theorem odd_symmetric (h : ChartLaw A Xs P μ) (hk : Odd k) :
    (μ.map (moment A c k)).map (fun x => -x) = μ.map (moment A c k) := by
  have he := h.matching.invariant π
  have hm : μ.map (fun z => (-1 : ℝ) • z) = μ := by
    have he' : (fun z : ChartSpace A × ChartSpace A => arc z.1 z.2 π) =
        (fun z => (-1 : ℝ) • z) ∘ Prod.fst := by
      ext1 z
      simp [arc]
    rw [he', ← Measure.map_map (by fun_prop) measurable_fst, Measure.map_fst_prod,
      measure_univ, one_smul] at he
    exact he
  have hc := (continuous_moment A c k).measurable
  have ht := congrArg (Measure.map (moment A c k)) hm
  rw [Measure.map_map hc (by fun_prop)] at ht
  rw [Measure.map_map measurable_neg hc, ← ht]
  congr 1
  ext1 z
  simp only [comp_apply, moment_smul, hk.neg_one_pow, neg_one_mul]

theorem odd_half (h : ChartLaw A Xs P μ) (hiid : IsIIDSample q Xs P)
    (hk : Odd k) (hv : ¬ Vanishes A c k) :
    (μ.map (moment A c k)).real (Ioi 0) = 1 / 2 := by
  have hm := (continuous_moment A c k).measurable
  have hp : IsProbabilityMeasure (μ.map (moment A c k)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have hk' : 0 < k := by obtain ⟨j, rfl⟩ := hk; omega
  exact symmetric_half (odd_symmetric h hk)
    ((density_iff h hiid hk').mpr hv (measure_singleton _))

end Coexistence

namespace Atlas

variable (A : B.Atlas)

omit [IsProbabilityMeasure q] in
theorem mark_majorant {M : ℝ} {z : A.R.ChartFunctions} (hz : ‖z‖ ≤ M)
    (p : A.R.FaceDomain × ℝ) :
    |A.mark z p| ≤ A.mark (M • 1) p := by
  change |√p.2 * z p.1.1 p.1.2| ≤ √p.2 * (M • (1 : A.R.ChartFunctions)) p.1.1 p.1.2
  simp only [abs_mul, abs_of_nonneg (sqrt_nonneg _), Pi.smul_apply, Pi.one_apply,
    ContinuousMap.smul_apply, ContinuousMap.one_apply, smul_eq_mul, mul_one]
  exact mul_le_mul_of_nonneg_left ((ContinuousMap.norm_coe_le_norm _ _).trans
    ((norm_le_pi_norm z _).trans hz)) (sqrt_nonneg _)

/-- All orders of the radial partition function, with uniform error
on any bounded set of fields. The sum stops before k. -/
theorem mark_expansion (k : ℕ) (M : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : A.R.ChartFunctions, ‖z‖ ≤ M → ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      |mgf (A.mark z) A.referenceCone s -
        ∑ j ∈ Finset.range k, s^j / j.factorial * A.radialMoment z j| ≤ C * s^k := by
  let Y := A.mark (M • 1)
  let G := fun p => Y p ^ k * exp (Y p)
  have hg : Integrable G A.referenceCone := by
    simpa only [one_mul] using
      integrable_pow_mul_exp_of_mem_interior_integrableExpSet (A.mark_interior (M • 1) 1) k
  refine ⟨|∫ p, G p ∂A.referenceCone|, abs_nonneg _, fun z hz s hs hs' => ?_⟩
  let X := A.mark z
  let F := fun j : ℕ => fun p => s^j / j.factorial * (X p)^j
  have hf (j : ℕ) (_ : j ∈ Finset.range k) : Integrable (F j) A.referenceCone :=
    (integrable_pow_of_mem_interior_integrableExpSet (A.mark_interior z 0) j).const_mul _
  have he : (∫ p, ∑ j ∈ Finset.range k, F j p ∂A.referenceCone) =
      ∑ j ∈ Finset.range k, s^j / j.factorial * A.radialMoment z j := by
    rw [integral_finsetSum _ hf]
    exact Finset.sum_congr rfl fun j _ => by
      simp only [F, X, integral_const_mul, mark_moment, radialMoment]
  rw [← he, mgf, ← integral_sub (A.mark_exp z s) (integrable_finsetSum _ hf)]
  refine (abs_integral_le_integral_abs).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (le_abs_self (∫ p, G p ∂A.referenceCone)) (pow_nonneg hs k))
  rw [← integral_mul_const]
  refine integral_mono ((A.mark_exp z s).sub (integrable_finsetSum _ hf)).abs
    (hg.mul_const _) fun p => ?_
  have ht (j : ℕ) : F j p = (s * X p)^j / j.factorial := by
    simp only [F, mul_pow]; ring
  have hY : |X p| ≤ Y p := A.mark_majorant hz p
  simp only [ht]
  refine (Perturbation.exp_error (s * X p) k).trans ?_
  rw [abs_mul, abs_of_nonneg hs, mul_pow]
  change _ ≤ Y p ^ k * exp (Y p) * s^k
  rw [mul_comm _ (s^k), mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hY _)
    (exp_le_exp.mpr ((mul_le_of_le_one_left (abs_nonneg _) hs').trans hY))
    (exp_pos _).le (pow_nonneg ((abs_nonneg _).trans hY) _)) (pow_nonneg hs _)

end Atlas

namespace Coexistence

variable [Fintype I] {D : I → Basin q} (A : ∀ i, (D i).Atlas)

theorem transform_expansion (c : I → ℝ) (k : ℕ) (M : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ChartSpace A, ‖z‖ ≤ M → ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      |transform A c z s - ∑ j ∈ Finset.range k, s^j / j.factorial * moment A c j z| ≤
        C * s^k := by
  choose C hC hb using fun i => (A i).mark_expansion k M
  refine ⟨∑ i, |c i| * C i, Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (hC i),
    fun z hz s hs hu => ?_⟩
  simp only [moment, Finset.mul_sum]
  rw [Finset.sum_comm, transform, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have he := hb i (z i) ((norm_le_pi_norm z i).trans hz) s hs hu
  refine le_trans ?_ (mul_assoc |c i| _ _).ge
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (abs_nonneg _))
  rw [← abs_mul, mul_sub, Finset.mul_sum]
  exact le_of_eq (congrArg (fun a => |c i * mgf ((A i).mark (z i)) (A i).referenceCone s - a|)
    (Finset.sum_congr rfl fun _ _ => by ring))

/-- At a zero through order k−1 the first remaining coefficient is the
leading term with uniform one-power error after scaling. -/
theorem leading_estimate (c : I → ℝ) (k : ℕ) (M : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ChartSpace A, ‖z‖ ≤ M →
      (∀ j < k, moment A c j z = 0) → ∀ s : ℝ, 0 < s → s ≤ 1 →
      |transform A c z s / s^k - moment A c k z / k.factorial| ≤ C * s := by
  obtain ⟨C, hC, he⟩ := transform_expansion A c (k+1) M
  refine ⟨C, hC, fun z hz h s hs hu => ?_⟩
  have ht := he z hz s hs.le hu
  rw [Finset.sum_range_succ, Finset.sum_eq_zero (fun i hi => by
    rw [h i (Finset.mem_range.mp hi), mul_zero]), zero_add, pow_succ,
    ← mul_assoc C, mul_right_comm C, div_mul_eq_mul_div, mul_comm (s ^ k),
    ← div_mul_eq_mul_div] at ht
  rw [← mul_le_mul_iff_left₀ (pow_pos hs k), ← abs_of_pos (pow_pos hs k), ← abs_mul,
    abs_of_pos (pow_pos hs k), sub_mul, div_mul_cancel₀ _ (pow_pos hs k).ne']
  exact ht

end Coexistence
end Rati.SLT.Phase.Basin

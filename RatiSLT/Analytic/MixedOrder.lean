/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.EmpiricalPoles

/-!
# Competing Taylor and logarithmic orders

For a signed readout, the coefficient indexed by (j,r) is homogeneous
of degree j in the common field. A basin may enter r steps later on
account of its smaller multiplicity. When the square root of the
inverse temperature is of order (log t)^{-a}, the pair has order
a j + r. At a tie all of the terms contribute to the limit law.

A cancellation on the whole Gaussian support at a tied order forces
each separate coefficient to vanish. Indeed, one can scale all
innovations simultaneously. This turns a putative cancellation into
a polynomial identity. There is at most one tied r for any j.
-/

noncomputable section
namespace Rati.SLT.Phase.Basin

open MeasureTheory ProbabilityTheory Filter Topology Real Set SingularLearningTheory Function
open Radial Rotation

variable {X I Ω : Type*} [MeasurableSpace X] {q : Measure X} {B : Basin q}

namespace Atlas

variable (A : B.Atlas)

/-- Multiplication by an extra inverse log power g. -/
def shiftedPole (g j r : ℕ) (z : A.R.ChartFunctions) :=
  if g ≤ r then A.powerPole j (r-g) z else 0

variable [IsProbabilityMeasure q]

theorem shifted_zero {g r : ℕ} (h : g + B.m ≤ r) (j : ℕ) (z : A.R.ChartFunctions) :
    A.shiftedPole g j r z = 0 := by
  have hh : ¬ r-g < A.R.mult := by rw [A.exponents.2]; omega
  simp only [shiftedPole, powerPole, pole, ite_eq_right hh, ite_self]

theorem shifted_sum {g m : ℕ} (h : g + B.m ≤ m) (j : ℕ) (z : A.R.ChartFunctions) (v : ℝ) :
    v^g * A.column j z v = ∑ r ∈ Finset.range m, A.shiftedPole g j r z * v^r := by
  rw [← Finset.sum_subset (Finset.range_mono h) (by
    intro r _ hr
    rw [A.shifted_zero (le_of_not_gt (mt Finset.mem_range.mpr hr)), zero_mul]),
    Finset.sum_range_add, Finset.sum_eq_zero (fun r hr => by
      simp [shiftedPole, (Finset.mem_range.mp hr).not_ge]), zero_add,
    column_eq, Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ => by
    simp only [shiftedPole, Nat.le_add_right, ite_true, Nat.add_sub_cancel_left, pow_add]
    ring

theorem shifted_constant (g r : ℕ) (z : A.R.ChartFunctions) :
    A.shiftedPole g 0 r z = if g ≤ r then B.momentPole 0 1 (r-g) else 0 := by
  simp only [shiftedPole, powerPole, Nat.cast_zero, zero_div, pow_zero,
    A.unit.pole_eq le_rfl zero_le_one (Lip.one _)]

end Atlas

namespace Mixed

variable [Fintype I] {D : I → Basin q} (A : ∀ i, (D i).Atlas)
  (c : I → ℝ) (g : I → ℕ) (a w ρ : ℝ)

/-- A common upper bound, used only for writing finite sums. -/
def width (D : I → Basin q) (g : I → ℕ) := ∑ i, (g i + (D i).m)

theorem within (D : I → Basin q) (i : I) : g i + (D i).m ≤ width D g :=
  Finset.single_le_sum (f := fun i => g i + (D i).m)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

/-- The coefficient of u^j v^r in the signed evidence, where
u = √β and v = 1 / log t. -/
def entry (j r : ℕ) (z : ChartSpace A) :=
  ∑ i, c i / j.factorial * (A i).shiftedPole (g i) j r (z i)

/-- Charge shifts g and the readout c are included in the test. -/
def Vanishes (j r : ℕ) : Prop :=
  ∃ V ∈ ae q, ∀ (n : ℕ) (x : Fin n → X), (∀ l, x l ∈ V) →
    ∀ v : Fin n → ℝ, entry A c g j r (∑ l, v l • innovations A (x l)) = 0

/-- All orders strictly below the proposed precision vanish. -/
def Below : Prop := ∀ j r : ℕ, a * j + r < ρ → Vanishes A c g j r

/-- At least one term of positive random degree remains. -/
def Random : Prop := ∃ j r : ℕ, 0 < j ∧ a * j + r = ρ ∧ ¬ Vanishes A c g j r

/-- A finite Taylor cutoff at any proposed precision, including when
the proposal is between two attainable orders. -/
def depth (a ρ : ℝ) := ⌊ρ/a⌋₊

theorem next (ha : 0 < a) : ρ < a * (depth a ρ + 1) :=
  (div_lt_iff₀' ha).mp (Nat.lt_floor_add_one _)

theorem contains (ha : 0 < a) {j r : ℕ} (he : a * j + r ≤ ρ) :
    j ∈ Finset.range (depth a ρ + 1) :=
  Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor
    ((le_div_iff₀' ha).mpr ((le_add_of_nonneg_right (Nat.cast_nonneg _)).trans he))))

/-- The total limit at one order. The zeroth row is deterministic. -/
def band (z : ChartSpace A) :=
  ∑ j ∈ Finset.range (depth a ρ + 1), ∑ r ∈ Finset.range (width D g),
    (if a * j + r = ρ then w^j else 0) * entry A c g j r z

theorem regular_entry (j r : ℕ) :
    (chartCover A).Regular (entry A c g j r) := by
  intro n
  refine continuousOn_finsetSum _ fun i _ => continuousOn_const.mul ?_
  change ContinuousOn (fun z : ChartSpace A => (A i).shiftedPole (g i) j r (z i))
    ((chartCover A).part n)
  by_cases hi : g i ≤ r
  · simpa only [Atlas.shiftedPole, ite_eq_left hi] using regular_powerPole A i j (r-g i) n
  simp only [Atlas.shiftedPole, ite_eq_right hi]
  exact continuousOn_const

theorem regular_band : (chartCover A).Regular (band A c g a w ρ) :=
  fun n => continuousOn_finsetSum _ fun j _ => continuousOn_finsetSum _ fun r _ =>
    continuousOn_const.mul (regular_entry A c g j r n)

theorem analytic_entry (j r : ℕ) (x : ChartSpace A) (hx : x ∈ (chartCover A).carrier)
    (y : ChartSpace A) (hy : y ∈ (chartCover A).carrier) :
    AnalyticOnNhd ℝ (fun t => entry A c g j r (arc x y t)) univ := by
  intro t ht
  refine Finset.analyticAt_fun_sum _ fun i _ => analyticAt_const.mul ?_
  change AnalyticAt ℝ (fun t => (A i).shiftedPole (g i) j r (arc (x i) (y i) t)) t
  obtain ⟨m, hm⟩ := (regular_fields_iff A _).mp hx i
  obtain ⟨n, hn⟩ := (regular_fields_iff A _).mp hy i
  by_cases hi : g i ≤ r
  · simp only [Atlas.shiftedPole, ite_eq_left hi]
    exact pole_arc _ (by positivity) hm hn j (r-g i) t ht
  simp only [Atlas.shiftedPole, ite_eq_right hi]
  exact analyticAt_const

theorem analytic_band (x : ChartSpace A) (hx : x ∈ (chartCover A).carrier)
    (y : ChartSpace A) (hy : y ∈ (chartCover A).carrier) :
    AnalyticOnNhd ℝ (fun t => band A c g a w ρ (arc x y t)) univ := by
  intro t ht
  exact Finset.analyticAt_fun_sum _ fun j _ => Finset.analyticAt_fun_sum _ fun r _ =>
    analyticAt_const.mul (analytic_entry A c g j r x hx y hy t ht)

theorem entry_smul (j r : ℕ) {z : ChartSpace A} (hz : z ∈ (chartCover A).carrier) (s : ℝ) :
    entry A c g j r (s • z) = s^j * entry A c g j r z := by
  rw [entry, entry, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨m, hm⟩ := (regular_fields_iff A _).mp hz i
  by_cases hi : g i ≤ r
  · simp only [Pi.smul_apply, Atlas.shiftedPole, ite_eq_left hi, (A i).powerPole_smul hm]
    ring
  simp [Atlas.shiftedPole, hi]

theorem entry_origin {j : ℕ} (hj : 0 < j) (r : ℕ) : entry A c g j r 0 = 0 := by
  simp [entry, Atlas.shiftedPole, Atlas.powerPole_zero _ hj]

theorem entry_constant (r : ℕ) (z : ChartSpace A) :
    entry A c g 0 r z = entry A c g 0 r 0 := by
  simp only [entry, Atlas.shiftedPole, Atlas.powerPole, pow_zero]

variable [IsProbabilityMeasure q]

theorem outside {r : ℕ} (hr : width D g ≤ r) (j : ℕ) (z : ChartSpace A) :
    entry A c g j r z = 0 :=
  Finset.sum_eq_zero fun i _ => by rw [(A i).shifted_zero ((within g D i).trans hr), mul_zero]

theorem joint (k : ℕ) (z : ChartSpace A) (u v : ℝ) :
    (∑ i, c i * v^(g i) * (A i).jointSeries k (z i) u v) =
      ∑ j ∈ Finset.range (k+1), ∑ r ∈ Finset.range (width D g),
        u^j * v^r * entry A c g j r z := by
  simp only [Atlas.jointSeries, entry, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show c i * v ^ g i * (u^j / j.factorial * (A i).column j (z i) v) =
    c i * (u^j / j.factorial) * (v ^ g i * (A i).column j (z i) v) by ring,
    (A i).shifted_sum (within g D i), Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ => by ring

open LogPolynomial

/-- A scalar identity used to separate the Taylor degrees.
Equality for a whole ray is needed only at arbitrarily large radii. -/
private theorem separate {m : ℕ} {f : ℕ → ℝ} {d : ℝ}
    (he : ∀ᶠ s : ℝ in atTop, (∑ j ∈ Finset.range m, f j * s ^ j) = d)
    {j : ℕ} (hj : j ∈ Finset.range m) :
    f j = if j = 0 then d else 0 := by
  have hm : 0 < m := (Nat.zero_le _).trans_lt (Finset.mem_range.mp hj)
  have h₁ : Fits m (fun _ => d) f := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [he] with s hs using (sub_eq_zero.mpr hs.symm).symm
  have h₂ : Fits m (fun _ => d) (fun j => if j = 0 then d else 0) := by
    simp [Fits, ite_mul, Finset.mem_range, hm]
  exact h₁.unique h₂ _ (Finset.mem_range.mp hj)

variable {A c g a w ρ}

/-- Even at a tie, a constant law on all multiples of a direction
forces every positive-degree contribution at that order to vanish. -/
theorem separate_ray (ha : 0 < a) (hw : 0 < w)
    {z : ChartSpace A} (hz : z ∈ (chartCover A).carrier) {d : ℝ}
    (he : ∀ s : ℝ, band A c g a w ρ (s • z) = d)
    {j r : ℕ} (hj : 0 < j ∨ d = 0) (hr : a * j + r = ρ) : entry A c g j r z = 0 := by
  by_cases hr' : r < width D g
  · let f (j : ℕ) := ∑ r ∈ Finset.range (width D g),
      (if a * j + r = ρ then w^j else 0) * entry A c g j r z
    have ht (s : ℝ) : (∑ j ∈ Finset.range (depth a ρ + 1), f j * s ^ j) = d := by
      rw [← he s, band]
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold f
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [entry_smul _ _ _ _ _ hz]
      ring
    have hh := separate (.of_forall ht) (contains _ _ ha hr.le)
    change (∑ r ∈ Finset.range (width D g),
      (if a * j + r = ρ then w^j else 0) * entry A c g j r z) = _ at hh
    rw [Finset.sum_eq_single_of_mem r (Finset.mem_range.mpr hr') (by
      intro i _ hi
      have hne : a * j + i ≠ ρ := fun he' =>
        hi (Nat.cast_injective (add_left_cancel (he'.trans hr.symm)))
      rw [ite_eq_right hne, zero_mul]), ite_eq_left hr] at hh
    have hh' : (if j = 0 then d else 0) = 0 := hj.elim (fun h => ite_eq_right h.ne')
      (fun h => by simp [h])
    rw [hh'] at hh
    exact (mul_eq_zero.mp hh).resolve_left (pow_ne_zero _ hw.ne')
  exact outside _ _ _ (le_of_not_gt hr') _ _

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Xs : ℕ → Ω → X} {μ : Measure (ChartSpace A)} [IsProbabilityMeasure μ]
  (h : ChartLaw A Xs P μ) (hiid : IsIIDSample q Xs P)

include h hiid

theorem vanishes_iff (j r : ℕ) :
    Vanishes A c g j r ↔ ∀ᵐ z ∂μ, entry A c g j r z = 0 :=
  (h.closed_regular_iff hiid ((chartCover A).closed_preimage
    (regular_entry A c g j r) (isClosed_singleton (x := (0:ℝ))))).symm

theorem band_constant (ha : 0 < a) (hw : 0 < w) {d : ℝ} :
    (∀ᵐ z ∂μ, band A c g a w ρ z = d) ↔ band A c g a w ρ 0 = d ∧ ¬ Random A c g a ρ := by
  constructor
  · intro he
    have hv := h.regular hiid
    have ht (z : ChartSpace A) (hz : z ∈ (chartCover A).support μ) :
        band A c g a w ρ z = d :=
      hz (band A c g a w ρ ⁻¹' {d}) ((chartCover A).closed_preimage
        (regular_band A c g a w ρ) isClosed_singleton) he
    refine ⟨ht _ ((chartCover A).support_zero hv h.matching.invariant), ?_⟩
    rintro ⟨j, r, hj, hr, hn⟩
    apply hn
    rw [vanishes_iff h hiid]
    filter_upwards [(chartCover A).support_ae hv, hv] with z hz hz'
    exact separate_ray ha hw hz' (fun s => ht _
      ((chartCover A).support_smul hv h.matching.invariant hz s)) (.inl hj) hr
  rintro ⟨hd, hr⟩
  have he (j r : ℕ) : ∀ᵐ z ∂μ, a * j + r = ρ →
      entry A c g j r z = entry A c g j r 0 := by
    by_cases hj : j = 0
    · exact .of_forall fun z _ => hj ▸ entry_constant A c g r z
    by_cases hh : a * j + r = ρ
    · have hv : Vanishes A c g j r := by
        by_contra hv
        exact hr ⟨j, r, Nat.pos_of_ne_zero hj, hh, hv⟩
      filter_upwards [(vanishes_iff h hiid j r).mp hv] with z hz _
      rw [hz, entry_origin _ _ _ (Nat.pos_of_ne_zero hj)]
    exact .of_forall fun _ he' => (hh he').elim
  filter_upwards [ae_all_iff.mpr fun j => ae_all_iff.mpr (he j)] with z hz
  rw [← hd, band, band]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun r _ => ?_
  by_cases hh : a * j + r = ρ
  · rw [hz j r hh]
  simp only [ite_eq_right hh, zero_mul]

theorem density_iff (ha : 0 < a) (hw : 0 < w) :
    μ.map (band A c g a w ρ) ≪ volume ↔ Random A c g a ρ := by
  rw [h.density_regular_iff hiid (regular_band _ _ _ _ _ _) (analytic_band _ _ _ _ _ _),
    band_constant h hiid ha hw, and_iff_right rfl, not_not]

/-- At a tie one cannot conceal a nonzero coefficient by adjusting
the positive limiting temperature constant. -/
theorem band_zero (ha : 0 < a) (hw : 0 < w) :
    (∀ᵐ z ∂μ, band A c g a w ρ z = 0) ↔
      ∀ j r : ℕ, a * j + r = ρ → Vanishes A c g j r := by
  constructor
  · intro he j r hr
    rw [vanishes_iff h hiid]
    have hv := h.regular hiid
    filter_upwards [(chartCover A).support_ae hv, hv] with z hz hz'
    apply separate_ray (c := c) (g := g) ha hw hz' _ (Or.inr (rfl : (0:ℝ) = 0)) hr
    intro s
    exact (chartCover A).support_smul hv h.matching.invariant hz s
      (band A c g a w ρ ⁻¹' {0}) ((chartCover A).closed_preimage
        (regular_band A c g a w ρ) isClosed_singleton) he
  intro he
  rw [band_constant h hiid ha hw]
  refine ⟨Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun r _ => ?_, ?_⟩
  · by_cases hh : a * j + r = ρ
    · have hv := (vanishes_iff h hiid j r).mp (he j r hh)
      have hz : entry A c g j r 0 = 0 :=
        (chartCover A).support_zero (h.regular hiid) h.matching.invariant
          (entry A c g j r ⁻¹' {0}) ((chartCover A).closed_preimage
            (regular_entry A c g j r) isClosed_singleton) hv
      rw [hz, mul_zero]
    rw [ite_eq_right hh, zero_mul]
  rintro ⟨j, r, _, hr, hn⟩
  exact hn (he j r hr)

omit h hiid in
/-- Only integer orders carry a deterministic part. -/
theorem origin (A : ∀ i, (D i).Atlas) (c : I → ℝ) (g : I → ℕ) (a w ρ : ℝ) :
    band A c g a w ρ 0 =
      ∑ r ∈ Finset.range (width D g), if (r:ℝ) = ρ then
        ∑ i, c i * (if g i ≤ r then (D i).momentPole 0 1 (r-g i) else 0) else 0 := by
  rw [band, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.succ_pos _)) (by
    intro j _ hj
    exact Finset.sum_eq_zero fun r _ => by
      rw [entry_origin _ _ _ (Nat.pos_of_ne_zero hj), mul_zero])]
  simp only [Nat.cast_zero, mul_zero, zero_add, pow_zero, entry, Nat.factorial_zero,
    Nat.cast_one, div_one, Atlas.shifted_constant, ite_mul, one_mul, zero_mul]

end Mixed
end Rati.SLT.Phase.Basin

/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.AtlasTilt

/-!
# Where the learning coefficient and multiplicity change

A finite family of analytic marks gives one row for each active
divisor in each chart. The row is an affine function of the real
powers, with rational coefficients. Their lower envelope is the
learning coefficient. Count the tight inequalities within each
chart and take the largest count to get the multiplicity.

This file analyzes this finite system, proves its agreement with
the integer Watanabe tilts, and treats mixtures of the powers.
The volume law for fractional powers is proved separately.
-/

noncomputable section
namespace Rati.SLT.Phase.Basin.MarkedAtlas.Family

open MeasureTheory ProbabilityTheory Filter Topology Real Set SingularLearningTheory Function

variable {X : Type*} [MeasurableSpace X] {q : Measure X}
  {B : Basin q} {J : Type*} [Fintype J] {u : J → (Fin B.d → ℝ) → ℝ}
  (A : Family B u) (r : J → ℝ)

/-- The exponent of the reweighted density in a chart coordinate. -/
def order (a : A.base.ι) (j : Fin B.d) : ℝ :=
  A.base.h a j + ∑ i, r i * (A.factors i).order a j

/-- A rational affine row. Only active indices will be tested. -/
def row (a : A.base.ι) (j : Fin B.d) : ℝ :=
  (A.order r a j + 1) / (2 * A.base.k a j)

/-- Chart and global lower envelopes. -/
def chart (a : A.base.ι) : ℝ :=
  (A.base.activeSet a).inf' (A.base.activeSet_nonempty a) (A.row r a)

def lam : ℝ := Finset.univ.inf' Finset.univ_nonempty (A.chart r)

/-- Coordinates attaining a specified value. -/
def face (s : ℝ) (a : A.base.ι) : Finset (Fin B.d) :=
  (A.base.activeSet a).filter fun j => A.row r a j = s

def depth (a : A.base.ι) : ℕ := (A.face r (A.chart r a) a).card

/-- Count only simultaneous ties. -/
def mult : ℕ := Finset.univ.sup fun a => (A.face r (A.lam r) a).card

omit [Fintype J] in
theorem active_iff (a : A.base.ι) (j : Fin B.d) :
    j ∈ A.base.activeSet a ↔ 0 < A.base.k a j := by
  simp [ResolutionAtlas.activeSet]

theorem mem_face {s : ℝ} {a : A.base.ι} {j : Fin B.d} :
    j ∈ A.face r s a ↔ 0 < A.base.k a j ∧ A.row r a j = s := by
  rw [face,Finset.mem_filter,A.active_iff]

theorem chart_le {a : A.base.ι} {j : Fin B.d} (h : 0 < A.base.k a j) :
    A.chart r a ≤ A.row r a j :=
  Finset.inf'_le _ ((A.active_iff a j).mpr h)

theorem chart_witness (a : A.base.ι) :
    ∃ j, 0 < A.base.k a j ∧ A.row r a j = A.chart r a := by
  obtain ⟨j,hj,he⟩ := Finset.exists_mem_eq_inf' (A.base.activeSet_nonempty a) (A.row r a)
  exact ⟨j,(A.active_iff a j).mp hj,he.symm⟩

theorem depth_pos (a : A.base.ι) : 0 < A.depth r a := by
  obtain ⟨j,h⟩ := A.chart_witness r a
  exact Finset.card_pos.mpr ⟨j,(A.mem_face r).mpr h⟩

theorem lam_le_chart (a : A.base.ι) : A.lam r ≤ A.chart r a :=
  Finset.inf'_le _ (Finset.mem_univ a)

theorem lam_le {a : A.base.ι} {j : Fin B.d} (h : 0 < A.base.k a j) :
    A.lam r ≤ A.row r a j :=
  (A.lam_le_chart r a).trans (A.chart_le r h)

theorem witness : ∃ a j, 0 < A.base.k a j ∧ A.row r a j = A.lam r := by
  obtain ⟨a,_,ha⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (A.chart r)
  obtain ⟨j,hj,he⟩ := A.chart_witness r a
  exact ⟨a,j,hj,he.trans ha.symm⟩

theorem order_nonneg (hr : 0 ≤ r) (a : A.base.ι) (j : Fin B.d) :
    0 ≤ A.order r a j :=
  add_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun i _ =>
    mul_nonneg (hr i) (Nat.cast_nonneg _))

theorem chart_pos (hr : 0 ≤ r) (a : A.base.ι) : 0 < A.chart r a := by
  obtain ⟨j,hj,he⟩ := A.chart_witness r a
  rw [← he,row]
  exact div_pos (add_pos_of_nonneg_of_pos (A.order_nonneg r hr a j) one_pos) (by positivity)

theorem lam_pos (hr : 0 ≤ r) : 0 < A.lam r := by
  obtain ⟨a,_,ha⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (A.chart r)
  exact (A.chart_pos r hr a).trans_eq ha.symm

theorem le_lam_iff {s : ℝ} :
    s ≤ A.lam r ↔ ∀ a j, 0 < A.base.k a j → s ≤ A.row r a j := by
  obtain ⟨a,j,h,h'⟩ := A.witness r
  exact ⟨fun hl _ _ hk => hl.trans (A.lam_le r hk),fun H => (H a j h).trans_eq h'⟩

theorem lt_lam_iff {s : ℝ} :
    s < A.lam r ↔ ∀ a j, 0 < A.base.k a j → s < A.row r a j := by
  obtain ⟨a,j,h,h'⟩ := A.witness r
  exact ⟨fun hl _ _ hk => hl.trans_le (A.lam_le r hk),fun H => (H a j h).trans_eq h'⟩

theorem face_le (a : A.base.ι) : (A.face r (A.lam r) a).card ≤ A.mult r :=
  Finset.le_sup (f := fun a => (A.face r (A.lam r) a).card) (Finset.mem_univ a)

theorem depth_le {a : A.base.ι} (ha : A.chart r a = A.lam r) : A.depth r a ≤ A.mult r := by
  rw [depth,ha]
  exact A.face_le r a

theorem mult_pos : 0 < A.mult r := by
  obtain ⟨a,_,ha⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (A.chart r)
  exact (A.depth_pos r a).trans_le (A.depth_le r ha.symm)

theorem essential : ∃ a, A.chart r a = A.lam r ∧ A.depth r a = A.mult r := by
  obtain ⟨a,_,he⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun a => (A.face r (A.lam r) a).card)
  have hp : 0 < (A.face r (A.lam r) a).card := (A.mult_pos r).trans_eq he
  obtain ⟨j,hj⟩ := Finset.card_pos.mp hp
  obtain ⟨hk,ht⟩ := (A.mem_face r).mp hj
  have hc := ((A.chart_le r hk).trans_eq ht).antisymm (A.lam_le_chart r a)
  exact ⟨a,hc,by rw [depth,hc]; exact he.symm⟩

theorem mult_le_dim : A.mult r ≤ B.d := by
  obtain ⟨a,_,ha⟩ := A.essential r
  rw [← ha,depth]
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)

/-- Halfspace test with a separate check on the strata on which
each family of equalities holds. Empty faces are ignored, so t
may be an arbitrary real number. -/
def Passes (s t : ℝ) : Prop :=
  (∀ a j, 0 < A.base.k a j → s ≤ A.row r a j) ∧
    ∀ a, 0 < (A.face r s a).card → ((A.face r s a).card : ℝ) < t

theorem passes_iff {s t : ℝ} :
    A.Passes r s t ↔ s < A.lam r ∨ s = A.lam r ∧ (A.mult r : ℝ) < t := by
  rw [Passes,← A.le_lam_iff]
  constructor
  · rintro ⟨hs,ht⟩
    rcases hs.lt_or_eq with h|h
    · exact .inl h
    subst s
    obtain ⟨a,hc,ha⟩ := A.essential r
    rw [depth,hc] at ha
    refine .inr ⟨rfl,?_⟩
    rw [← ha]
    exact ht a ((A.mult_pos r).trans_eq ha.symm)
  · rintro (h|⟨rfl,h⟩)
    · refine ⟨h.le,fun a ha => ?_⟩
      obtain ⟨j,hj⟩ := Finset.card_pos.mp ha
      obtain ⟨hk,he⟩ := (A.mem_face r).mp hj
      exact False.elim (((A.lt_lam_iff r).mp h a j hk).ne he.symm)
    exact ⟨le_rfl,fun a _ => lt_of_le_of_lt (Nat.cast_le.mpr (A.face_le r a)) h⟩

/-- With no logarithmic credit every halfspace must be strict.
At a boundary the correction is at least one. -/
theorem passes_zero {s : ℝ} :
    A.Passes r s 0 ↔ ∀ a j, 0 < A.base.k a j → s < A.row r a j := by
  rw [A.passes_iff,← A.lt_lam_iff]
  simp

/-- The coefficients of the hyperplanes are rational even though the
model parameters, likelihoods and chart maps can be real analytic. -/
theorem rational_row (a : A.base.ι) (j : Fin B.d) :
    ∃ (b : ℚ) (v : J → ℚ), ∀ x, A.row x a j = b + ∑ i, x i * (v i : ℝ) := by
  refine ⟨((A.base.h a j : ℚ) + 1) / (2 * A.base.k a j),
    fun i => ((A.factors i).order a j : ℚ) / (2 * A.base.k a j),fun x => ?_⟩
  rw [row,order,add_right_comm,add_div,Finset.sum_div]
  push_cast
  simp only [mul_div_assoc]

theorem row_mono {x y : J → ℝ} (h : x ≤ y) (a : A.base.ι) (j : Fin B.d) :
    A.row x a j ≤ A.row y a j := by
  unfold row order
  exact div_le_div_of_nonneg_right (by
    gcongr with i _
    exact h i) (by positivity)

theorem monotone : Monotone A.lam := fun x y h =>
  (A.le_lam_iff y).mpr fun a j hk => (A.lam_le x hk).trans (A.row_mono h a j)

theorem row_combination (x y : J → ℝ) {b c : ℝ} (h : b + c = 1)
    (a : A.base.ι) (j : Fin B.d) :
    A.row (b • x + c • y) a j = b * A.row x a j + c * A.row y a j := by
  obtain ⟨d,v,he⟩ := A.rational_row a j
  simp only [he,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,Finset.sum_add_distrib,
    mul_add,Finset.mul_sum,mul_assoc]
  linear_combination -(d : ℝ) * h

/-- Joint concavity in every mark. -/
theorem concave : ConcaveOn ℝ univ A.lam := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ b c hb hc h
  refine (A.le_lam_iff _).mpr fun a j hk => ?_
  rw [A.row_combination x y h a j,smul_eq_mul,smul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (A.lam_le x hk) hb)
    (mul_le_mul_of_nonneg_left (A.lam_le y hk) hc)

theorem continuous_lam : Continuous A.lam := by
  refine Continuous.finset_inf'_apply (f := fun a x => A.chart x a) Finset.univ_nonempty
    fun a _ => ?_
  refine Continuous.finset_inf'_apply (f := fun j x => A.row x a j)
    (A.base.activeSet_nonempty a) fun j _ => ?_
  obtain ⟨b,v,h⟩ := A.rational_row a j
  simp only [h]
  fun_prop

/-- Only ties at the point can occur at sufficiently close parameters.
In particular multiplicity can jump up at a wall. -/
theorem upper : ∀ᶠ y in 𝓝 r, A.mult y ≤ A.mult r := by
  have H (a : A.base.ι) (j : Fin B.d) :
      ∀ᶠ y in 𝓝 r, A.row y a j = A.lam y → A.row r a j = A.lam r := by
    by_cases h : A.row r a j = A.lam r
    · exact Eventually.of_forall fun _ _ => h
    obtain ⟨b,v,he⟩ := A.rational_row a j
    have hc : Continuous (fun y => A.row y a j) := by simp only [he]; fun_prop
    filter_upwards [(isClosed_eq hc A.continuous_lam).isOpen_compl.mem_nhds h] with y hy
    exact fun e => (hy e).elim
  filter_upwards [eventually_all.mpr fun a => eventually_all.mpr (H a)] with y hy
  refine Finset.sup_le fun a _ => le_trans (Finset.card_le_card ?_) (A.face_le r a)
  intro j hj
  obtain ⟨hk,he⟩ := (A.mem_face y).mp hj
  exact (A.mem_face r).mpr ⟨hk,hy a j he⟩

/-- The lower envelope is affine on a segment precisely when its
endpoints have a tight row in common. -/
theorem affine_iff (x y : J → ℝ) {b c : ℝ} (hb : 0 < b) (hc : 0 < c) (h : b + c = 1) :
    A.lam (b • x + c • y) = b * A.lam x + c * A.lam y ↔
      ∃ a j, j ∈ A.face x (A.lam x) a ∧ j ∈ A.face y (A.lam y) a := by
  constructor
  · intro he
    obtain ⟨a,j,hj,he'⟩ := A.witness (b • x + c • y)
    rw [A.row_combination x y h,he] at he'
    have hx := A.lam_le x hj
    have hy := A.lam_le y hj
    have hx' := mul_le_mul_of_nonneg_left hx hb.le
    have hy' := mul_le_mul_of_nonneg_left hy hc.le
    refine ⟨a,j,(A.mem_face x).mpr ⟨hj,?_⟩,(A.mem_face y).mpr ⟨hj,?_⟩⟩
    · exact (mul_right_injective₀ hb.ne') (by linarith)
    · exact (mul_right_injective₀ hc.ne') (by linarith)
  · rintro ⟨a,j,hx,hy⟩
    obtain ⟨hj,h₁⟩ := (A.mem_face x).mp hx
    obtain ⟨_,h₂⟩ := (A.mem_face y).mp hy
    refine le_antisymm ?_ (A.concave.2 (mem_univ x) (mem_univ y) hb.le hc.le h)
    exact (A.lam_le _ hj).trans_eq (by rw [A.row_combination x y h,h₁,h₂])

section Integer

variable (n : J → ℕ)

theorem row_nat (a : A.base.ι) (j : Fin B.d) :
    A.row (fun i => n i) a j = (A.changed n).ratio a j := by
  change A.row _ a j = ((A.changed n).h a j + (1 : ℝ)) / (2 * A.base.k a j)
  rw [row,order,A.changed_order]
  push_cast
  rfl

theorem chart_nat (a : A.base.ι) :
    A.chart (fun i => n i) a = (A.changed n).chartRlct a := by
  rw [chart,(A.changed n).chartRlct_eq_inf' a,funext (A.row_nat n a)]
  rfl

theorem lam_nat : A.lam (fun i => n i) = (A.changed n).rlct := by
  rw [lam,funext (A.chart_nat n)]
  rfl

theorem depth_nat (a : A.base.ι) :
    A.depth (fun i => n i) a = (A.changed n).chartMult a := by
  rw [depth,face,A.chart_nat n a,funext (A.row_nat n a),(A.changed n).chartMult_eq_card a,
    (A.changed n).primary_eq_filter a]
  rfl

theorem mult_nat : A.mult (fun i => n i) = (A.changed n).mult := by
  apply le_antisymm
  · obtain ⟨a,hc,he⟩ := A.essential (fun i => n i)
    rw [← he,A.depth_nat]
    rw [A.chart_nat,A.lam_nat] at hc
    exact (A.changed n).chartMult_le_mult hc
  · obtain ⟨a,ha,he⟩ := Finset.exists_mem_eq_sup' (A.changed n).minimalCharts_nonempty
      (A.changed n).chartMult
    rw [ResolutionAtlas.mult,he,← A.depth_nat n a]
    apply A.depth_le
    rw [A.chart_nat n a,A.lam_nat]
    exact (Finset.mem_filter.mp ha).2

variable [IsProbabilityMeasure q]

theorem zero : A.lam 0 = B.lam ∧ A.mult 0 = B.m := by
  have h : (fun i => ((0 : J → ℕ) i : ℝ)) = 0 := by ext; simp
  rw [← h,A.lam_nat,A.mult_nat]
  exact A.at_zero

theorem lower_bound (hr : 0 ≤ r) : B.lam ≤ A.lam r := by
  rw [← A.zero.1]
  exact A.monotone hr

end Integer

end Rati.SLT.Phase.Basin.MarkedAtlas.Family

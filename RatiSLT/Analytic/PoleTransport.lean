/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.Newton
import RatiSLT.Analytic.Refinement
import RatiSLT.Phase.Pooling

/-!
# Logarithmic coefficients in observation coordinates

Each signed coefficient on a finite linear combination of innovations
can be computed before choosing a resolution. The insertion on the
original parameter space is a power of the corresponding linear
combination of centered log likelihoods. This identifies the entire
array of Taylor and inverse-log coefficients on one conull set, not
just a leading empirical limit. The formula commutes with refinements
along measure-preserving statistics, including on repeated observations.
-/

noncomputable section
namespace Rati.SLT.Phase.Basin

open Filter Topology Set Function MeasureTheory ProbabilityTheory Real SingularLearningTheory
open Radial

variable {X Y I : Type*} [MeasurableSpace X] [MeasurableSpace Y] {q : Measure X}
  {ν : Measure Y} {B : Basin q} {A : B.Atlas}

namespace Atlas

/-- The half-power insertion with uniform bounds on a finite
combination and all its chart representatives. -/
def LinearMark (A : B.Atlas) (f : (Fin B.d → ℝ) → ℝ) (z : A.R.ChartFunctions) : Prop :=
  ∃ M D : ℝ, 0 ≤ D ∧ A.Mark (1/2) M D f z ∧ Lip A.R.toResolutionAtlas M z

namespace LinearMark

variable {f g : (Fin B.d → ℝ) → ℝ} {z y : A.R.ChartFunctions}

theorem zero (A : B.Atlas) : A.LinearMark 0 0 := by
  have hl := Lip.zero A.R.toResolutionAtlas
  refine ⟨0, 0, le_rfl, ⟨measurable_zero, continuousOn_const, ?_, ?_, hl.bound⟩, hl⟩
  · simp
  · simp

theorem smul (h : A.LinearMark f z) (t : ℝ) : A.LinearMark (t • f) (t • z) := by
  obtain ⟨M,D,hd,hf,hl⟩ := h
  refine ⟨|t| * M, |t| * D, by positivity, ⟨measurable_const.smul hf.measurable,
    continuousOn_const.smul hf.continuous, ?_, ?_, (hl.smul t).bound⟩, hl.smul t⟩
  · filter_upwards [hf.bounded] with w hw hv
    rw [Pi.smul_apply, smul_eq_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (hw hv) (abs_nonneg _)
  intro α u
  simp only [Pi.smul_apply, ContinuousMap.smul_apply, smul_eq_mul, hf.pullback]
  ring

theorem add (h : A.LinearMark f z) (k : A.LinearMark g y) :
    A.LinearMark (f + g) (z + y) := by
  obtain ⟨M,D,hd,hf,hl⟩ := h
  obtain ⟨N,C,hc,hg,hm⟩ := k
  refine ⟨_, D+C, add_nonneg hd hc, ⟨hf.measurable.add hg.measurable,
    hf.continuous.add hg.continuous, ?_, ?_, (hl.add hm).bound⟩, hl.add hm⟩
  · filter_upwards [hf.bounded, hg.bounded] with w hw hw' hv
    exact (abs_add_le _ _).trans (add_le_add (hw hv) (hw' hv))
  intro α u
  simp only [Pi.add_apply, ContinuousMap.add_apply, hf.pullback, hg.pullback, mul_add]

theorem sum {ι : Type*} (s : Finset ι) (f : ι → (Fin B.d → ℝ) → ℝ)
    (z : ι → A.R.ChartFunctions) (h : ∀ i, A.LinearMark (f i) (z i)) :
    A.LinearMark (∑ i ∈ s, f i) (∑ i ∈ s, z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero A
  | @insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi]; exact (h i).add ih

theorem powers (h : A.LinearMark f z) (j : ℕ) :
    ∃ M D : ℝ, 0 ≤ D ∧ A.Mark (j/2) M D (f^j) (z^j) := by
  obtain ⟨M,D,hd,hf,_⟩ := h
  induction j with
  | zero =>
    refine ⟨1,1,zero_le_one,?_⟩
    simpa using A.unit
  | succ j ih =>
    obtain ⟨W,H,hh,he⟩ := ih
    refine ⟨2 * W * M, H * D, mul_nonneg hh hd, ?_⟩
    rw [Nat.cast_succ, add_div, pow_succ, pow_succ]
    exact he.mul hf (by positivity) (by positivity) hh

variable [IsProbabilityMeasure q]

theorem formula (h : A.LinearMark f z) (j r : ℕ) :
    A.powerPole j r z = B.momentPole (j/2) (f^j) r := by
  obtain ⟨M,D,hd,he⟩ := h.powers j
  obtain ⟨L,_,_,_,hl⟩ := h
  obtain ⟨_,_,hp⟩ := Lip.power A.R.toResolutionAtlas L j
  exact he.pole_eq (by positivity) hd (hp _ hl) r

end LinearMark

variable [IsProbabilityMeasure q]

theorem linearMark_ae (A : B.Atlas) :
    ∀ᵐ x ∂q, A.LinearMark (B.centeredLog x) (A.innovation x) := by
  filter_upwards [A.mark_ae, A.innovation_regular] with x hx hl
  obtain ⟨M,D,hd,he⟩ := hx
  obtain ⟨m,hm⟩ := hl
  exact ⟨m,D,hd,⟨he.measurable, he.continuous, he.bounded, he.pullback, hm.bound⟩, hm⟩

end Atlas

variable [IsProbabilityMeasure q] {n : ℕ}

/-- Each power is evaluated on one signed measure of observations.
No atlas, Gaussian limit or training process enters this expression. -/
def scorePole (B : Basin q) (x : Fin n → X) (v : Fin n → ℝ) (j r : ℕ) :=
  B.momentPole (j/2) ((∑ i, v i • B.centeredLog (x i))^j) r

theorem Atlas.scorePole {x : Fin n → X}
    (hx : ∀ i, A.LinearMark (B.centeredLog (x i)) (A.innovation (x i)))
    (v : Fin n → ℝ) (j r : ℕ) :
    A.powerPole j r (∑ i, v i • A.innovation (x i)) = B.scorePole x v j r :=
  (LinearMark.sum Finset.univ _ _ (fun i => (hx i).smul (v i))).formula j r

namespace Refinement

variable (R : Refinement q ν) [IsProbabilityMeasure ν]

omit [IsProbabilityMeasure q] [IsProbabilityMeasure ν] in
theorem moment (B : Basin q) (p t : ℝ) (f : (Fin B.d → ℝ) → ℝ) :
    (R.basin B).moment p t f = B.moment p t f := by
  simp only [Basin.moment, basin, R.excess]
  rfl

omit [IsProbabilityMeasure q] [IsProbabilityMeasure ν] in
theorem momentPole (B : Basin q) (p : ℝ) (f : (Fin B.d → ℝ) → ℝ) (r : ℕ) :
    (R.basin B).momentPole p f r = B.momentPole p f r := by
  simp only [Basin.momentPole, R.moment]
  rfl

omit [IsProbabilityMeasure q] [IsProbabilityMeasure ν] in
theorem scorePole (B : Basin q) {x : Fin n → Y} (hx : ∀ i, 0 < R.weight (x i))
    (v : Fin n → ℝ) (j r : ℕ) :
    (R.basin B).scorePole x v j r = B.scorePole (R.read ∘ x) v j r := by
  have he (i) : (R.basin B).centeredLog (x i) = B.centeredLog (R.read (x i)) :=
    funext (R.centered B (hx i))
  simp only [Basin.scorePole, he, comp_apply]
  exact R.momentPole B _ _ r

end Refinement

namespace Mixed

variable [Fintype I] {D : I → Basin q} {c : I → ℝ} {g : I → ℕ}
  {j r : ℕ} {A A' : ∀ i, (D i).Atlas}

/-- Intrinsic coefficient of a signed sum with arbitrary multiplicity delays. -/
def observed (D : I → Basin q) (c : I → ℝ) (g : I → ℕ) (j r : ℕ)
    (x : Fin n → X) (v : Fin n → ℝ) :=
  ∑ i, c i / j.factorial * if g i ≤ r then (D i).scorePole x v j (r-g i) else 0

/-- A common set of admissible observation letters for the chosen charts. -/
def admissible (A : ∀ i, (D i).Atlas) :=
  {x | ∀ i, (A i).LinearMark ((D i).centeredLog x) ((A i).innovation x)}

omit [Fintype I] in
theorem admissible_ae [Countable I] (A : ∀ i, (D i).Atlas) : admissible A ∈ ae q :=
  ae_all_iff.mpr fun i => (A i).linearMark_ae

theorem observed_eq (c : I → ℝ) (g : I → ℕ) (j r : ℕ) {x : Fin n → X}
    (hx : ∀ l, x l ∈ admissible A) (v : Fin n → ℝ) :
    observed D c g j r x v = entry A c g j r (∑ l, v l • innovations A (x l)) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Atlas.shiftedPole, Finset.sum_apply, Pi.smul_apply, innovations]
  rw [Atlas.scorePole (A := A i) (fun l => hx l i)]

/-- In the zero test one may use the original parameter integrals.
All powers, all delays and all readouts use the same admissible set. -/
theorem vanishes_observed :
    Vanishes A c g j r ↔ ∃ V ∈ ae q, ∀ (n : ℕ) (x : Fin n → X), (∀ l, x l ∈ V) →
      ∀ v : Fin n → ℝ, observed D c g j r x v = 0 := by
  constructor
  · rintro ⟨V, hV, hv⟩
    refine ⟨V ∩ admissible A, inter_mem hV (admissible_ae A), fun n x hx v => ?_⟩
    rw [observed_eq _ _ _ _ (A := A) (fun l => (hx l).2)]
    exact hv n x (fun l => (hx l).1) v
  rintro ⟨V,hV,hv⟩
  refine ⟨V ∩ admissible A, inter_mem hV (admissible_ae A), fun n x hx v => ?_⟩
  rw [← observed_eq _ _ _ _ (A := A) (fun l => (hx l).2)]
  exact hv n x (fun l => (hx l).1) v

theorem vanishes_intrinsic : Vanishes A c g j r ↔ Vanishes A' c g j r := by
  rw [vanishes_observed, vanishes_observed]

/-- The full Newton diagram, including which subleading rows survive,
is independent of the resolutions, without a choice of iid sequence. -/
theorem points_intrinsic : Newton.points A c g = Newton.points A' c g := by
  ext p
  exact not_congr vanishes_intrinsic

theorem corners_intrinsic : Newton.corners A c g = Newton.corners A' c g := by
  simp only [Newton.corners, Newton.face, points_intrinsic (A := A) (A' := A')]

/-- For atoms no conull exceptional set can remove the tested
direction, even if an observation occurs several times. -/
theorem atomic (hv : Vanishes A c g j r) {x : Fin n → X}
    (hx : ∀ i, q {x i} ≠ 0) (v : Fin n → ℝ) : observed D c g j r x v = 0 := by
  obtain ⟨V,hV,h⟩ := vanishes_observed.mp hv
  refine h n x (fun i => ?_) v
  exact of_not_not fun he => hx i (measure_mono_null
    (singleton_subset_iff.mpr he) (mem_ae_iff.mp hV))

variable [IsProbabilityMeasure ν]

omit [IsProbabilityMeasure q] [IsProbabilityMeasure ν] in
/-- Observations may be shared by basins in different ways. This
formula applies even if each basin uses a different sufficient statistic. -/
theorem refined (R : I → Refinement q ν) (D : I → Basin q)
    (c : I → ℝ) (g : I → ℕ) (j r : ℕ) {x : Fin n → Y}
    (hx : ∀ i l, 0 < (R i).weight (x l)) (v : Fin n → ℝ) :
    observed (fun i => (R i).basin (D i)) c g j r x v =
      ∑ i, c i / j.factorial *
        if g i ≤ r then (D i).scorePole ((R i).read ∘ x) v j (r-g i) else 0 := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(R i).scorePole _ (hx i)]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Xs : ℕ → Ω → X} {Ys : ℕ → Ω → Y}

/-- The normalized empirical signed insertion at one sample size. -/
def statistic (D : I → Basin q) (c : I → ℝ) (g : I → ℕ) (j r : ℕ)
    (Xs : ℕ → Ω → X) (n : ℕ) (ω : Ω) :=
  observed D c g j r (fun i : Fin n => Xs i ω) (fun _ => (√n)⁻¹)

omit [IsProbabilityMeasure P] in
/-- A single conull event works for all sample sizes and the entire
array, without any limit in n. -/
theorem empirical_coefficients (A : ∀ i, (D i).Atlas) (hiid : IsIIDSample q Xs P) :
    ∀ᵐ ω ∂P, ∀ n c g j r,
      statistic D c g j r Xs n ω = entry A c g j r (fields A Xs n ω) := by
  have hh : ∀ᵐ ω ∂P, ∀ k, Xs k ω ∈ admissible A := ae_all_iff.mpr fun k =>
    (hiid.measurePreserving k).quasiMeasurePreserving.ae (admissible_ae A)
  filter_upwards [hh] with ω hω n c g j r
  have he := observed_eq c g j r (A := A) (x := fun i : Fin n => Xs i ω)
    (fun i => hω i) (fun _ => (√n)⁻¹)
  rw [← Finset.smul_sum, Fin.sum_univ_eq_sum_range (fun i => innovations A (Xs i ω))] at he
  rw [fields_eq]
  exact he

/-- It suffices to check the unweighted empirical insertions at each
sample size. This also tests span identities at negative real weights. -/
theorem vanishes_statistic (hiid : IsIIDSample q Xs P) :
    Vanishes A c g j r ↔ ∀ n, ∀ᵐ ω ∂P, statistic D c g j r Xs n ω = 0 := by
  obtain ⟨μ,_,h⟩ := chart_law A hiid
  rw [vanishes_iff h hiid]
  have he := h.exact_iff hiid ((chartCover A).closed_preimage
    (regular_entry A c g j r) (isClosed_singleton (x := (0:ℝ))))
  simp only [mem_preimage, mem_singleton_iff] at he
  rw [he]
  refine forall_congr' fun n => eventually_congr ?_
  filter_upwards [empirical_coefficients A hiid] with ω hω
  rw [hω n c g j r]

omit [IsProbabilityMeasure q] [IsProbabilityMeasure ν] [IsProbabilityMeasure P] in
theorem common_statistic (R : Refinement q ν) (D : I → Basin q)
    (hiid : IsIIDSample ν Ys P) :
    ∀ᵐ ω ∂P, ∀ n c g j r, statistic (fun i => R.basin (D i)) c g j r Ys n ω =
      statistic D c g j r (fun k => R.read ∘ Ys k) n ω := by
  have hh : ∀ᵐ ω ∂P, ∀ k, 0 < R.weight (Ys k ω) := ae_all_iff.mpr fun k =>
    (hiid.measurePreserving k).quasiMeasurePreserving.ae R.pos
  filter_upwards [hh] with ω hω n c g j r
  exact refined (fun _ => R) D c g j r (x := fun i : Fin n => Ys i ω)
    (fun _ i => hω i) (fun _ => (√n)⁻¹)

/-- Extra observations with parameter-independent conditional density
cannot alter any signed zero test when all basins share the refinement. -/
theorem common_iff (R : Refinement q ν) (F : ∀ i, (R.basin (D i)).Atlas)
    (hiid : IsIIDSample ν Ys P) : Vanishes F c g j r ↔ Vanishes A c g j r := by
  rw [vanishes_statistic hiid, vanishes_statistic (R.iid hiid)]
  refine forall_congr' fun n => eventually_congr ?_
  filter_upwards [common_statistic R D hiid] with ω hω
  rw [hω n c g j r]

theorem common_corners (R : Refinement q ν) (F : ∀ i, (R.basin (D i)).Atlas)
    (hiid : IsIIDSample ν Ys P) : Newton.corners F c g = Newton.corners A c g := by
  have he : Newton.points F c g = Newton.points A c g := by
    ext p
    exact not_congr (common_iff R F hiid)
  simp only [Newton.corners, Newton.face, he]

section Coordinates

variable {K J : Type*} {f : K → X → ℝ} {T : (K → ℝ) → ChartSpace A}

/-- A family of coordinate statistics suffices for the signed evidence
if it recovers the coefficient array on all finite data directions.
Continuity is required only of the recovered real coefficients. -/
structure Represents (A : ∀ i, (D i).Atlas) (c : I → ℝ) (g : I → ℕ)
    (f : K → X → ℝ) (T : (K → ℝ) → ChartSpace A) : Prop where
  continuous : ∀ j r, Continuous (entry A c g j r ∘ T)
  recover : ∃ V ∈ ae q, ∀ n (x : Fin n → X), (∀ l, x l ∈ V) → ∀ v : Fin n → ℝ,
    ∀ j r, observed D c g j r x v =
      entry A c g j r (T fun k => ∑ l, v l * f k (x l))

namespace Represents

variable (hr : Represents A c g f T)

include hr

omit [IsProbabilityMeasure P] in
theorem coefficients (hiid : IsIIDSample q Xs P) :
    ∀ᵐ ω ∂P, ∀ n j r, entry A c g j r (fields A Xs n ω) =
      entry A c g j r (T (Pool.fluctuation f Xs n ω)) := by
  obtain ⟨V, hv, hr⟩ := hr.recover
  have hx : ∀ᵐ ω ∂P, ∀ i, Xs i ω ∈ V := ae_all_iff.mpr fun i =>
    (hiid.measurePreserving i).quasiMeasurePreserving.ae hv
  filter_upwards [hx, empirical_coefficients A hiid] with ω hω he n j r
  rw [← he, statistic, hr n _ (fun i => hω i)]
  congr 2
  funext k
  rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun i => f k (Xs i ω))]
  rfl

omit [IsProbabilityMeasure q] in
theorem continuous_scores (α w ϱ σ : J → ℝ) :
    Continuous (Newton.scores A c g α w ϱ σ ∘ T) := by
  exact continuous_pi fun t =>
    (continuous_finsetSum (Finset.range (depth (α t) (ϱ t) + 1)) fun j _ =>
      continuous_finsetSum (Finset.range (width D g)) fun r _ =>
        (hr.continuous j r).const_mul
          (if α t * j + r = ϱ t then w t ^ j else 0)).const_mul (σ t)

/-- Transfer *the joint law*, including signs and amplitudes, through
any coordinate representation and any identified weak limit of its
scaled sums. No regularity of T outside the coefficients is used. -/
theorem joint_law [Finite K] [Finite J] (hiid : IsIIDSample q Xs P)
    {μ : Measure (ChartSpace A)} [IsProbabilityMeasure μ] (h : ChartLaw A Xs P μ)
    {Q : Measure (K → ℝ)} [IsProbabilityMeasure Q]
    (ht : TendstoInDistribution (Pool.fluctuation f Xs) atTop id (fun _ => P) Q)
    (α w ϱ σ : J → ℝ) :
    μ.map (Newton.scores A c g α w ϱ σ) = Q.map (Newton.scores A c g α w ϱ σ ∘ T) := by
  let := Fintype.ofFinite K
  let := Fintype.ofFinite J
  have hc := h.map_regular hiid (Newton.regular_scores A c g α w ϱ σ)
  have hp := ht.continuous_comp (hr.continuous_scores α w ϱ σ)
  refine tendstoInDistribution_unique _ hc (hp.congr (fun n => ?_) EventuallyEq.rfl)
  filter_upwards [hr.coefficients hiid] with ω hω
  funext t
  simp only [comp_apply, Newton.scores, band, hω]

end Represents

end Coordinates

end Mixed

end Rati.SLT.Phase.Basin

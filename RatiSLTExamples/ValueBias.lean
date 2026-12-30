/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Values.OntologySplitting
import RatiSLT.Phase.Risk
import RatiSLTExamples.NormalCrossing
import SLT.MeasureTheory.Measure.WithDensityPi
import SLT.VolumeScaling.MonomialReadOff

/-!
# Value and bias coordinates in a singular likelihood

On a cube with at least two coordinates, the observed signal is
`∏ᵢ wᵢ^(kᵢ+1)`. A value coordinate can be confounded with bias through
their product. Increasing any of the even vanishing orders of the prior
can remove a pole contributor or move the leading pole altogether.

The proofs below give all local Watanabe inputs, including for
cost-weighted priors, and an exact reflection argument for preference
ambiguity. The optional applications in `ValueLearning` use resolution.
-/

noncomputable section

namespace Rati.SLT.NormalCrossing

open Phase Signal Filter MeasureTheory Real Set SingularLearningTheory Topology

namespace Monomial

variable {d : ℕ}

def signal (k : Fin (d + 2) → ℕ) (w : Fin (d + 2) → ℝ) : ℝ :=
  ∏ i, w i ^ (k i + 1)

def density (r : Fin (d + 2) → ℕ) (w : Fin (d + 2) → ℝ) : ℝ :=
  ∏ i, (w i ^ 2) ^ r i

variable (k r t : Fin (d + 2) → ℕ)

theorem signal_const (a : ℕ) : signal (d := d) (fun _ => a) =
    fun w => product d w ^ (a + 1) := by
  funext w
  simp only [signal, product, Finset.prod_pow]

theorem density_const (a : ℕ) : density (d := d) (fun _ => a) = weight (product d) a := by
  funext w
  simp only [density, product, weight, Finset.prod_pow]

theorem density_mul : density t * density r = density (t + r) := by
  funext w
  simp only [Pi.mul_apply, density, Pi.add_apply, pow_add, Finset.prod_mul_distrib]

theorem density_nonneg (w : Fin (d + 2) → ℝ) : 0 ≤ density r w :=
  Finset.prod_nonneg fun _ _ => pow_nonneg (sq_nonneg _) _

theorem signal_zero_iff (w : Fin (d + 2) → ℝ) :
    signal k w = 0 ↔ ∃ i, w i = 0 := by simp [signal, Finset.prod_eq_zero_iff]

private theorem projection (i : Fin (d + 2)) (w : Fin (d + 2) → ℝ) :
    AnalyticAt ℝ (fun x => x i) w :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 2) => ℝ) i).analyticAt w

theorem signal_geometry : Geometry (signal k) (cube d) 0 where
  analytic w _ := Finset.analyticAt_fun_prod _ fun i _ => (projection i w).fun_pow _
  nontrivial := ⟨fun _ => 1, by simp [signal]⟩
  bounded w hw := by
    rw [signal, Finset.abs_prod]
    refine Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun i _ => ?_
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr (hw i trivial))
  compact := (geometry d).compact
  semi := (geometry d).semi
  mem := (geometry d).mem
  zero := (signal_zero_iff k 0).mpr ⟨0, rfl⟩

theorem density_analytic : AnalyticOnNhd ℝ (density r) univ :=
  fun w _ => Finset.analyticAt_fun_prod _ fun i _ => ((projection i w).fun_pow 2).fun_pow _

theorem density_prior : FundamentalConditionII (density r) (cube d) where
  semianalytic := (geometry d).semi
  factor := ⟨univ, isOpen_univ, subset_univ _, fun _ => 1, density r, fun _ _ => one_pos,
    contDiffOn_const, fun w _ => density_nonneg r w, density_analytic r,
    fun _ _ => (one_mul _).symm⟩

theorem density_germ (w : Fin (d + 2) → ℝ) : ¬ density r =ᶠ[𝓝 w] 0 := by
  intro h
  have he := congrFun ((density_analytic r).eq_of_eventuallyEq analyticOnNhd_const h)
    (fun _ => 1)
  change density r (fun _ => 1) = 0 at he
  simp [density] at he

/-- The candidate pole from one coordinate. -/
def exponent (i : Fin (d + 2)) : ℝ := (1 / 2 + (r i : ℝ)) / (k i + 1 : ℝ)

/-- Real log canonical threshold of the full weighted model. -/
def lam := Finset.univ.inf' Finset.univ_nonempty (exponent k r)

open scoped Classical in
/-- The coordinates which contribute to the leading pole. -/
def critical := Finset.univ.filter fun i => exponent k r i = lam k r

theorem mem_critical {i : Fin (d + 2)} :
    i ∈ critical k r ↔ exponent k r i = lam k r := by simp [critical]

theorem lam_le (i : Fin (d + 2)) : lam k r ≤ exponent k r i :=
  Finset.inf'_le _ (Finset.mem_univ _)

theorem critical_nonempty : (critical k r).Nonempty := by
  obtain ⟨i, _, he⟩ := Finset.univ.exists_mem_eq_inf' Finset.univ_nonempty (exponent k r)
  exact ⟨i, (mem_critical k r).mpr he.symm⟩

theorem lam_pos : 0 < lam k r := by
  obtain ⟨i, hi⟩ := critical_nonempty k r
  rw [← (mem_critical k r).mp hi, exponent]
  positivity

private theorem rpow_eq (x : ℝ) (a : ℕ) :
    |x| ^ (2 * (a : ℝ)) = (x ^ 2) ^ a := by
  rw [← Nat.cast_ofNat (n := 2), ← Nat.cast_mul, Real.rpow_natCast, pow_mul,
    sq_abs]

theorem volume_exponents :
    HasLLCExponentsOn (priorMeasure (density r) univ) (cube d)
      (fun w => signal k w ^ 2) (lam k r) ((critical k r).card : ℝ) := by
  have he (i) : (2 * (r i : ℝ) + 1) / (2 * ((k i + 1 : ℕ) : ℝ)) = exponent k r i := by
    rw [exponent, Nat.cast_add, Nat.cast_one]
    field_simp
    ring
  obtain ⟨i, hi⟩ := critical_nonempty k r
  have ht := hasLLCExponentsOn_weighted_monomial (fun j => k j + 1)
    (fun j => 2 * (r j : ℝ)) (fun _ => by omega) (fun _ => by positivity)
    (lam := lam k r) (fun j => (lam_le k r j).trans_eq (he j).symm)
    ⟨i, (he i).trans ((mem_critical k r).mp hi)⟩
  rw [Measure.pi_withDensity_abs_rpow] at ht
  have hs (w : Fin (d + 2) → ℝ) : (∏ j, |w j| ^ (2 * ((k j + 1 : ℕ) : ℝ))) =
      signal k w ^ 2 := by
    rw [signal, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [rpow_eq, ← pow_mul, Nat.mul_comm, pow_mul]
  simp only [hs, he] at ht
  simpa only [rpow_eq, priorMeasure, Measure.restrict_univ, cube, density, critical]
    using ht

def model : Model where
  d := d + 2
  u := signal k
  W := cube d
  w₀ := 0
  φ := density r
  lam := lam k r
  m := (critical k r).card
  geometry := signal_geometry k
  prior := density_prior r
  germ w _ := density_germ r w
  scaling := volume_exponents k r

/-- The cost has an independent even vanishing order in each coordinate. -/
def tilt (c : ℝ) : ((model k r).basin c).Tilt where
  cost := density t
  nonneg w _ := density_nonneg t w
  lam := lam k (t + r)
  m := (critical k (t + r)).card
  prior := by
    change FundamentalConditionII (density t * density r) (cube d)
    rw [density_mul]
    exact density_prior _
  zeroSet := by
    change ZeroSetConditions (excessLoss q (p (signal k) c) 0) (density t * density r) (cube d)
    rw [density_mul]
    exact ((model k (t + r)).basin c).zeroSet
  exponents := by
    change HasLLCExponentsOn (priorMeasure (density t * density r) univ) _ _ _ _
    rw [density_mul]
    exact ((model k (t + r)).basin c).exponents

/-- The same geometry is available with a distinct reference on each
observed sign, for genuine equal-loss conflicts. -/
def biasedTilt {δ : Bool → ℝ} (hδ : ∀ b, 0 < δ b) :
    ((model k r).biased hδ).Tilt where
  cost := density t
  nonneg w _ := density_nonneg t w
  lam := lam k (t + r)
  m := (critical k (t + r)).card
  prior := (tilt k r t 1).prior
  zeroSet := by
    change ZeroSetConditions (excessLoss q (conditional (signal k) δ) 0)
      (density t * density r) (cube d)
    rw [conditional_excess hδ]
    exact (tilt k r t 1).zeroSet
  exponents := by
    change HasLLCExponentsOn _ _ (excessLoss q (conditional (signal k) δ) 0) _ _
    rw [conditional_excess hδ]
    exact (tilt k r t 1).exponents


/-! ## Which coordinates affect the risk exponent? -/

theorem exponent_le (i : Fin (d + 2)) : exponent k r i ≤ exponent k (t + r) i := by
  simp only [exponent, Pi.add_apply, Nat.cast_add]
  exact div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) (t i)])
    (by positivity)

theorem exponent_eq_iff (i : Fin (d + 2)) :
    exponent k (t + r) i = exponent k r i ↔ t i = 0 := by
  have hp : (k i : ℝ) + 1 ≠ 0 := by positivity
  simp [exponent, div_left_inj₀ hp]

theorem lam_mono : lam k r ≤ lam k (t + r) := by
  obtain ⟨i, hi⟩ := critical_nonempty k (t + r)
  exact ((lam_le k r i).trans (exponent_le k r t i)).trans_eq
    ((mem_critical _ _).mp hi)

/-- The power of the sample size changes exactly when the cost touches
*every* coordinate responsible for the original threshold. -/
theorem lam_lt_iff :
    lam k r < lam k (t + r) ↔ ∀ i ∈ critical k r, 0 < t i := by
  constructor
  · intro h i hi
    refine Nat.pos_of_ne_zero fun he => h.not_ge ?_
    exact (lam_le k (t + r) i).trans_eq
      (((exponent_eq_iff k r t i).mpr he).trans ((mem_critical _ _).mp hi))
  intro h
  obtain ⟨i, hi⟩ := critical_nonempty k (t + r)
  rw [← (mem_critical _ _).mp hi]
  by_cases hm : i ∈ critical k r
  · exact (lam_le k r i).trans_lt ((exponent_le k r t i).lt_of_ne fun he =>
      (h i hm).ne' ((exponent_eq_iff k r t i).mp he.symm))
  · exact ((lam_le k r i).lt_of_ne fun he =>
      hm ((mem_critical _ _).mpr he.symm)).trans_le (exponent_le k r t i)

/-- If the power stays the same, the surviving multiplicity is the
number of untouched critical coordinates. -/
theorem critical_eq_filter (h : lam k (t + r) = lam k r) :
    critical k (t + r) = (critical k r).filter fun i => t i = 0 := by
  ext i
  rw [mem_critical, h, Finset.mem_filter, mem_critical, ← exponent_eq_iff k r t i]
  constructor
  · intro he
    have he' := le_antisymm ((exponent_le k r t i).trans_eq he) (lam_le k r i)
    exact ⟨he', he.trans he'.symm⟩
  · exact fun he => he.2.trans he.1

/-- A moment contracts if and only if it probes at least one leading
coordinate, either by changing the pole or by lowering its order. -/
theorem strict_iff :
    (lam k r < lam k (t + r) ∨ lam k r = lam k (t + r) ∧
      (critical k (t + r)).card < (critical k r).card) ↔
      ∃ i ∈ critical k r, 0 < t i := by
  rcases (lam_mono k r t).lt_or_eq with hl | hl
  · obtain ⟨i, hi⟩ := critical_nonempty k r
    exact iff_of_true (.inl hl) ⟨i, hi, (lam_lt_iff k r t).mp hl i hi⟩
  rw [critical_eq_filter k r t hl.symm, hl, lt_self_iff_false, false_or, eq_self, true_and]
  constructor
  · intro hc
    by_contra! he
    rw [Finset.filter_true_of_mem fun i hi => Nat.eq_zero_of_le_zero (he i hi)] at hc
    exact lt_irrefl _ hc
  · rintro ⟨i, hi, hp⟩
    refine Finset.card_lt_card ⟨Finset.filter_subset _ _, fun he => ?_⟩
    exact hp.ne' (Finset.mem_filter.mp (he hi)).2

/-- A cost supported on a set of coordinates. -/
def onSet (S : Finset (Fin (d + 2))) (a : ℕ) (i : Fin (d + 2)) :=
  if i ∈ S then a else 0

theorem onSet_density (S : Finset (Fin (d + 2))) (a : ℕ) (w : Fin (d + 2) → ℝ) :
    density (onSet S a) w = ((∏ i ∈ S, w i) ^ 2) ^ a := by
  simp only [density, onSet, ← Finset.prod_pow]
  rw [← Finset.prod_subset (Finset.subset_univ S)
    (f := fun i => (w i ^ 2) ^ (if i ∈ S then a else 0)) (by
      intro i _ hi
      simp [hi])]
  exact Finset.prod_congr rfl fun i hi => by simp [hi]

/-- Explicit inverse-logarithm power whenever any critical coordinate
is left out. This includes all proper subsets for uniform powers. -/
theorem partial_cost (S : Finset (Fin (d + 2))) {a : ℕ} (ha : 0 < a)
    (h : ¬ critical k r ⊆ S) :
    lam k (onSet S a + r) = lam k r ∧
      critical k (onSet S a + r) = critical k r \ S := by
  have hl : lam k (onSet S a + r) = lam k r := by
    refine le_antisymm (le_of_not_gt fun he => h ?_) (lam_mono _ _ _)
    intro i hi
    have ht := (lam_lt_iff _ _ _).mp he i hi
    by_contra hn
    simp [onSet, hn] at ht
  refine ⟨hl, ?_⟩
  rw [critical_eq_filter _ _ _ hl]
  ext i
  simp [onSet, ha.ne']

theorem const_exponents (a b : ℕ) :
    lam (d := d) (fun _ => a) (fun _ => b) = (1 / 2 + (b : ℝ)) / (a + 1 : ℝ) ∧
      critical (d := d) (fun _ => a) (fun _ => b) = Finset.univ := by
  obtain ⟨i, hi⟩ := critical_nonempty (d := d) (fun _ => a) (fun _ => b)
  have hl := ((mem_critical _ _).mp hi).symm
  refine ⟨hl, ?_⟩
  ext
  simp [mem_critical, hl, exponent]


/-! ## Exact value ambiguity in the likelihood fibers -/

open Rati.Values

/-- The nuisance parameter that multiplies the powered value coordinate. -/
def bias (i : Fin (d + 2)) (w : Fin (d + 2) → ℝ) :=
  ∏ j ∈ Finset.univ.erase i, w j ^ (k j + 1)

theorem value_bias (i : Fin (d + 2)) (w : Fin (d + 2) → ℝ) :
    signal k w = w i ^ (k i + 1) * bias k i w :=
  (Finset.mul_prod_erase _ (fun j => w j ^ (k j + 1)) (Finset.mem_univ i)).symm

theorem signal_mul (u w : Fin (d + 2) → ℝ) :
    signal k (u * w) = signal k u * signal k w := by
  simp [signal, mul_pow, Finset.prod_mul_distrib]

theorem signal_abs (w : Fin (d + 2) → ℝ) :
    signal k (fun i => |w i|) = |signal k w| := by
  simp [signal, Finset.abs_prod, abs_pow]

/-- Observing the whole four-outcome law identifies the signal exactly. -/
theorem likelihood_eq_iff (c : ℝ) (u w : Fin (d + 2) → ℝ) :
    p (signal k) c u = p (signal k) c w ↔ signal k u = signal k w := by
  constructor
  · intro he
    have hh := congrFun he (true, true)
    simpa [p, mul_right_inj' (exp_ne_zero (-c)), div_left_inj₀] using hh
  · intro he
    funext x
    simp only [p, he]

/-- A sign change invisible to every observed outcome. -/
def Symmetry (e : Fin (d + 2) → ℝ) : Prop :=
  (∀ j, |e j| = 1) ∧ signal k e = 1

/-- Some sign symmetry reverses the value coordinate. -/
def Confounded (i : Fin (d + 2)) : Prop :=
  ∃ e, Symmetry k e ∧ e i = -1

theorem confounded_of_even {i : Fin (d + 2)} (hi : Even (k i + 1)) : Confounded k i := by
  let e (j) : ℝ := if j = i then -1 else 1
  refine ⟨e, ⟨fun j => by by_cases h : j = i <;> simp [e, h], ?_⟩, by simp [e]⟩
  refine Finset.prod_eq_one fun j _ => ?_
  by_cases hj : j = i
  · subst j
    simp [e, hi.neg_pow]
  · simp [e, hj]

theorem confounded_of_pair {i j : Fin (d + 2)} (hne : i ≠ j)
    (h : Even ((k i + 1) + (k j + 1))) : Confounded k i := by
  let e (l) : ℝ := if l = i ∨ l = j then -1 else 1
  refine ⟨e, ⟨fun l => by unfold e; split <;> simp, ?_⟩, by simp [e]⟩
  rw [value_bias k i, bias, Finset.prod_eq_single j]
  · simp only [e, true_or, or_true, ite_true, ← pow_add, h.neg_pow, one_pow]
  · intro l hl hlj
    simp [e, (Finset.mem_erase.mp hl).1, hlj]
  · simp [hne.symm]

theorem confounded_const (a : ℕ) (i : Fin (d + 2)) :
    Confounded (fun _ => a) i := by
  obtain ⟨j, hj⟩ := exists_ne i
  exact confounded_of_pair _ hj.symm ⟨a + 1, rfl⟩

private def signs (w : Fin (d + 2) → ℝ) (j : Fin (d + 2)) : ℝ :=
  if w j < 0 then -1 else 1

private theorem abs_signs (w : Fin (d + 2) → ℝ) (j) : |signs w j| = 1 := by
  unfold signs
  split <;> simp

private theorem signs_mul_abs (w : Fin (d + 2) → ℝ) :
    signal k (signs w) * |signal k w| = signal k w := by
  rw [← signal_abs, ← signal_mul]
  congr 1
  funext j
  rw [Pi.mul_apply, signs]
  split
  · next h => simp [abs_of_neg h]
  · next h => simp [abs_of_nonneg (le_of_not_gt h)]

private theorem endpoint (i : Fin (d + 2)) (w : ↥(cube d)) :
    ∃ z : ↥(cube d), signal k z = signal k w ∧ |z.val i| = 1 := by
  obtain ⟨j, hj⟩ := exists_ne i
  let a := |signal k w| ^ (((k j + 1 : ℕ) : ℝ)⁻¹)
  have ha : 0 ≤ a := by unfold a; positivity
  have ha' : a ≤ 1 := Real.rpow_le_one (abs_nonneg _)
    ((signal_geometry k).bounded _ w.property) (by positivity)
  let x (l) : ℝ := if l = j then a else 1
  have hx : signal k x = |signal k w| := by
    rw [signal, Finset.prod_eq_single j]
    · simp only [x, ite_true, a]
      exact Real.rpow_inv_natCast_pow (abs_nonneg _) (by omega)
    · intro l _ hl
      simp [x, hl]
    · simp
  have hz : signs w * x ∈ cube d := by
    intro l _
    exact abs_le.mp (by
      rw [Pi.mul_apply, abs_mul, abs_signs, one_mul]
      by_cases hl : l = j <;> simp [x, hl, abs_of_nonneg ha, ha'])
  refine ⟨⟨_, hz⟩, ?_, ?_⟩
  · change signal k (signs w * x) = _
    rw [signal_mul, hx, signs_mul_abs]
  · simp [x, hj.symm, abs_signs]

theorem Symmetry.mem {e : Fin (d + 2) → ℝ} (h : Symmetry k e) (w : Fin (d + 2) → ℝ) :
    e * w ∈ cube d ↔ w ∈ cube d := by
  simp only [cube, Set.mem_pi, mem_univ, forall_true_left, mem_Icc, ← abs_le, Pi.mul_apply,
    abs_mul, h.1, one_mul]

def likelihood (c : ℝ) (w : ↥(cube d)) := p (signal k) c w.val

def value (i : Fin (d + 2)) (w : ↥(cube d)) : ℝ := w.val i

/-- Full ambiguity in the human-values sense. Every pointwise assignment
of values in the entire interval `[-1,1]` is compatible with the coarsening
by predictive law, even at parameters of nonzero likelihood contrast.
This holds exactly when the sign has an invisible symmetry. -/
theorem fiberBox_full_iff (c : ℝ) (i : Fin (d + 2)) :
    fiberBox (likelihood k c) (value i) = {v | ∀ w, |v w| ≤ 1} ↔ Confounded k i := by
  constructor
  · intro he
    have hmem : (fun _ => -1) ∈ fiberBox (likelihood k c) (value i) := by
      rw [he]
      simp
    let base : ↥(cube d) := ⟨fun _ => 1, fun _ _ => by simp⟩
    obtain ⟨w, _, hw, _, hlow, _⟩ := hmem base
    have hs : signal k w = 1 := ((likelihood_eq_iff k c _ _).mp hw).trans (by simp [base, signal])
    refine ⟨signs w, ⟨abs_signs _, ?_⟩, ?_⟩
    · simpa [hs] using signs_mul_abs k w
    · exact ite_eq_left (hlow.trans_lt (by norm_num : (-1 : ℝ) < 0))
  rintro ⟨e, he, hei⟩
  ext v
  constructor
  · intro h w
    obtain ⟨x, y, _, _, hx, hy⟩ := h w
    exact abs_le.mpr ⟨(x.property i trivial).1.trans hx, hy.trans (y.property i trivial).2⟩
  intro h w
  obtain ⟨z, hz, ha⟩ := endpoint k i w
  let z' : ↥(cube d) := ⟨e * z.val, (he.mem k _).mpr z.property⟩
  have hu : likelihood k c z = likelihood k c w := (likelihood_eq_iff _ _ _ _).mpr hz
  have hv : likelihood k c z' = likelihood k c w := (likelihood_eq_iff _ _ _ _).mpr
    (by simp [z', signal_mul, he.2, hz])
  have hv' : value i z' = -value i z := by simp [value, z', hei]
  obtain ⟨hl, hr⟩ := abs_le.mp (h w)
  change |value i z| = 1 at ha
  rcases le_total 0 (value i z) with hp | hp
  · rw [abs_of_nonneg hp] at ha
    exact ⟨z', z, hv, hu, by linarith, by linarith⟩
  · rw [abs_of_nonpos hp] at ha
    exact ⟨z, z', hu, hv, by linarith, by linarith⟩


/-! ## Posterior uncertainty on each sample -/

section Reflection

variable {k} {e : Fin (d + 2) → ℝ} (h : Symmetry k e)
include h

theorem Symmetry.preserves : MeasurePreserving (fun w => e * w) := by
  refine volume_preserving_pi (α' := fun _ : Fin (d + 2) => ℝ)
    (β' := fun _ => ℝ) (f := fun j x => e j * x) fun j => ?_
  rcases le_total 0 (e j) with hp | hp
  · have he := h.1 j
    rw [abs_of_nonneg hp] at he
    simp only [he, one_mul]
    exact MeasurePreserving.id _
  · have he := h.1 j
    rw [abs_of_nonpos hp] at he
    simpa [show e j = -1 by linarith] using Measure.measurePreserving_neg (volume : Measure ℝ)

theorem Symmetry.embedding : MeasurableEmbedding (fun w => e * w) := by
  have hinv : Function.Involutive (fun w => e * w) := by
    intro w
    funext j
    change e j * (e j * w j) = w j
    rw [← mul_assoc, ← sq, ← sq_abs, h.1, one_pow, one_mul]
  let f : (Fin (d + 2) → ℝ) ≃ᵐ (Fin (d + 2) → ℝ) :=
    ⟨hinv.toPerm, h.preserves.measurable, h.preserves.measurable⟩
  exact f.measurableEmbedding

theorem Symmetry.fixed (c β : ℝ) (n : ℕ) (ω : ℕ → Bool) (w : Fin (d + 2) → ℝ) :
    integrand (p (signal k) c) (density r) β sample n ω (e * w) =
    integrand (p (signal k) c) (density r) β sample n ω w := by
  have hs := (likelihood_eq_iff k c (e * w) w).mpr (by rw [signal_mul, h.2, one_mul])
  have hd : density r (e * w) = density r w := by
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Pi.mul_apply, mul_pow, ← sq_abs (e i), h.1, one_pow, one_mul]
  simp only [integrand, hd, empiricalNegativeLogLikelihood, hs]

end Reflection

variable (c β : ℝ) (n : ℕ) (ω : ℕ → Bool)

private theorem bounded_cost {g : (Fin (d + 2) → ℝ) → ℝ} {b : ℝ} (hg : Measurable g)
    (hb : ∀ w ∈ cube d, |g w| ≤ b) :
    IntegrableOn (fun w => g w * integrand (p (signal k) c) (density r) β sample n ω w)
      (cube d) := by
  have hi : IntegrableOn (integrand (p (signal k) c) (density r) β sample n ω) (cube d) :=
    (regular_prefix (model k r) c β n ω).1
  exact hi.bdd_mul (c := b) hg.aestronglyMeasurable
    ((ae_restrict_mem (geometry d).compact.measurableSet).mono fun w hw =>
      by rw [Real.norm_eq_abs]; exact hb w hw)

theorem constant_cost (a : ℝ) :
    temperedCost (p (signal k) c) (cube d) (density r) (fun _ => a) β sample n ω = a := by
  have hz : 0 < evidence (p (signal k) c) (cube d) (density r) β sample n ω :=
    (regular_prefix (model k r) c β n ω).2.1
  rw [temperedCost_integral, integral_const_mul]
  exact mul_div_cancel_right₀ _ hz.ne'

/-- Any randomized sign report, with `a` the chance of choosing positive.
The choice at zero does not matter for the posterior. -/
def signError (i : Fin (d + 2)) (a : ℝ) (w : Fin (d + 2) → ℝ) :=
  if 0 < w i then 1 - a else a

/-- Even a decision rule that depends on all the data cannot do better
than chance on the hidden preference sign. The same equality holds for
every sample size, temperature, data stream and even prior order. -/
theorem sign_error_half {i : Fin (d + 2)} (hi : Confounded k i)
    (a : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) :
    temperedCost (p (signal k) c) (cube d) (density r) (signError i a) β sample n ω = 1 / 2 := by
  obtain ⟨e, he, hi⟩ := hi
  refine (temperedCost_symmetry (geometry d).compact.measurableSet he.preserves he.embedding
    (Set.ext (he.mem k)) (he.fixed r c β n ω) ?_ (u := fun _ => 1 / 2) ?_).trans
      (constant_cost _ _ _ _ _ _ _)
  · apply bounded_cost k r c β n ω (b := 1)
    · exact Measurable.ite (measurableSet_lt measurable_const (measurable_pi_apply _))
        measurable_const measurable_const
    · intro w _
      rw [signError, abs_le]
      split <;> constructor <;> linarith [ha.1, ha.2]
  · have hn : ∀ᵐ w : Fin (d + 2) → ℝ ∂volume, w i ≠ 0 := by
      rw [ae_iff, volume_pi]
      simpa using Measure.pi_hyperplane (fun _ : Fin (d + 2) => (volume : Measure ℝ)) i 0
    filter_upwards [ae_restrict_of_ae hn] with w hw
    simp only [signError, Pi.mul_apply, hi, neg_one_mul]
    rcases lt_or_gt_of_ne hw with hl | hl
    · rw [ite_eq_right hl.not_gt, ite_eq_left (neg_pos.mpr hl)]
      ring
    · rw [ite_eq_left hl, ite_eq_right (neg_nonpos.mpr hl.le).not_gt]
      ring

/-- A scoring decision can still improve continuously. The Bayes action
for squared loss is exactly zero and its regret at action `x` is `x²`.
The residual risk at the optimum is a coordinate moment. -/
theorem squared_risk {i : Fin (d + 2)} (hi : Confounded k i) (x : ℝ) :
    temperedCost (p (signal k) c) (cube d) (density r) (fun w => (w i - x) ^ 2) β sample n ω =
      temperedCost (p (signal k) c) (cube d) (density r)
        (fun w => w i ^ 2) β sample n ω + x ^ 2 := by
  obtain ⟨e, he, hi⟩ := hi
  have hm : Measurable (fun w : Fin (d + 2) → ℝ => w i ^ 2) := by fun_prop
  have hsq := bounded_cost k r c β n ω (b := 1) hm (fun w hw => by
    rw [abs_of_nonneg (sq_nonneg _), sq_le_one_iff_abs_le_one]
    exact abs_le.mpr (hw i trivial))
  have hf : IntegrableOn (integrand (p (signal k) c) (density r) β sample n ω) (cube d) :=
    (regular_prefix (model k r) c β n ω).1
  refine (temperedCost_symmetry (geometry d).compact.measurableSet he.preserves he.embedding
    (Set.ext (he.mem k)) (he.fixed r c β n ω) ?_ ?_).trans
    (temperedCost_add_const (x ^ 2) (regular_prefix (model k r) c β n ω).2.1 hf hsq)
  · refine bounded_cost k r c β n ω (b := (1 + |x|) ^ 2) (by fun_prop) ?_
    intro w hw
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans
      (add_le_add_left (abs_le.mpr (hw i trivial)) _)) _
  · exact Eventually.of_forall fun w => by rw [Pi.mul_apply, hi]; ring


end Monomial

end Rati.SLT.NormalCrossing

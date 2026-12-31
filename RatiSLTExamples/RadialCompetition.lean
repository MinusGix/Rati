/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Phase.MomentRecurrence
import RatiSLT.Analytic.AnnealedSwitch
import RatiSLT.Analytic.AnnealedPanel
import RatiSLTExamples.SignalParity

/-!
# Sharp moment depth for competing singular signals

Analytic signal models can have arbitrary parameter dimension, prior
zeros and singularity geometry. Their common observation law is one
fair sign on its support. Both remaining coordinates of the essential
face law are identifiable. They are the learning coefficient and the
signed mean. They need not be determined by each other.

With r distinct learning coefficients the first 2r moments, counting
from zero, decide constancy of every posterior readout. Both the even
and the odd limits of this test are attained by singular normal
crossings of arbitrary dimension, using binary readouts and positive
prior weights. All samples, prior schedules and moment tests use the
same models. Under annealing, the readout and the decision
threshold converge jointly to explicit powers of a standard normal.
The observation cost at every positive integer order is attained.
-/

noncomputable section
namespace Rati.SLT.Signal.Competition

open Phase Basin Basin.Atlas Basin.Coexistence Phase.Radial
open SingularLearningTheory Filter MeasureTheory ProbabilityTheory Topology Real Set Function

variable {I : Type*}

/-- A common sample space, with potentially different offsets. -/
def basins (M : I → Model) (c : I → ℝ) (i : I) := (M i).basin (c i)

section Family

variable {M : I → Model} {c : I → ℝ} (A : ∀ i, (basins M c i).Atlas)

/-- The moments in the direction of a single positive vote. -/
def moments (i : I) (k : ℕ) := (A i).radialMoment ((A i).innovation (true, true)) k

theorem initial (i : I) : moments A i 0 = 1 := (A i).radial_zero _

theorem first (i : I) : moments A i 1 = 2 * (A i).influence (true, true) :=
  (A i).radial_one _

def parameter (M : I → Model) (i : I) := 2 * (M i).lam

/-- The face quotient squared is exactly two, so all higher moments
satisfy the Gamma recurrence of the radial factor. -/
theorem recurrence : ParityRecurrence (parameter M) (fun k => (k : ℝ)) (moments A) := by
  intro i k
  let E := A i
  let z := E.innovation (true, true)
  have he (α : E.R.ι) (v : Fin (basins M c i).d → ℝ) :
      (z ^ (k+2)) α (E.R.primaryZero α v) =
        ((2 : ℝ) • z ^ k) α (E.R.primaryZero α v) := by
    have hv : E.R.chartMonomial α (E.R.primaryZero α v) = 0 :=
      E.R.monomial_primaryZero_eq_zero α v
    simp only [Pi.pow_apply, ContinuousMap.pow_apply, Pi.smul_apply, ContinuousMap.smul_apply,
      smul_eq_mul, pow_add, ContinuousMap.mul_apply]
    have hz : (z α (E.R.primaryZero α v))^2 = 2 := by
      simp only [z, innovation, ContinuousMap.sub_apply, hv, zero_sub, neg_sq]
      exact face_square (M := M i) (c := c i) E α _ hv
    rw [hz, mul_comm]
  have hT : projection E.R.toResolutionAtlas (z ^ (k+2)) =
      projection E.R.toResolutionAtlas ((2 : ℝ) • z^k) :=
    le_antisymm (projection_mono _ fun α v => (he α v).le)
      (projection_mono _ fun α v => (he α v).ge)
  have hp := (basins M c i).positive_type.1
  change E.radialMoment z (k+2) = (2 * (basins M c i).lam + k) * E.radialMoment z k
  rw [radialMoment, radialMoment, hT, map_smul, smul_eq_mul,
    show (basins M c i).lam + (↑(k+2 : ℕ) : ℝ)/2 = (basins M c i).lam + k/2 + 1 by
      push_cast; ring, Gamma_add_one (by positivity)]
  ring

variable [Fintype I] {e : I → ℝ} {k : ℕ} {S : Set I} {β : ℝ} {v u : I → ℝ}

omit [Fintype I] in
theorem direction {n : ℕ} {x : Fin n → Observation} (hx : ∀ j, (x j).1 = true)
    (w : Fin n → ℝ) :
    ∑ j, w j • innovations A (x j) =
      (∑ j, w j * Reentry.vote true (x j)) • innovations A (true, true) := by
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_smul]
  have he : x j = (true, (x j).2) := Prod.ext (hx j) rfl
  rw [he]
  congr 1
  funext i
  exact single_direction (M := M i) (c := c i) (A i) _

theorem vanishes :
    Vanishes A e k ↔ MomentRecurrence.response (moments A) e k = 0 := by
  constructor
  · rintro ⟨V, hv, hh⟩
    have ht := hh 1 (fun _ => (true, true))
      (fun _ => at_support (show ∀ᵐ x ∂q, x ∈ V from hv) true) (fun _ => 1)
    simp only [Fin.sum_univ_one, one_smul] at ht
    exact ht
  intro hh
  refine ⟨{x | x.1 = true}, ae_first, fun n x hx w => ?_⟩
  rw [direction A hx w, moment_smul]
  exact mul_eq_zero_of_right _ hh

/-- The full test needs at most twice the number of distinct poles.
In this statement the zeroth moment is included. -/
theorem finite_iff :
    Invariant A S β v u ↔ ∀ k < 2 * (Finset.univ.image (parameter M)).card,
      Vanishes A (centered (basins M c) S β v u) k := by
  simp only [invariant_iff, vanishes]
  exact (recurrence A).finite_iff

/-- Within each RLCT class both the average and the correlation
with the one-observation influence must balance. -/
theorem classes_iff :
    Invariant A S β v u ↔ ∀ r,
      (∑ i with (M i).lam = r, centered (basins M c) S β v u i) = 0 ∧
      (∑ i with (M i).lam = r,
        centered (basins M c) S β v u i * (A i).influence (true, true)) = 0 := by
  let a := centered (basins M c) S β v u
  simp only [invariant_iff, vanishes]
  rw [(recurrence A).classes_iff]
  have he (r : ℝ) :
      (∑ i with parameter M i = 2*r, a i * moments A i 0) = 0 ∧
      (∑ i with parameter M i = 2*r, a i * moments A i 1) = 0 ↔
      (∑ i with (M i).lam = r, a i) = 0 ∧
      (∑ i with (M i).lam = r, a i * (A i).influence (true, true)) = 0 := by
    simp only [parameter, mul_right_inj' (by norm_num : (2 : ℝ) ≠ 0), initial, first, mul_one]
    rw [show (∑ i with (M i).lam = r, a i * (2 * (A i).influence (true, true))) =
      2 * ∑ i with (M i).lam = r, a i * (A i).influence (true, true) by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring]
    simp
  constructor
  · exact fun h r => (he r).mp (h _)
  intro h r
  obtain ⟨s, rfl⟩ : ∃ s, 2*s = r := ⟨r / 2, by ring⟩
  exact (he s).mpr (h s)

omit [Fintype I] in
/-- No unobserved higher invariant remains for a pair. Multiplicity
still enters the leading phase comparison. -/
theorem pair_iff (i j : I) :
    ChartLaw.EqualMoments A i j ↔
      (M i).lam = (M j).lam ∧ (A i).influence (true, true) = (A j).influence (true, true) := by
  constructor
  · rintro ⟨V, hv, he⟩
    have ht := he 1 (fun _ => (true, true))
      (fun _ => at_support (show ∀ᵐ x ∂q, x ∈ V from hv) true) (fun _ => 1)
    simp only [Fin.sum_univ_one, one_smul] at ht
    have hh : moments A i = moments A j := ht
    have h₁ := congrFun hh 1
    have h₂ := congrFun hh (0+2)
    rw [first, first] at h₁
    rw [recurrence A, recurrence A, initial, initial, parameter, parameter] at h₂
    exact ⟨by linarith, by linarith⟩
  rintro ⟨he, hf⟩
  refine ⟨{x | x.1 = true}, ae_first, fun n x hx w => ?_⟩
  dsimp only
  rw [direction A hx w]
  ext k
  rw [Pi.smul_apply, Pi.smul_apply, radial_smul, radial_smul]
  have ht : parameter M i = parameter M j := by rw [parameter, parameter, he]
  have hp : moments A i (k%2) = moments A j (k%2) := by
    rcases (show k%2 = 0 ∨ k%2 = 1 by omega) with h|h
    · rw [h, initial, initial]
    rw [h, first, first, hf]
  have hr := (recurrence A).same ht hp (k/2)
  rw [show 2*(k/2)+k%2 = k by omega] at hr
  exact congrArg (_ * ·) hr

/-- If the active learning coefficients are distinct, a coarse readout
has a density unless it takes the same value throughout the face. -/
theorem distinct_iff (hinj : InjOn (fun i => (M i).lam) S) :
    Invariant A S β v u ↔ ∀ i ∈ S, u i = center (basins M c) S β v u := by
  let a := centered (basins M c) S β v u
  have hz (i : I) (hi : i ∉ S) : a i = 0 := by
    simp [a, Coexistence.centered, Coexistence.base, Gibbs.weight, hi]
  rw [classes_iff]
  constructor
  · intro h i hi
    have ht : ∑ j with (M j).lam = (M i).lam, a j = 0 := (h _).1
    rw [Finset.sum_eq_single i] at ht
    · have hb : base (basins M c) S β v i ≠ 0 := by
        rw [Coexistence.base, Gibbs.weight, ite_eq_left hi]
        exact (exp_pos _).ne'
      exact sub_eq_zero.mp ((mul_eq_zero.mp ht).resolve_right hb)
    · intro j hj hji
      exact hz j (fun hj' => hji (hinj hj' hi (Finset.mem_filter.mp hj).2))
    simp
  intro he r
  have hh (i : I) : centered (basins M c) S β v u i = 0 := by
    by_cases hi : i ∈ S
    · rw [Coexistence.centered, he i hi, sub_self, zero_mul]
    exact hz _ hi
  simp only [hh, zero_mul, Finset.sum_const_zero, and_self]

/-- In the one-dimensional space of votes, the order-k polynomial is
literally a signed multiple of the kth power of the standardized vote. -/
theorem sample_moment (e : I → ℝ) (k n : ℕ) (ω : ℕ → Bool) :
    Coexistence.moment A e k (fields A sample n ω) =
      ((√n)⁻¹ * Reentry.balance true n ω)^k * MomentRecurrence.response (moments A) e k := by
  have ht : fields A sample n ω =
      ((√n)⁻¹ * Reentry.balance true n ω) • innovations A (true, true) :=
    funext fun i => field_line (M := M i) (c := c i) (A i) _ _
  rw [ht, moment_smul]
  rfl

/-- A binary readout at a prescribed baseline and first visible
order. The surviving signed coefficient is normalized to one. -/
def Attains (β p : ℝ) (k : ℕ) : Prop :=
  ∃ v u : I → ℝ, (∀ i, u i = 0 ∨ u i = 1) ∧ center (basins M c) univ β v u = p ∧
    First A (centered (basins M c) univ β v u) k ∧
    MomentRecurrence.response (moments A) (centered (basins M c) univ β v u) k = 1

variable [Nonempty I] {p : ℝ}

theorem realizes_order (β : ℝ) (hp : p ∈ Ioo (0 : ℝ) 1) (hk : 0 < k)
    (he : ∀ i, e i ≠ 0) (hz : ∀ j < k, MomentRecurrence.response (moments A) e j = 0)
    (hu : MomentRecurrence.response (moments A) e k = 1) : Attains A β p k := by
  have hsum := hz _ hk
  simp only [MomentRecurrence.response, initial, mul_one] at hsum
  obtain ⟨v, u, hu', hv, hcv⟩ := binary (basins M c) univ_nonempty β
    (fun i => iff_of_true (he i) (mem_univ _)) hsum hp
  refine ⟨v, u, hu', hv, ?_⟩
  rw [hcv]
  exact ⟨⟨fun j hj => (vanishes A).mpr (hz j hj),
    fun hc => zero_ne_one ((vanishes A).mp hc |>.symm.trans hu)⟩, hu⟩

theorem even_orders (β : ℝ) (hp : p ∈ Ioo (0 : ℝ) 1) (ha : Injective (parameter M))
    (ho : ∀ i, (A i).influence (true, true) = 0)
    {n : ℕ} (hn : Fintype.card I = n + 1) (hn' : 0 < n) :
    Attains A β p (2*n) := by
  obtain ⟨e, he, hz, hu⟩ := (recurrence A).last_even ha
    (fun i => (initial A i).trans_ne one_ne_zero)
    (fun i => by rw [first, ho i, mul_zero]) hn one_ne_zero
  exact realizes_order A β hp (by omega) he hz hu

end Family

section Pairs
variable [Fintype I] [Nonempty I] {M : I × Bool → Model} {c : I × Bool → ℝ}
  (A : ∀ j, (basins M c j).Atlas)

theorem odd_orders (β : ℝ) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1)
    {a : I → ℝ} (ha : Injective a) (hm : ∀ i b, parameter M (i, b) = a i)
    (ho : ∀ i, (A (i, true)).influence (true, true) ≠ (A (i, false)).influence (true, true))
    {n : ℕ} (hn : Fintype.card I = n + 1) : Attains A β p (2*n+1) := by
  have hr := recurrence A
  rw [show parameter M = a ∘ Prod.fst from funext fun i => hm i.1 i.2] at hr
  obtain ⟨e, he, hz, hu⟩ := ParityRecurrence.last_odd hr ha
    (fun i => by rw [initial, initial])
    (fun i => by rw [first, first]; exact (mul_right_injective₀ two_ne_zero).ne (ho i))
    hn one_ne_zero
  exact realizes_order A β hp (by omega) he hz hu

end Pairs

section Crossings

open NormalCrossing.Monomial

/-- The first coordinate has power one or two. All other coordinates
have a common even power at least four. -/
def powers (d i : ℕ) (b : Bool) (j : Fin (d + 2)) : ℕ :=
  if j = 0 then b.toNat else 2*i + 3

def crossing (d i : ℕ) (b : Bool) : Model :=
  model (powers d i b) 0

def pole (i : ℕ) : ℝ := (1/2) / (2*i+4)

theorem pole_antitone : StrictAnti pole := by
  intro i j hij
  unfold pole
  gcongr

theorem exponent_eq (d i : ℕ) (b : Bool) (j : Fin (d + 2)) (hj : j ≠ 0) :
    exponent (powers d i b) 0 j = pole i := by
  simp only [exponent, powers, ite_eq_right hj, Pi.zero_apply, Nat.cast_zero, add_zero,
    pole, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  ring

theorem pole_lt (d i : ℕ) (b : Bool) :
    pole i < exponent (powers d i b) 0 0 := by
  simp only [exponent, powers, ite_true, Pi.zero_apply, Nat.cast_zero, add_zero, pole]
  apply div_lt_div_of_pos_left (by norm_num) (by positivity)
  cases b <;> norm_num <;> linarith [Nat.cast_nonneg (α := ℝ) i]

theorem crossing_lam (d i : ℕ) (b : Bool) : (crossing d i b).lam = pole i := by
  change lam (powers d i b) 0 = _
  have h1 : (1 : Fin (d + 2)) ≠ 0 := one_ne_zero
  refine le_antisymm ((lam_le _ _ 1).trans_eq (exponent_eq _ _ _ _ h1)) ?_
  obtain ⟨j, hj⟩ := critical_nonempty (powers d i b) 0
  rw [← (mem_critical _ _).mp hj]
  by_cases h : j = 0
  · subst j
    exact (pole_lt _ _ _).le
  exact (exponent_eq _ _ _ j h).ge

/-- All components have the same multiplicity and uniform prior.
Only the local monomial changes. -/
theorem crossing_geometry (d i : ℕ) (b : Bool) :
    (crossing d i b).m = d + 1 ∧ ∀ w, (crossing d i b).φ w = 1 := by
  have he : critical (powers d i b) 0 = Finset.univ.erase 0 := by
    ext j
    rw [mem_critical, show lam (powers d i b) 0 = pole i from crossing_lam _ _ _,
      Finset.mem_erase, and_iff_left (Finset.mem_univ _)]
    by_cases h : j = 0
    · subst j
      exact iff_of_false (pole_lt _ _ _).ne' (by simp)
    exact iff_of_true (exponent_eq _ _ _ _ h) h
  constructor
  · change (critical (powers d i b) 0).card = _
    rw [he, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  intro w
  change NormalCrossing.Monomial.density (d := d) 0 w = 1
  simp [NormalCrossing.Monomial.density]

theorem crossing_zero (d i : ℕ) {c : ℝ} (E : ((crossing d i false).basin c).Atlas) :
    E.influence (true, true) = 0 := by
  exact at_support (odd_cancellation (powers d i false) 0 E
    (i := 0) (by simp [powers])) true

theorem crossing_positive (d i : ℕ) {c : ℝ} (E : ((crossing d i true).basin c).Atlas) :
    0 < E.influence (true, true) := by
  have he (j : Fin (d + 2)) : Even (powers d i true j + 1) := by
    unfold powers
    split
    · exact ⟨1, rfl⟩
    exact ⟨i+2, by omega⟩
  rw [influence_positive (M := crossing d i true) E (fun w _ => nonnegative_signal _ he w)]
  exact mul_pos (gain_pos (lam_pos (powers d i true) 0)) (by positivity)

/-- The n+1 distinct poles of an even-order example. -/
def evenFamily (d n : ℕ) (i : Fin (n + 1)) := crossing d i false

/-- Two equal-pole components with unequal signed influence at each pole. -/
def oddFamily (d n : ℕ) (i : Fin (n + 1) × Bool) := crossing d i.1 i.2

theorem separate (n : ℕ) : Injective (fun i : Fin (n + 1) => 2 * pole i) :=
  fun _ _ h => Fin.ext (pole_antitone.injective (mul_left_cancel₀ two_ne_zero h))

/-- Order 2n is attainable with just n+1 basins. -/
theorem even_sharp (d n : ℕ) (hn : 0 < n) (c β : ℝ) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1)
    (A : ∀ i, (basins (evenFamily d n) (fun _ => c) i).Atlas) : Attains A β p (2*n) := by
  refine even_orders A β hp ?_ (fun i => crossing_zero d i (A i)) (Fintype.card_fin _) hn
  intro i j he
  apply separate n
  simpa only [parameter, evenFamily, crossing_lam] using he

/-- The full bound 2r−1 is sharp, with r=n+1 distinct learning
coefficients and two components at each. -/
theorem odd_sharp (d n : ℕ) (c β : ℝ) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1)
    (A : ∀ i, (basins (oddFamily d n) (fun _ => c) i).Atlas) : Attains A β p (2*n+1) := by
  refine odd_orders A β hp (separate n) ?_ ?_ (Fintype.card_fin _)
  · intro i b
    exact congrArg (2 * ·) (crossing_lam _ _ _)
  intro i
  exact fun he => (crossing_positive d i (A (i, true))).ne'
    (he.trans (crossing_zero d i (A (i, false))))

end Crossings

/-- At a common loss offset the samples have identical reference fits,
even in the misspecified regime. -/
theorem common (M : I → Model) (c : ℝ) (i j : I) :
    (basins M (fun _ => c) i).reference =ᵐ[q] (basins M (fun _ => c) j).reference := by
  filter_upwards [ae_first] with x hx
  have he : x = (true, x.2) := Prod.ext hx rfl
  rw [he]
  change log (p (M i).u c (M i).w₀ _) = log (p (M j).u c (M j).w₀ _)
  rw [Signal.reference (M i).geometry.zero, Signal.reference (M j).geometry.zero]

section Observed

variable [Fintype I] [Nonempty I] {M : I → Model} {c β p : ℝ} {k : ℕ}
  {A : ∀ i, (basins M (fun _ => c) i).Atlas}
  {b : ℕ × (ℕ → Bool) → ℝ}

/-- Use the critical log prior to keep the entire family alive. -/
def charge (M : I → Model) (c : ℝ) (v : I → ℝ) (x : ℕ × (ℕ → Bool)) (i : I) :=
  v i - (basins M (fun _ => c) i).penalty x.1

/-- Every attained order yields an actual nonconstant empirical
posterior limit with sharp quantiles. The temperature is allowed to
be a statistic of the same votes. -/
theorem Attains.law (ha : Attains A β p k) (hp : 0 < β)
    (hb : Tendsto b (inProbability P) (𝓝 β))
    (hm : ∀ n, AEMeasurable (fun ω => b (n, ω)) P) :
    ∃ (v u : I → ℝ) (ν : Measure ℝ), (∀ i, u i = 0 ∨ u i = 1) ∧
      center (basins M (fun _ => c)) univ β v u = p ∧
      First A (centered (basins M (fun _ => c)) univ β v u) k ∧
      IsProbabilityMeasure ν ∧ ν ≪ volume ∧
      ∀ r ∈ Ioo (0 : ℝ) 1, ∃! t, cdf ν t = r ∧ ∀ s : ℕ → ℝ,
        Tendsto (fun n => P.real {ω |
          read u (empirical (basins M (fun _ => c)) sample b (charge M c v) n ω) ≤ s n})
          atTop (𝓝 r) ↔ Tendsto s atTop (𝓝 t) := by
  obtain ⟨v, u, hu, hv, hf, _⟩ := ha
  obtain ⟨μ, hμ, h⟩ := chart_law A iid
  have hw := Window.balanced iid (common M c) b v
  have hn : ¬ Invariant A univ β v u := fun he => hf.visible ((invariant_iff A).mp he _)
  refine ⟨v, u, μ.map (report A univ β v u), hu, hv, hf, ?_,
    (report_density v u h iid univ_nonempty hp).mpr hn, ?_⟩
  · exact (Measure.isProbabilityMeasure_map_iff
      (continuous_report A v u univ_nonempty hp).measurable.aemeasurable).mpr hμ
  exact fun _ hr => hw.quantile iid hp hb hm (fun _ _ => by dsimp; exact aemeasurable_const)
    h hn hr

end Observed

/-- Every positive order occurs at every dimension at least two.
All basins have the same loss offset, multiplicity and uniform prior.
The finite family needs at most k+1 basins for order k. The conclusion
holds in *every* choice of resolution. -/
theorem all_orders (d : ℕ) {k : ℕ} (hk : 0 < k) :
    ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (M : I → Model),
      Fintype.card I ≤ k+1 ∧
      (∀ i, (M i).d = d + 2 ∧ (M i).m = d + 1 ∧ ∀ w, (M i).φ w = 1) ∧
      ∀ c β : ℝ, ∀ p ∈ Ioo (0 : ℝ) 1, ∀ A : ∀ i, (basins M (fun _ => c) i).Atlas,
        Attains A β p k := by
  rcases Nat.even_or_odd k with ⟨n, hn⟩ | ⟨n, hn⟩
  · rw [show k = 2*n by omega]
    refine ⟨Fin (n + 1), inferInstance, inferInstance, evenFamily d n, ?_,
      fun i => ⟨rfl, crossing_geometry d i false⟩, ?_⟩
    · rw [Fintype.card_fin]; omega
    exact fun c β _ hp A => even_sharp d n (by omega) c β hp A
  rw [hn]
  refine ⟨Fin (n + 1) × Bool, inferInstance, inferInstance, oddFamily d n, ?_,
    fun i => ⟨rfl, crossing_geometry d i.1 i.2⟩, ?_⟩
  · rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; omega
  exact fun c β _ hp A => odd_sharp d n c β hp A

section Annealed

open Coexistence.Balance Phase.Panel

variable [Fintype I] [Nonempty I] {M : I → Model} {c p : ℝ} {k : ℕ}
  {A : ∀ i, (basins M (fun _ => c) i).Atlas} {v u : I → ℝ}
  {b : ℕ × (ℕ → Bool) → ℝ}

local notation "D" => basins M (fun _ => c)

/-- The same prices and readout work for the limit, its boundary
and the induced observation experiment. -/
structure Design (A : ∀ i, (basins M (fun _ => c) i).Atlas)
    (p : ℝ) (k : ℕ) (v u : I → ℝ) : Prop where
  binary : ∀ i, u i = 0 ∨ u i = 1
  order : First A (contrast (base D univ 1 v) u p) k
  normalized : MomentRecurrence.response (moments A) (contrast (base D univ 1 v) u p) k = 1

omit [Nonempty I] in
theorem Attains.design (ha : Attains A 1 p k) : ∃ v u, Design A p k v u := by
  obtain ⟨v, u, hu, hc, hf, he⟩ := ha
  have ht : centered D univ 1 v u = contrast (base D univ 1 v) u p := by
    rw [← hc]
    rfl
  rw [ht] at hf he
  exact ⟨v, u, hu, hf, he⟩

namespace Design

def gain (M : I → Model) (c : ℝ) (v : I → ℝ) (k : ℕ) (z : ℝ) :=
  z^k / k.factorial / ∑ i, base (basins M (fun _ => c)) univ 1 v i

theorem gain_pos {z : ℝ} (hz : 0 < z ^ k) :
    0 < gain M c v k z :=
  div_pos (div_pos hz (by positivity)) (base_pos D univ_nonempty _ _)

variable (e : Design A p k v u) (hk : 0 < k)
  (hb : MomentWindow (inProbability P) b (k + 1))
  (hm : ∀ n, AEMeasurable (fun ω => b (n, ω)) P)

include e

omit [Nonempty I] in
theorem bounded (i : I) : u i ∈ Icc (0 : ℝ) 1 := by
  rcases e.binary i with hi|hi <;> simp [hi]

omit [Nonempty I] in
theorem readout (n : ℕ) (ω : ℕ → Bool) :
    Balance.limit A (base D univ 1 v) 0 u p k (fields A sample n ω) =
      gain M c v k ((√n)⁻¹ * Reentry.balance true n ω) := by
  rw [Balance.limit, sample_moment, e.normalized, mul_one, gain]
  simp [Coexistence.drift, Coexistence.contrast]

include hk hb in
theorem tracking :
    let d := poleCharge D b v
    let f := fun x : ℕ × (ℕ → Bool) => gain M c v k ((√x.1)⁻¹ * Reentry.balance true x.1 x.2)
    Tendsto (fun x => scaled D sample b d k u p x - f x) (inProbability P) (𝓝 0) ∧
    Tendsto (fun x => displacement D sample b d k u (offset u p) p x -
      -f x / (p * (1 - p))) (inProbability P) (𝓝 0) := by
  obtain ⟨μ, hμ, g⟩ := chart_law A iid
  have h := pole_weights iid (common M c) hb (Classical.arbitrary I) v
  have hs := hb.down (Nat.le_succ k)
  have hv := h.crosses hs hk e.order
  have he := slope_binary e.binary h.mass (tied (e.order.lower 0 hk))
  exact ⟨by simpa only [e.readout] using h.track iid hs hk g e.order.lower,
    by simpa only [e.readout, he] using h.displacement_track iid hs hk g hv e.order.lower⟩

include hk hb hm

/-- A single Gaussian power determines both empirical limits. The
power may be chosen arbitrarily large, and the temperature can be
chosen from the same votes. -/
theorem joint :
    let d := poleCharge D b v
    TendstoInDistribution (fun n ω => (scaled D sample b d k u p (n, ω),
      displacement D sample b d k u (offset u p) p (n, ω))) atTop
      (fun z => (gain M c v k z, -gain M c v k z / (p * (1 - p))))
      (fun _ => P) (gaussianReal 0 1) := by
  have hs := hb.down (Nat.le_succ k)
  have h := pole_weights iid (common M c) hb (Classical.arbitrary I) v
  have hv := h.crosses hs hk e.order
  have hd := poleCharge_measurable D v hm
  let L (z : ℝ) := (gain M c v k z, -gain M c v k z / (p * (1 - p)))
  have ht := (Reentry.vote_clt true).continuous_comp (g := L) (by unfold L gain; fun_prop)
  have he := e.tracking hk hb
  exact tendstoInDistribution_of_tendstoInMeasure_sub _ _ ht
    (tendsto_inProbability_iff.mp (he.1.prodMk_nhds he.2))
    (fun n => (Balance.measurable iid hm hd k u p n).prodMk
      (measurable_displacement iid hv hm hd k n))

/-- All odd powers give two equally likely decisions. Every even
power in this orientation favors the high group with probability
tending to one. -/
theorem decision_limit :
    Tendsto (fun n => P.real {ω | p < read u
      (empirical D sample b (poleCharge D b v) n ω)}) atTop
      (𝓝 (if Even k then (1 : ℝ) else 1 / 2)) := by
  split
  · next he =>
    have ht : TendstoInDistribution (fun n ω => scaled D sample b (poleCharge D b v) k u p
        (n, ω)) atTop (gain M c v k) (fun _ => P) (gaussianReal 0 1) :=
      (e.joint hk hb hm).continuous_comp (g := Prod.fst) continuous_fst
    have hn : ∀ᵐ z ∂gaussianReal 0 1, z ≠ 0 := by
      rw [ae_iff]
      simpa using (gaussianReal_absolutelyContinuous 0 one_ne_zero (measure_singleton (0 : ℝ)))
    have hv := (positive_law (u := scaled D sample b (poleCharge D b v) k u p)
      ht (hn.mono fun _ hz => gain_pos (he.pow_pos hz))).1
    refine Contact.probability_transfer (U := fun _ => univ) ?_ (by simp)
    filter_upwards [hv, scale_pos hb k] with x hx hy
    rw [Coexistence.scaled, lt_div_iff₀ hy, zero_mul, sub_pos] at hx
    exact iff_of_true trivial hx
  next he =>
    obtain ⟨μ, hμ, g⟩ := chart_law A iid
    have h := pole_weights iid (common M c) hb (Classical.arbitrary I) v
    exact h.odd_win iid (hb.down (Nat.le_succ k)) hk g hm (poleCharge_measurable D v hm)
      e.order (Nat.not_even_iff_odd.mp he) (by simp [Coexistence.drift, Coexistence.contrast])

omit hb hm in
theorem order_bit (hp : p ∈ Ioo (0 : ℝ) 1) :
    ChannelOrder A (base D univ 1 v) 0 (binaryChannel u e.bounded)
      (bit p (Ioo_subset_Icc_self hp)) k := by
  have hs : MomentWindow (inProbability P) MomentWindow.slow (k + 1) :=
    MomentWindow.all horizon _
  have h := pole_weights iid (common M c) hs (Classical.arbitrary I) v
  have hv := h.crosses (hs.down (Nat.le_succ k)) hk e.order
  exact e.order.binary e.bounded hp (hv.high.imp fun _ hi => hp.1.trans (sub_pos.mp hi.2.1))
    (hv.low.imp fun _ hi => (sub_neg.mp hi.2.1).trans hp.2) _

/-- Exact number-of-reports scale for these binary experiments.
The training votes are never revealed to the observer. -/
theorem reports (hp : p ∈ Ioo (0 : ℝ) 1) (N : ℕ → ℕ) :
    let S := ChannelOrder.source iid hm (poleCharge_measurable D v hm) D
      (binaryChannel u e.bounded)
    let S₀ := fixed P (fun _ => bit p (Ioo_subset_Icc_self hp))
    (Separates S S₀ N ↔ Tendsto (fun x => N x.1 * b x ^ k) (inProbability P) atTop) ∧
    (Tendsto (fun n => Rati.Learning.tvDist (observations S N n) (observations S₀ N n))
       atTop (𝓝 0) ↔ Tendsto (fun x => N x.1 * b x ^ k) (inProbability P) (𝓝 0)) := by
  have h := pole_weights iid (common M c) hb (Classical.arbitrary I) v
  have hs := hb.down (Nat.le_succ k)
  have hd := poleCharge_measurable D v hm
  have o := e.order_bit hk hp
  exact ⟨o.separation_iff h iid hk hm hd hs N, o.invisible_iff h iid hk hm hd hs N⟩

end Design
end Annealed

/-! ## One family for all orders, with fixed design weights -/

namespace Suite

open Panel Rati.Learning MomentRecurrence

/-- The even and odd blocks have sizes differing by at most one.
Only a single component is needed at the last pole when n is even. -/
abbrev Index (n : ℕ) := Fin (n / 2 + 1) ⊕ Fin ((n + 1) / 2)

theorem size (n : ℕ) : Fintype.card (Index n) = n + 1 := by
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  omega

def models (d n : ℕ) : Index n → Model :=
  Sum.elim (fun i => crossing d i false) (fun j => crossing d j true)

theorem geometry (d n : ℕ) (i : Index n) :
    (models d n i).d = d + 2 ∧ (models d n i).m = d + 1 ∧ ∀ w, (models d n i).φ w = 1 := by
  cases i with
  | inl i => exact ⟨rfl, crossing_geometry d i false⟩
  | inr j => exact ⟨rfl, crossing_geometry d j true⟩

def family (d n : ℕ) (c : ℝ) := basins (models d n) (fun _ => c)

variable {d n k : ℕ} {c p : ℝ} (A : ∀ i, (family d n c i).Atlas)

local notation "B" => family d n c

/-- Even and odd initial data can be specified independently, even
for the family containing one unpaired component. -/
theorem bijective : Bijective (tests (moments A) (n + 1)) := by
  have he := size n
  rw [Fintype.card_sum] at he
  apply (congrArg (fun m => Bijective (tests (moments A) m)) he).mp
  refine ParityRecurrence.interleaved (recurrence A) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i j hij
    change 2 * (crossing d i false).lam = 2 * (crossing d j false).lam at hij
    rw [crossing_lam, crossing_lam] at hij
    exact Fin.ext (pole_antitone.injective (mul_left_cancel₀ two_ne_zero hij))
  · intro i j hij
    change 2 * (crossing d i true).lam = 2 * (crossing d j true).lam at hij
    rw [crossing_lam, crossing_lam] at hij
    exact Fin.ext (pole_antitone.injective (mul_left_cancel₀ two_ne_zero hij))
  · exact fun i => (initial A _).trans_ne one_ne_zero
  · intro i
    exact (first A (.inl i)).trans (mul_eq_zero_of_right _ (crossing_zero d i (A (.inl i))))
  · intro j
    exact (first A (.inr j)).trans_ne (mul_pos two_pos
      (crossing_positive d j (A (.inr j)))).ne'
  · simp only [Fintype.card_fin]
    omega
  simp only [Fintype.card_fin]
  omega

/-- Every order up to n is available on the *same* n+1 basins.
This matches the dimension bound in First.card. -/
theorem order (hk : k ≤ n) :
    ∃ e : Index n → ℝ, First A e k := by
  obtain ⟨e, he⟩ := (bijective A).2 (fun j => if j.val = k then 1 else 0)
  have ht (j : ℕ) (hj : j ≤ n) :
      response (moments A) e j = if j = k then 1 else 0 :=
    congrFun he ⟨j, Nat.lt_succ_of_le hj⟩
  refine ⟨e, fun j hj => (vanishes A).mpr ?_, fun hh => ?_⟩
  · rw [ht _ (hj.le.trans hk), ite_eq_right hj.ne]
  have hv := (vanishes A).mp hh
  rw [ht k hk, ite_eq_left rfl] at hv
  exact one_ne_zero hv

/-- No adjustment to the priors or to the pole charges is needed
when moving between readers. -/
theorem channel (v : Index n → ℝ) (hk : k ≤ n) (hp : p ∈ Ioo (0 : ℝ) 1) :
    ∃ K : Channel (Index n) Bool ℝ, (∀ i y, 0 < K i y) ∧
      ChannelOrder A (base B univ 1 v) 0 K (bit p (Ioo_subset_Icc_self hp)) k := by
  obtain ⟨e, he⟩ := order A hk
  refine he.full_channel (fun i => ?_) hp 0
  rw [Balance.price]
  exact mul_pos (exp_pos _) (B i).amplitude_pos

variable {Θ : Type*}

/-- The null uses the same channel in every basin. -/
def null (n : ℕ) (hp : p ∈ Ioo (0 : ℝ) 1) : Channel (Index n) Bool ℝ :=
  ⟨fun _ => bit p (Ioo_subset_Icc_self hp)⟩

theorem slow_measurable (l : ℕ) :
    AEMeasurable (fun ω => MomentWindow.slow (l, ω)) P := by
  change AEMeasurable (fun _ => (log (log l))⁻¹ ^ 2) P
  exact aemeasurable_const

/-- One binary report, redrawn from a fixed empirical posterior. -/
def draw (d : ℕ) (c : ℝ) (v : Index n → ℝ) (K : Channel (Index n) Bool ℝ) :=
  ChannelOrder.source (b := MomentWindow.slow) iid slow_measurable
    (Balance.poleCharge_measurable (b := MomentWindow.slow) (family d n c) v slow_measurable)
    (family d n c) K

theorem draw_null (d : ℕ) (c : ℝ) (v : Index n → ℝ) (hp : p ∈ Ioo (0 : ℝ) 1) :
    draw d c v (null n hp) = fixed P (fun _ => bit p (Ioo_subset_Icc_self hp)) := by
  funext l
  have he : (draw d c v (null n hp) l).row =
      (fixed P (fun _ => bit p (Ioo_subset_Icc_self hp)) l).row := by
    funext ω
    ext y
    simp only [draw, ChannelOrder.source, ProbDist.bind_apply, null, fixed, ← Finset.sum_mul,
      ProbDist.sum_eq_one, one_mul]
  have ext (D E : Source P Bool) (h : D.row = E.row) : D = E := by
    cases D
    cases E
    congr
  exact ext _ _ he

/-- Any ordering with levels in 1 through n, plus a null state,
is realized by changing only the noisy report. All alternatives
share one empirical posterior and one deterministic charge schedule. -/
theorem program (v : Index n → ℝ) (hp : p ∈ Ioo (0 : ℝ) 1) (e : Θ)
    (j : Θ → ℕ) (hj : Injective j) (hl : ∀ θ, θ ≠ e → j θ < j e)
    (hs : ∀ θ, θ ≠ e → j θ ∈ Icc 1 n) :
    ∃ K : Θ → Channel (Index n) Bool ℝ, (∀ θ i y, 0 < K θ i y) ∧ K e = null n hp ∧
      (∀ θ, θ ≠ e → ChannelOrder A (base B univ 1 v) 0 (K θ)
        (bit p (Ioo_subset_Icc_self hp)) (j θ)) ∧
      Panel.Ordered (fun θ => draw d c v (K θ)) e (bit p (Ioo_subset_Icc_self hp))
        (fun θ x => MomentWindow.slow x ^ j θ) ChannelOrder.axis j := by
  classical
  have ht (θ) : ∃ K : Channel (Index n) Bool ℝ, (∀ i y, 0 < K i y) ∧
      (θ = e → K = null n hp) ∧ (θ ≠ e → ChannelOrder A (base B univ 1 v) 0 K
        (bit p (Ioo_subset_Icc_self hp)) (j θ)) := by
    by_cases he : θ = e
    · refine ⟨null n hp, ?_, fun _ => rfl, fun hne => (hne he).elim⟩
      intro i y
      cases y
      · exact sub_pos.mpr hp.2
      exact hp.1
    obtain ⟨K, hK, ho⟩ := channel A v (hs θ he).2 hp
    exact ⟨K, hK, fun h => (he h).elim, fun _ => ho⟩
  choose K hK hnull ho using ht
  refine ⟨K, hK, hnull e rfl, ho, ?_⟩
  have hd := Balance.poleCharge_measurable B v (b := MomentWindow.slow) slow_measurable
  have hw (l : ℕ) : MomentWindow (inProbability P) MomentWindow.slow l :=
    MomentWindow.all horizon l
  have h := ChannelOrder.hierarchy (ChannelOrder.slow_scale P) iid slow_measurable hd
    e _ K j hj hl (fun θ hθ => (hs θ hθ).1) (fun θ _ => hw (j θ))
    (fun θ _ => Balance.pole_weights iid (common (models d n) c) (hw (j θ + 1))
      (Classical.arbitrary (Index n)) v) ho
  have he : ChannelOrder.readers B iid slow_measurable hd e (bit p (Ioo_subset_Icc_self hp)) K =
      fun θ => draw d c v (K θ) := by
    funext θ
    rw [ChannelOrder.readers]
    split
    · next hi => rw [hi, hnull e rfl, draw_null]
    rfl
  rw [← he]
  exact h

section Readers

open Rati.Condensation.CommonRecovery

variable {R T : Type}

/-- The exposure threshold in this design is deterministic. -/
theorem slow_budget (N : ℕ → ℕ) (k : ℕ) :
    Tendsto (fun x : ℕ × (ℕ → Bool) => N x.1 * MomentWindow.slow x ^ k)
      (inProbability P) atTop ↔
    Tendsto (fun m => N m / (log (log m)) ^ (2 * k)) atTop atTop := by
  rw [← horizon_top_iff P (fun m => N m / (log (log m)) ^ (2 * k))]
  simp only [MomentWindow.slow, ← pow_mul, inv_pow, div_eq_mul_inv]

/-- Exact joint realization for arbitrary readers. They can use
different orders on the very same basins and need not have the same
number of reports. The common observation groups all states missed
by at least one reader together with the null. -/
theorem common_part (v : Index n → ℝ) (hp : p ∈ Ioo (0 : ℝ) 1) (e : T)
    (j : R → T → ℕ) (hj : ∀ r, Injective (j r))
    (hl : ∀ r θ, θ ≠ e → j r θ < j r e)
    (hs : ∀ r θ, θ ≠ e → j r θ ∈ Icc 1 n) :
    ∃ K : R → T → Channel (Index n) Bool ℝ,
      (∀ r θ i y, 0 < K r θ i y) ∧ (∀ r, K r e = null n hp) ∧
      ∀ (N : R → ℕ → ℕ) (S : Finset R),
        let E := fun r l => Panel.array (fun θ => draw d c v (K r θ)) l (N r l)
        let high := fun θ => ∀ r ∈ S, θ ≠ e ∧ Tendsto
          (fun l => N r l / (log (log l)) ^ (2 * j r θ)) atTop atTop
        ∀ x y, learnablePart S E x = learnablePart S E y ↔
          x = y ∨ ¬ high x ∧ ¬ high y := by
  let E (i) := Classical.choice (B i).has_atlas
  choose K hK hn _ h using fun r => program E v hp e (j r) (hj r) (hl r) (hs r)
  refine ⟨K, hK, hn, fun N S x y => ?_⟩
  have he := (Panel.Ordered.nested (S := S) N (fun r _ => h r)).common x y
  simp only [Panel.Ordered.Revealed, slow_budget] at he
  exact he

end Readers
end Suite
end Rati.SLT.Signal.Competition

/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.PoleTransport
import RatiSLT.Analytic.Pooling
import RatiSLTExamples.RadialCompetition

/-!
# Prescribing the first surviving Taylor degree at one pole

A datum consists of a coordinate and an observation of the normalized
singular signal experiment. Choose any sign vector. Reading the sign
observation in that orientation gives a sufficient statistic for one
basin. All orientations have the same population law.

To delay a decision to degree k, label the basins by the product of
their orientations on k specified coordinates. The signed sum of all
lower powers vanishes, including every subleading logarithmic term.
At degree k the exact result is a positive multiple of the product of
the k observed coordinates if the signal has positive first influence.
This construction uses positive equal prior weights throughout.
-/

noncomputable section
namespace Rati.SLT.Signal.Directions

open Phase Phase.Basin Phase.Basin.Atlas Phase.Basin.Mixed
open Filter Topology Real Set MeasureTheory ProbabilityTheory Function SingularLearningTheory
open scoped ENNReal ProbabilityTheory

def sign (b : Bool) : ℝ := if b then 1 else -1

theorem sign_sq (b : Bool) : sign b * sign b = 1 := by cases b <;> simp [sign]

theorem sign_not (b : Bool) : sign (!b) = -sign b := by cases b <;> simp [sign]

section Algebra

variable {ι : Type*} [DecidableEq ι] {S : Finset ι} {i : ι} {j : ℕ}

def label (S : Finset ι) (σ : ι → Bool) := ∏ i ∈ S, sign (σ i)

omit [DecidableEq ι] in
theorem label_sq (S : Finset ι) (σ : ι → Bool) : label S σ * label S σ = 1 := by
  simp only [label, ← Finset.prod_mul_distrib, sign_sq, Finset.prod_const_one]

def toggle (S : Finset ι) (i : ι) := if i ∈ S then S.erase i else insert i S

theorem label_mul (S : Finset ι) (σ : ι → Bool) (i : ι) :
    label S σ * sign (σ i) = label (toggle S i) σ := by
  unfold toggle label
  split_ifs with hi
  · rw [← S.prod_erase_mul (fun x => sign (σ x)) hi, mul_assoc, sign_sq, mul_one]
  rw [Finset.prod_insert hi, mul_comm]

theorem change_label (hi : i ∈ S) (σ : ι → Bool) :
    label S (update σ i (!σ i)) = -label S σ := by
  unfold label
  rw [← S.prod_erase_mul _ hi, ← S.prod_erase_mul (fun x => sign (σ x)) hi, update_self,
    sign_not, mul_neg]
  congr 2
  exact Finset.prod_congr rfl fun x hx => by rw [update_of_ne (Finset.mem_erase.mp hx).1]

variable [Fintype ι]

def value (v : ι → ℝ) (σ : ι → Bool) := ∑ i, sign (σ i) * v i

def coefficient (S : Finset ι) (v : ι → ℝ) (j : ℕ) :=
  ∑ σ : ι → Bool, label S σ * (value v σ)^j

theorem initial (hs : S.Nonempty) (v : ι → ℝ) : coefficient S v 0 = 0 := by
  obtain ⟨i,hi⟩ := hs
  let f (σ : ι → Bool) := update σ i (!σ i)
  have hf : Involutive f := by
    intro σ
    simp [f]
  have he := Equiv.sum_comp hf.toPerm (label S)
  change ∑ σ, label S (f σ) = ∑ σ, label S σ at he
  simp only [f, change_label hi, Finset.sum_neg_distrib] at he
  simp only [coefficient, pow_zero, mul_one]
  linarith

theorem step (S : Finset ι) (v : ι → ℝ) (j : ℕ) :
    coefficient S v (j+1) = ∑ i, v i * coefficient (toggle S i) v j := by
  simp only [coefficient, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ (α := ι))]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [pow_succ, ← mul_assoc]
  conv_lhs => rhs; unfold value
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [← label_mul]; ring

/-- Cancellations are simultaneous for every input, including sparse
and signed inputs. -/
theorem lower (hj : j < S.card) (v : ι → ℝ) : coefficient S v j = 0 := by
  induction j generalizing S with
  | zero => exact initial (Finset.card_pos.mp hj) v
  | succ j ih =>
    rw [step]
    refine Finset.sum_eq_zero fun i _ => ?_
    have he : j < (toggle S i).card := by
      unfold toggle
      split_ifs with hi
      · rw [Finset.card_erase_of_mem hi]; omega
      rw [Finset.card_insert_of_notMem hi]; omega
    rw [ih he, mul_zero]

/-- The first nonzero polynomial, with its exact combinatorial factor. -/
theorem principal (S : Finset ι) (v : ι → ℝ) :
    coefficient S v S.card =
      (Fintype.card (ι → Bool) : ℝ) * S.card.factorial * ∏ i ∈ S, v i := by
  suffices ∀ j : ℕ, ∀ T : Finset ι, T.card = j → coefficient T v j =
      (Fintype.card (ι → Bool) : ℝ) * j.factorial * ∏ i ∈ T, v i from this _ _ rfl
  intro j
  induction j with
  | zero =>
    rintro T ht
    rw [Finset.card_eq_zero.mp ht]
    simp [coefficient, label]
  | succ j ih =>
    intro T ht
    rw [step, ← Finset.sum_subset (Finset.subset_univ T) (by
      intro i _ hi
      have he : j < (toggle T i).card := by
        rw [toggle, ite_eq_right hi, Finset.card_insert_of_notMem hi, ht]
        omega
      rw [lower he, mul_zero])]
    have hs (i : ι) (hi : i ∈ T) :
        v i * coefficient (toggle T i) v j =
          (Fintype.card (ι → Bool) : ℝ) * j.factorial * ∏ i ∈ T, v i := by
      rw [toggle, ite_eq_left hi,
        ih _ (by rw [Finset.card_erase_of_mem hi, ht, Nat.add_sub_cancel]),
        mul_left_comm (v i), T.mul_prod_erase v hi]
    rw [Finset.sum_congr rfl hs, Finset.sum_const, nsmul_eq_mul, ht, Nat.factorial_succ]
    push_cast
    ring

end Algebra

abbrev Data (K : ℕ) := Fin K × Observation
abbrev Orientation (K : ℕ) := Fin K → Bool

variable {K : ℕ}

def uniform (K : ℕ) : Measure (Fin K) := (K : ℝ≥0∞)⁻¹ • Measure.count

instance (K : ℕ) [NeZero K] : IsProbabilityMeasure (uniform K) := by
  constructor
  have he : (univ : Set (Fin K)) = ↑(Finset.univ : Finset (Fin K)) := by simp
  rw [uniform, smul_apply, smul_eq_mul, he, Measure.count_apply_finset,
    Finset.card_univ, Fintype.card_fin,
    ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (NeZero.ne K)) (by finiteness)]

/-- The coordinate is uniform and independent of the sign. -/
abbrev source (K : ℕ) : Measure (Data K) := (uniform K).prod q

theorem mass (i : Fin K) (x : Observation) : source K {(i,x)} = (K : ℝ≥0∞)⁻¹ * q {x} := by
  rw [← singleton_prod_singleton, source, Measure.prod_prod, uniform, smul_apply,
    Measure.count_singleton, smul_eq_mul, mul_one]

/-- Flip the sign bit in every coordinate of negative orientation. -/
def twist (σ : Orientation K) (x : Data K) : Data K :=
  (x.1, x.2.1, if σ x.1 then x.2.2 else !x.2.2)

theorem twice (σ : Orientation K) : Involutive (twist σ) := by
  rintro ⟨i, t, b⟩
  cases hs : σ i <;> simp [twist, hs]

theorem twist_mass (σ : Orientation K) (x : Data K) :
    source K {twist σ x} = source K {x} := by
  obtain ⟨i,t,b⟩ := x
  simp only [twist, mass, q, Measure.map_apply (measurable_of_countable _)
    (measurableSet_singleton _)]
  cases t <;> cases b <;> cases σ i <;> simp [fair]

theorem preserving (σ : Orientation K) : MeasurePreserving (twist σ) (source K) (source K) := by
  refine ⟨measurable_of_countable _, Measure.ext_of_singleton fun x => ?_⟩
  have he : twist σ ⁻¹' {x} = {twist σ x} := by
    ext y
    change twist σ y = x ↔ y = twist σ x
    exact ⟨fun h => by rw [← h, twice σ y], fun h => by rw [h, twice σ x]⟩
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _), he, twist_mass]

def project (σ : Orientation K) (x : Data K) := (twist σ x).2

variable [NeZero K]

def projection (σ : Orientation K) : Refinement q (source K) where
  read := project σ
  law := measurePreserving_snd.comp (preserving σ)
  weight _ := (K : ℝ)⁻¹
  measurable := measurable_const
  pos := .of_forall fun _ => inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos K))

def oriented (M : Model) (c : ℝ) (σ : Orientation K) := (projection σ).basin (M.basin c)

omit [NeZero K] in
theorem supported (i : Fin K) (b : Bool) : source K {(i,true,b)} ≠ 0 := by
  rw [mass]
  refine mul_ne_zero (by simp) ?_
  rw [q, Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
  cases b <;> simp [fair]

theorem ae_support (K : ℕ) : ∀ᵐ x ∂source K, x.2.1 = true :=
  Measure.quasiMeasurePreserving_snd.ae ae_first

variable {c : ℝ}

omit [NeZero K] in
private theorem sum_twist (σ : Orientation K) (f : Observation → ℝ) :
    ∑ x, f (project σ x) = K * ∑ z, f z := by
  have he := Equiv.sum_comp (twice σ).toPerm (fun x : Data K => f x.2)
  change ∑ x, f (project σ x) = ∑ x : Data K, f x.2 at he
  rw [he, Fintype.sum_prod_type]
  change (∑ _i : Fin K, ∑ z, f z) = _
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem statistical (M : Model) (σ : Orientation K) (hc : 0 ≤ c)
    (w : Fin M.d → ℝ) (hw : w ∈ M.W) :
    (∀ x, 0 ≤ (oriented M c σ).p w x) ∧ ∑ x, (oriented M c σ).p w x = 1 := by
  refine ⟨fun x => mul_nonneg (by change 0 ≤ (K : ℝ)⁻¹; positivity)
    (Signal.nonneg hc (M.geometry.bounded w hw) (project σ x)), ?_⟩
  change ∑ x, (K : ℝ)⁻¹ * p M.u c w (project σ x) = 1
  rw [← Finset.mul_sum, sum_twist, Signal.normalized, mul_one,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne K))]

theorem realized (M : Model) (σ : Orientation K) (x : Data K) :
    ENNReal.ofReal ((oriented M 0 σ).p (oriented M 0 σ).w₀ x) = source K {x} := by
  change ENNReal.ofReal ((K : ℝ)⁻¹ * p M.u 0 M.w₀ (project σ x)) = _
  rw [ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr (NeZero.pos K)),
    ENNReal.ofReal_natCast, Signal.realizes M.geometry.zero, ← twist_mass σ x]
  exact (mass (twist σ x).1 (twist σ x).2).symm

theorem misspecified (M : Model) (σ : Orientation K) (hc : 0 < c)
    (w : Fin M.d → ℝ) (hw : w ∈ M.W) :
    ∃ x, source K {x} = 0 ∧ 0 < (oriented M c σ).p w x := by
  let x := ((0 : Fin K), false, true)
  refine ⟨x, ?_, ?_⟩
  · rw [mass, q, Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
    simp [fair]
  change 0 < (K : ℝ)⁻¹ * p M.u c w (project σ x)
  have h₁ := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hc)
  have h₂ := abs_le.mp (M.geometry.bounded w hw)
  simp only [p, project, twist, x, Bool.false_eq_true, ite_false]
  exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos K)))
    (mul_pos (sub_pos.mpr h₁) (by split_ifs <;> linarith))

theorem reference (M : Model) (σ : Orientation K) (c : ℝ) (i : Fin K) (b : Bool) :
    (oriented M c σ).reference (i,true,b) = log ((K : ℝ)⁻¹ * (exp (-c) / 2)) := by
  change log ((K : ℝ)⁻¹ * p M.u c M.w₀ (true, _)) = _
  rw [Signal.reference M.geometry.zero]

theorem common (M N : Model) (σ τ : Orientation K) (c : ℝ) :
    (oriented M c σ).reference =ᵐ[source K] (oriented N c τ).reference := by
  filter_upwards [ae_support K] with x hx
  rw [show x = (x.1,true,x.2.2) from Prod.ext rfl (Prod.ext hx rfl), reference, reference]

variable {n j : ℕ} {x : Fin n → Data K} {M : Model}

/-- Signed counts in each coordinate, allowing real input weights. -/
def counts (x : Fin n → Data K) (v : Fin n → ℝ) (i : Fin K) :=
  ∑ l, if i = (x l).1 then v l * sign (x l).2.2 else 0

omit [NeZero K] in
theorem project_value (σ : Orientation K) (x : Fin n → Data K) (v : Fin n → ℝ) :
    ∑ l, v l * Reentry.vote true (project σ (x l)) = value (counts x v) σ := by
  simp only [value, counts, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
  cases hs : σ (x i).1 <;> cases hb : (x i).2.2 <;>
    simp [sign, Reentry.vote, project, twist, hs, hb]

/-- One atom in each coordinate. Any real count vector can be used
as weights on this list inside the span test. -/
def basis (i : Fin K) : Data K := (i,true,true)

omit [NeZero K] in
theorem counts_basis (v : Fin K → ℝ) : counts basis v = v := by
  ext i
  simp [counts, basis, sign]

/-- Intrinsic log coefficient evaluated on the single positive sign. -/
def atom (M : Model) (c : ℝ) (j r : ℕ) :=
  (M.basin c).scorePole (fun _ : Fin 1 => (true, true)) (fun _ => 1) j r

theorem atom_eq (A : (M.basin c).Atlas) (j r : ℕ) :
    atom M c j r = A.powerPole j r (A.innovation (true, true)) := by
  have h := A.scorePole (x := fun _ : Fin 1 => (true, true))
    (fun _ => at_support A.linearMark_ae true) (fun _ => 1) j r
  simpa [atom] using h.symm

theorem one_direction (M : Model) (c : ℝ) (j r : ℕ)
    (z : Fin n → Observation) (hz : ∀ i, (z i).1 = true) (v : Fin n → ℝ) :
    (M.basin c).scorePole z v j r =
      (∑ i, v i * Reentry.vote true (z i)) ^ j * atom M c j r := by
  obtain ⟨A⟩ := (M.basin c).has_atlas
  have he (i) : z i = (true,(z i).2) := Prod.ext (hz i) rfl
  have hx (i) : A.LinearMark ((M.basin c).centeredLog (z i)) (A.innovation (z i)) := by
    rw [he i]
    exact at_support A.linearMark_ae _
  have hh : (∑ i, v i • A.innovation (z i)) =
      (∑ i, v i * Reentry.vote true (z i)) • A.innovation (true, true) := by
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [he i, single_direction (M := M) (c := c) A, mul_smul]
  obtain ⟨_,hl⟩ := at_support A.innovation_regular true
  rw [← A.scorePole hx v, hh, A.powerPole_smul hl, atom_eq A]

theorem oriented_score (M : Model) (c : ℝ) (j r : ℕ) (σ : Orientation K)
    (hx : ∀ i, (x i).2.1 = true) (v : Fin n → ℝ) :
    (oriented M c σ).scorePole x v j r = (value (counts x v) σ)^j * atom M c j r := by
  have hh (i) : 0 < (projection σ).weight (x i) :=
    inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos K))
  rw [oriented, (projection σ).scorePole _ hh,
    one_direction M c _ _ ((projection σ).read ∘ x) (fun i => hx i), ← project_value]
  rfl

theorem radial_pos (A : (M.basin c).Atlas) (hp : 0 < A.influence (true, true)) (k : ℕ) :
    0 < A.radialMoment (A.innovation (true, true)) k := by
  let L : Unit → Model := fun _ => M
  let E : ∀ i, (Competition.basins L (fun _ => c) i).Atlas := fun _ => A
  suffices 0 < Competition.moments E () k from this
  have hpos : 0 < Competition.parameter L () :=
    mul_pos (by norm_num) (M.basin c).positive_type.1
  induction k using Nat.twoStepInduction with
  | zero => rw [Competition.initial]; norm_num
  | one => rw [Competition.first]; exact mul_pos (by norm_num) hp
  | more k ih _ =>
    rw [Competition.recurrence]
    exact mul_pos (add_pos_of_pos_of_nonneg hpos (Nat.cast_nonneg _)) ih

theorem primary_pos (A : (M.basin c).Atlas) (hp : 0 < A.influence (true, true)) (j : ℕ) :
    0 < atom M c j 0 := by
  obtain ⟨_,hl⟩ := at_support A.innovation_regular true
  rw [atom_eq A, A.powerPole_eq hl, A.exponents.1]
  exact (div_pos_iff_of_pos_right (M.basin c).amplitude_pos).mp (radial_pos A hp j)

theorem crossing_pos (d i : ℕ) (c : ℝ) (j : ℕ) :
    0 < atom (Competition.crossing d i true) c j 0 := by
  obtain ⟨A⟩ := ((Competition.crossing d i true).basin c).has_atlas
  exact primary_pos A (Competition.crossing_positive d i A) j

/-- A single observation contributes to exactly one coordinate. -/
def feature (i : Fin K) (x : Data K) : ℝ := if i = x.1 then sign x.2.2 else 0

theorem feature_mean (i : Fin K) : ∫ x, feature i x ∂source K = 0 := by
  rw [source, integral_prod _ ((Walk.finite_lp _ 2).integrable (by norm_num))]
  have hz (l : Fin K) : ∫ x, feature i (l, x) ∂q = 0 := by
    rw [integral_q]
    by_cases h : i = l <;> simp [feature, sign, h]
    ring
  simp only [hz, integral_zero]

theorem uncorrelated (i j : Fin K) (h : i ≠ j) :
    cov[feature i, feature j; source K] = 0 := by
  have he : feature i * feature j = 0 := by
    funext x
    by_cases hi : i = x.1
    · simp [feature, show j ≠ x.1 from hi ▸ h.symm]
    simp [feature, hi]
  rw [covariance_eq_sub (Walk.finite_lp _ _) (Walk.finite_lp _ _), he, feature_mean]
  simp

theorem variance (i : Fin K) : Var[feature i; source K] = (K : ℝ)⁻¹ := by
  rw [variance_of_integral_eq_zero (measurable_of_countable _).aemeasurable (feature_mean i),
    source, integral_prod _ ((Walk.finite_lp _ 2).integrable (by norm_num))]
  have hv (l : Fin K) : ∫ x, feature i (l, x) ^ 2 ∂q = if i = l then (1 : ℝ) else 0 := by
    rw [integral_q]
    by_cases h : i = l <;> simp [feature, sign, h]
    ring
  simp [hv, uniform, integral_smul_measure]

abbrev normal (K : ℕ) := gaussianReal 0 ((K : ℝ)⁻¹).toNNReal

abbrev normals (K : ℕ) := Measure.pi fun _ : Fin K => normal K

theorem joint_counts {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Xs : ℕ → Ω → Data K} (hiid : IsIIDSample (source K) Xs P) :
    TendstoInDistribution (Pool.fluctuation feature Xs) atTop id (fun _ => P) (normals K) := by
  simpa only [variance] using Pool.independent_limit hiid (fun _ => measurable_of_countable _)
    (fun _ => Walk.finite_lp _ _) feature_mean uncorrelated

section Family

variable {I : Type*} {L : I → Model} {a : I → ℝ} {g : I → ℕ} {S : I → Finset (Fin K)}

abbrev Index (I : Type*) (K : ℕ) := I × Orientation K

def family (L : I → Model) (c : ℝ) (K : ℕ) [NeZero K] (t : Index I K) :=
  oriented (L t.1) c t.2

/-- Coefficients of the readout relative to its proposed center. -/
def vote (a : I → ℝ) (S : I → Finset (Fin K)) (t : Index I K) :=
  a t.1 * label (S t.1) t.2

omit [NeZero K] in
theorem binary (ha : ∀ i, a i * a i = 1) (S : I → Finset (Fin K)) (t : Index I K) :
    vote a S t = 1 ∨ vote a S t = -1 := by
  have he : vote a S t ^ 2 = (1 : ℝ)^2 := by
    rw [vote, mul_pow, sq, ha, sq, label_sq, one_mul, one_pow]
  exact sq_eq_sq_iff_eq_or_eq_neg.mp he

/-- Signed contribution from one group of orientations. -/
def term (M : Model) (c a : ℝ) (S : Finset (Fin K)) (d j r : ℕ) (v : Fin K → ℝ) :=
  if d ≤ r then a / j.factorial * atom M c j (r-d) * coefficient S v j else 0

omit [NeZero K] in
theorem term_zero {S : Finset (Fin K)} {j r d : ℕ} (M : Model) (c a : ℝ) (v : Fin K → ℝ)
    (hh : d ≤ r → j < S.card) : term M c a S d j r v = 0 := by
  unfold term
  split_ifs with he
  · rw [lower (hh he), mul_zero]
  rfl

omit [NeZero K] in
theorem term_primary (M : Model) (c a : ℝ) (S : Finset (Fin K)) (d : ℕ) (v : Fin K → ℝ) :
    term M c a S d S.card d v =
      a * (Fintype.card (Orientation K) * atom M c S.card 0) * ∏ i ∈ S, v i := by
  have hf : 0 < (S.card.factorial : ℝ) := by positivity
  rw [term, ite_eq_left le_rfl, Nat.sub_self, principal]
  field_simp

variable [Fintype I] {A : ∀ i, (family L c K i).Atlas} {r : ℕ}

/-- Factorization of every signed log coefficient through the
vector of counts. -/
theorem evaluate (L : I → Model) (c : ℝ) (a : I → ℝ) (S : I → Finset (Fin K))
    (g : I → ℕ) (j r : ℕ) (hx : ∀ i, (x i).2.1 = true) (v : Fin n → ℝ) :
    observed (family L c K) (vote a S) (g ∘ Prod.fst) j r x v =
      ∑ i, term (L i) c (a i) (S i) (g i) j r (counts x v) := by
  rw [observed, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [comp_apply, family, vote, oriented_score _ _ _ _ _ hx, term]
  split_ifs
  · rw [coefficient, Finset.mul_sum]
    exact Finset.sum_congr rfl fun σ _ => by ring
  simp

/-- A necessary and sufficient zero test in Euclidean coordinates.
The converse uses the atoms in `basis`. -/
theorem test (A : ∀ i, (family L c K i).Atlas) :
    Vanishes A (vote a S) (g ∘ Prod.fst) j r ↔
      ∀ v : Fin K → ℝ, (∑ i, term (L i) c (a i) (S i) (g i) j r v) = 0 := by
  constructor
  · intro hv v
    have hh := atomic hv (x := basis) (fun i => supported i true) v
    rwa [evaluate L c a S g _ _ (fun _ => rfl), counts_basis] at hh
  intro hh
  refine vanishes_observed.mpr ⟨{z | z.2.1 = true}, ae_support K, fun n x hx v => ?_⟩
  rw [evaluate L c a S g _ _ hx]
  exact hh _

/-- No coefficient outside the union of the upper quadrants based
at the prescribed points can survive. -/
theorem dominates (hp : (j, r) ∈ Newton.points A (vote a S) (g ∘ Prod.fst)) :
    ∃ i, (S i).card ≤ j ∧ g i ≤ r := by
  by_contra! he
  apply hp
  refine (test A).mpr fun v => Finset.sum_eq_zero fun i _ => ?_
  exact term_zero _ _ _ _ (fun hh => lt_of_not_ge fun hj => (he i hj).not_ge hh)

variable (hd : ∀ i t, (S t).card ≤ (S i).card → g t ≤ g i → t = i)

include hd

/-- When the prescribed points are incomparable, the leading
coefficient in each row is isolated and explicit. -/
theorem isolated (L : I → Model) (c : ℝ) (a : I → ℝ) (i : I) (v : Fin K → ℝ) :
    observed (family L c K) (vote a S) (g ∘ Prod.fst) (S i).card (g i) basis v =
      a i * (Fintype.card (Orientation K) * atom (L i) c (S i).card 0) * ∏ l ∈ S i, v l := by
  rw [evaluate L c a S g _ _ (fun _ => rfl), counts_basis,
    Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (by
      intro t _ ht
      exact term_zero _ _ _ _ fun h => lt_of_not_ge fun hj => ht (hd i t hj h)),
    term_primary]

theorem present (A : ∀ i, (family L c K i).Atlas) (i : I)
    (ha : a i ≠ 0) (hl : 0 < atom (L i) c (S i).card 0) :
    ((S i).card, g i) ∈ Newton.points A (vote a S) (g ∘ Prod.fst) := by
  intro hv
  have hh := atomic hv (x := basis) (fun i => supported i true) (fun _ => 1)
  change observed _ _ _ (S i).card (g i) _ _ = _ at hh
  rw [isolated hd, Finset.prod_const_one, mul_one] at hh
  exact mul_ne_zero ha (by positivity) hh

/-- Reduction of the lower envelope to the prescribed finite set. -/
theorem envelope (A : ∀ i, (family L c K i).Atlas)
    (ha : ∀ i, a i ≠ 0) (hl : ∀ i, 0 < atom (L i) c (S i).card 0)
    {α ρ : ℝ} (hα : 0 < α) :
    Below A (vote a S) (g ∘ Prod.fst) α ρ ↔
      ∀ i, ρ ≤ α * (S i).card + g i := by
  rw [Newton.below_iff]
  refine ⟨fun h i => h _ (present hd A i (ha i) (hl i)), ?_⟩
  rintro h ⟨j,r⟩ hp
  obtain ⟨i,hi,hg⟩ := dominates hp
  exact (h i).trans (add_le_add (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hi) hα.le)
    (Nat.cast_le.mpr hg))

/-- Every minimizer comes from one of the designated points, and
the affine comparison alone determines the face. -/
theorem face_iff (A : ∀ i, (family L c K i).Atlas)
    (ha : ∀ i, a i ≠ 0) (hl : ∀ i, 0 < atom (L i) c (S i).card 0)
    {α : ℝ} (hα : 0 < α) {p : ℕ × ℕ} :
    p ∈ Newton.face A (vote a S) (g ∘ Prod.fst) α ↔
      ∃ i, p = ((S i).card, g i) ∧
        ∀ t, α * (S i).card + g i ≤ α * (S t).card + g t := by
  rw [Newton.face_iff, envelope hd A ha hl hα]
  constructor
  · rintro ⟨hp,h⟩
    obtain ⟨i,hi,hg⟩ := dominates (j := p.1) (r := p.2) hp
    have he : α * p.1 + p.2 ≤ α * (S i).card + g i := h i
    have he₁ : (S i).card = p.1 := by
      by_contra hn
      exact he.not_gt (add_lt_add_of_lt_of_le
        (mul_lt_mul_of_pos_left (Nat.cast_lt.mpr (lt_of_le_of_ne hi hn)) hα)
        (Nat.cast_le.mpr hg))
    have he₂ : g i = p.2 := by
      rw [he₁, add_le_add_iff_left, Nat.cast_le] at he
      exact le_antisymm hg he
    exact ⟨i, Prod.ext he₁.symm he₂.symm, by rw [he₁, he₂]; exact h⟩
  rintro ⟨i,rfl,h⟩
  exact ⟨present hd A i (ha i) (hl i), h⟩

def direction (A : ∀ i, (family L c K i).Atlas) (v : Fin K → ℝ) : ChartSpace A :=
  ∑ i, v i • innovations A (basis i)

omit hd [NeZero K] in
theorem basis_mem {V : Set (Data K)} (hv : V ∈ ae (source K)) (i : Fin K) : basis i ∈ V :=
  ae_iff_of_countable.mp (show ∀ᵐ y ∂source K, y ∈ V from hv) _ (supported i true)

omit hd in
theorem direction_eq (A : ∀ i, (family L c K i).Atlas) (v : Fin K → ℝ)
    (b : Index I K → ℝ) (d : Index I K → ℕ) (j r : ℕ) :
    entry A b d j r (direction A v) = observed (family L c K) b d j r basis v :=
  (observed_eq _ _ _ _ (basis_mem (admissible_ae A)) v).symm

omit hd in
theorem direction_zero (A : ∀ i, (family L c K i).Atlas) (v : Fin K → ℝ)
    {b : Index I K → ℝ} {d : Index I K → ℕ} (j r : ℕ) (h : Vanishes A b d j r) :
    entry A b d j r (direction A v) = 0 := by
  rw [direction_eq]
  exact atomic h (fun i => supported i true) v

theorem direction_value (A : ∀ i, (family L c K i).Atlas)
    (a : I → ℝ) (i : I) (v : Fin K → ℝ) :
    entry A (vote a S) (g ∘ Prod.fst) (S i).card (g i) (direction A v) =
      a i * (Fintype.card (Orientation K) * atom (L i) c (S i).card 0) * ∏ l ∈ S i, v l := by
  rw [direction_eq, isolated hd]

omit hd in
/-- Recovery at every signed pole from a single finite count vector,
including all subleading logarithmic coefficients. -/
theorem represents (A : ∀ i, (family L c K i).Atlas) (a : I → ℝ)
    (S : I → Finset (Fin K)) (g : I → ℕ) :
    Represents A (vote a S) (g ∘ Prod.fst) feature (direction A) := by
  have he (j r : ℕ) (v : Fin K → ℝ) :
      entry A (vote a S) (g ∘ Prod.fst) j r (direction A v) =
        ∑ i, term (L i) c (a i) (S i) (g i) j r v := by
    rw [direction_eq, evaluate _ _ _ _ _ _ _ (fun _ => rfl), counts_basis]
  constructor
  · intro j r
    change Continuous (fun v => entry A (vote a S) (g ∘ Prod.fst) j r (direction A v))
    simp only [he]
    refine continuous_finsetSum _ fun i _ => ?_
    unfold term
    split_ifs
    · unfold coefficient value
      fun_prop
    exact continuous_const
  refine ⟨{x | x.2.1 = true}, ae_support K, fun n x hx v j r => ?_⟩
  have hv : (fun k => ∑ l, v l * feature k (x l)) = counts x v := by
    funext k
    simp only [feature, counts, mul_ite, mul_zero]
  rw [hv, he, evaluate _ _ _ _ _ _ _ hx]

omit hd in
theorem score_law {Ω J : Type*} [MeasurableSpace Ω] [Finite J] {P : Measure Ω}
    [IsProbabilityMeasure P] {Xs : ℕ → Ω → Data K}
    {μ : Measure (ChartSpace A)} [IsProbabilityMeasure μ] (h : ChartLaw A Xs P μ)
    (hiid : IsIIDSample (source K) Xs P) (a : I → ℝ) (S : I → Finset (Fin K))
    (g : I → ℕ) (α w ϱ σ : J → ℝ) :
    let F := Newton.scores A (vote a S) (g ∘ Prod.fst) α w ϱ σ
    μ.map F = (normals K).map (F ∘ direction A) :=
  (represents A a S g).joint_law hiid h (joint_counts hiid) α w ϱ σ

end Family

end Rati.SLT.Signal.Directions

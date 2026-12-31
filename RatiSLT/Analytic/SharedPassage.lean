/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.Passage
import RatiSLT.Analytic.Readout
import RatiSLT.Phase.Condensation
import Rati.Learning.LabelRecovery

/-!
# When a shared observable emerges along a sample path

Condition on the data stream. Each reader can certify a proposed
Boolean label by drawing its challenger basin. If the label is false
it gives the default report with certainty. At any tolerance in (0,1)
the common overlap partition is exactly the two fibers or the trivial
partition, according to the smallest posterior log odds.

For arbitrary simultaneous sweeps a maximum of correlated Watanabe
corrections governs the first and permanent changes in the partition.
The readers can have different loss differentials, starting deficits
and temperatures. Those that are already decisively above threshold
throughout the experiment drop out of the maximum.
-/

noncomputable section
namespace Rati.SLT.Phase.Basin.Shared

open MeasureTheory ProbabilityTheory Filter Topology Real Set SingularLearningTheory Function
open Rati.Learning Rati.Condensation Rati.Condensation.CommonRecovery

variable {Θ R : Type} [Fintype R] [Nonempty R] {r : ℝ}

section Part

/-- At a true label a reader reports a posterior draw. A positive
report certifies the label without false positives. -/
def channel (f : Θ → Bool) (E : Bool → ℝ) : Channel Θ Bool ℝ :=
  ⟨fun x => if f x then posterior E else ProbDist.dirac false⟩

/-- The desired row overlap fixes the required log odds. -/
def tolerance (r : ℝ) := (1 + exp r)⁻¹

theorem tolerance_mem (r : ℝ) : tolerance r ∈ Ioo (0 : ℝ) 1 :=
  ⟨by unfold tolerance; positivity, inv_lt_one_of_one_lt₀ (by linarith [exp_pos r])⟩

theorem tolerance_log {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    tolerance (log ((1-t)/t)) = t := by
  rw [tolerance, exp_log (div_pos (sub_pos.mpr ht.2) ht.1)]
  have hp := ht.1
  field_simp
  ring

omit [Fintype R] [Nonempty R] in
private theorem overlap_exact (f : Θ → Bool) (E : R → Bool → ℝ) (i : R) (x y : Θ) :
    overlap (fun j => channel f (E j)) (tolerance r) i x y ↔
      f x = f y ∨ E i false - E i true < r := by
  have he : posterior (E i) false = tolerance (E i false - E i true) := by
    rw [posterior_eq_inv_sum, Fintype.sum_bool, tolerance, sub_self, exp_zero, add_comm]
  have ho : tolerance r < posterior (E i) false ↔ E i false - E i true < r := by
    rw [he, tolerance, tolerance, inv_lt_inv₀ (by positivity) (by positivity),
      add_lt_add_iff_left, exp_lt_exp]
  change tolerance r < 1 - tvDist
    (if f x then posterior (E i) else ProbDist.dirac false)
    (if f y then posterior (E i) else ProbDist.dirac false) ↔ _
  cases hx : f x <;> cases hy : f y <;>
    simp only [Bool.false_eq_true, ↓reduceIte, tvDist_self, sub_zero, (tolerance_mem r).2,
      Channel.tvDist_point, sub_sub_cancel, ho, Bool.true_eq_false, true_or, false_or]
  rw [tvDist_symm, Channel.tvDist_point, sub_sub_cancel, ho]

private theorem fibers (f : Θ → Bool) :
    Rati.Condensation.part (fun _ : R => f) Finset.univ = (fun x => {y | f x = f y}) := by
  funext x
  ext y
  exact ⟨constant_on_paths _ _ (fun _ _ => fun _ _ h => h),
    fun h => Relation.ReflTransGen.single ⟨Classical.arbitrary R, Finset.mem_univ _, h⟩⟩

/-- Exact conditional partition at every finite date. One reader
below threshold still joins all worlds. Equality counts as success. -/
theorem part (f : Θ → Bool) (E : R → Bool → ℝ) (r : ℝ) :
    partAt Finset.univ (fun i => channel f (E i)) (tolerance r) =
      if r ≤ Finset.univ.inf' Finset.univ_nonempty (fun i => E i false - E i true)
        then fun x => {y | f x = f y} else fun _ => univ := by
  split
  next h =>
    refine (of_views _ _ (fun _ : R => f) ?_).trans ?_
    · intro i hi x y
      have hh := h.trans (Finset.inf'_le _ hi)
      rw [overlap_exact, or_iff_left hh.not_gt]
    exact fibers f
  next h =>
    obtain ⟨i, hi, he⟩ := Finset.univ.exists_mem_eq_inf' Finset.univ_nonempty
      (fun i => E i false - E i true)
    rw [he] at h
    funext x
    exact Set.eq_univ_of_forall fun y => Relation.ReflTransGen.single
      ⟨i, hi, (view_eq _ _ x y).mpr (.rel _ _ ((overlap_exact f E i x y).mpr
        (.inr (not_le.mp h))))⟩

theorem part_iff (f : Θ → Bool) (hf : ∃ x y, f x ≠ f y) (E : R → Bool → ℝ) (r : ℝ) :
    partAt Finset.univ (fun i => channel f (E i)) (tolerance r) =
      (fun x => {y | f x = f y}) ↔
      r ≤ Finset.univ.inf' Finset.univ_nonempty (fun i => E i false - E i true) := by
  rw [part]
  obtain ⟨x, y, h⟩ := hf
  split
  · simp_all
  · next he =>
    exact ⟨fun hh => (h (show y ∈ {y | f x = f y} from
      (congrFun hh x) ▸ (mem_univ y))).elim, fun hx => (he hx).elim⟩

end Part

/-- Weakest log odds over the whole committee at each date. -/
def weakest (F : R → ℕ → ℝ) (n : ℕ) :=
  Finset.univ.inf' Finset.univ_nonempty fun i => F i n

theorem measurable_weakest : Measurable (weakest (R := R)) := by
  refine Measurable.of_eval fun n => Continuous.measurable ?_
  exact Continuous.finset_inf'_apply (f := fun i (F : R → ℕ → ℝ) => F i n)
    Finset.univ_nonempty fun i _ => (continuous_apply n).comp (continuous_apply i)

variable {S : Finset R} {H : R → ℕ} {F : R → ℕ → ℝ}

/-- At least one reader is in transition. Every other reader has
already crossed permanently. -/
structure Concurrent (S : Finset R) (F : R → ℕ → ℝ) (H : R → ℕ) (r : ℝ) : Prop where
  active : S.Nonempty
  changing : ∀ i ∈ S, Passage.Bracket r (F i) (H i)
  ready : ∀ i ∉ S, ∀ k, r < F i k


namespace Concurrent

variable (h : Concurrent S F H r)
include h

theorem past {k : ℕ} (hk : ∀ i ∈ S, Passage.permanent r (F i) ≤ k) :
    r < weakest F k := by
  obtain ⟨i, _, he⟩ := Finset.univ.exists_mem_eq_inf' Finset.univ_nonempty (fun i => F i k)
  unfold weakest
  rw [he]
  by_cases hi : i ∈ S
  · exact (h.changing i hi).after k (hk i hi)
  exact h.ready i hi k

theorem bracket : Passage.Bracket r (weakest F) (S.sup' h.active H) := by
  apply Passage.bracket
  · obtain ⟨i, hi⟩ := h.active
    exact (Finset.inf'_le (fun i => F i 0) (Finset.mem_univ i)).trans_lt
      ((h.changing i hi).before _ (h.changing i hi).pos)
  exact fun _ hk => h.past fun i hi =>
    (h.changing i hi).bounded.trans ((Finset.le_sup' _ hi).trans hk)

theorem lower (i : R) (hi : i ∈ S) :
    Passage.first r (F i) ≤ Passage.first r (weakest F) := by
  by_contra! h'
  exact ((h.changing i hi).before _ h').not_ge
    (h.bracket.reached.trans (Finset.inf'_le _ (Finset.mem_univ i)))

theorem upper :
    Passage.permanent r (weakest F) ≤ S.sup' h.active (fun i => Passage.permanent r (F i)) := by
  by_contra! h'
  refine h.bracket.previous.not_gt (h.past ?_)
  intro i hi
  have hh := Finset.le_sup' (fun i => Passage.permanent r (F i)) hi
  omega

/-- For any increasing affine time coordinate, a common displacement
error for the individual endpoints is inherited by the shared date.
The critical reader may itself depend on the stream. -/
theorem locate {z a ε : ℝ} (ha : 0 ≤ a) (g : R → ℝ)
    (hl : ∀ i ∈ S, |Passage.first r (F i) * a - z - g i| < ε)
    (hu : ∀ i ∈ S, |Passage.permanent r (F i) * a - z - g i| < ε)
    (t : Passage.Choice r) :
    |t.date (weakest F) * a - z - S.sup' h.active g| < ε := by
  have ht := t.between h.bracket
  rw [abs_lt]
  constructor
  · obtain ⟨i, hi, he⟩ := S.exists_mem_eq_sup' h.active g
    rw [he]
    have hm := mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr ((h.lower i hi).trans ht.1)) ha
    linarith only [hm, (abs_lt.mp (hl i hi)).1]
  · obtain ⟨i, hi, he⟩ := S.exists_mem_eq_sup' h.active (fun i => Passage.permanent r (F i))
    have hm := mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (ht.2.trans (h.upper.trans_eq he))) ha
    linarith only [hm, (abs_lt.mp (hu i hi)).2, Finset.le_sup' g hi]

end Concurrent

/-- Binary indicator used to count equality as recovery. -/
def above (r : ℝ) (f : ℕ → ℝ) (k : ℕ) : ℝ := if r ≤ f k then 1 else -1

lemma above_iff (f : ℕ → ℝ) (k : ℕ) : 0 < above r f k ↔ r ≤ f k := by
  by_cases h : r ≤ f k <;> norm_num [above, h]

lemma above_bracket {f : ℕ → ℝ} {N : ℕ} (h : Passage.Bracket r f N) :
    Passage.Bracket 0 (above r f) N := by
  refine Passage.bracket ?_ fun k hk => (above_iff _ _).mpr
    (h.after k (h.bounded.trans hk)).le
  simp [above, (h.before 0 h.pos).not_ge]

/-- Exact first date at which the recovered partition becomes permanent.
Equality at the overlap cutoff counts as recovery. -/
def stable (r : ℝ) : Passage.Choice r where
  date f := Passage.permanent 0 (above r f)
  measurable := by
    apply (Passage.measurable_permanent 0).comp
    exact Measurable.of_eval fun k => Measurable.ite
      (measurableSet_le measurable_const (measurable_pi_apply k)) measurable_const measurable_const
  between {f N} h := by
    have ha := above_bracket h
    constructor
    · by_contra! hh
      exact (h.before _ hh).not_ge ((above_iff _ _).mp (ha.after _ le_rfl))
    · by_contra! hh
      exact ha.previous.not_gt ((above_iff _ _).mpr (h.after _ (by omega)).le)

/-- Exact semantics of the two dates, also for a non-monotone path. -/
theorem dates (f : Θ → Bool) (hf : ∃ x y, f x ≠ f y)
    (E : R → ℕ → Bool → ℝ) (he : ∀ i k, F i k = E i k false - E i k true)
    {N : ℕ} (h : Passage.Bracket r (weakest F) N) :
    let recovers (k : ℕ) := partAt Finset.univ (fun i => channel f (E i k)) (tolerance r) =
      (fun x => {y | f x = f y})
    IsLeast {k | recovers k} ((Passage.arrival r).date (weakest F)) ∧
    IsLeast {k | ∀ j ≥ k, recovers j} ((stable r).date (weakest F)) := by
  intro recovers
  have hr (k) : recovers k ↔ r ≤ weakest F k := by
    simp only [recovers, part_iff f hf, weakest, he]
  have ha := above_bracket h
  refine ⟨⟨(hr _).mpr h.reached, fun k hk => le_of_not_gt fun h' =>
    (h.before k h').not_ge ((hr k).mp hk)⟩, ?_⟩
  refine ⟨fun j hj => (hr j).mpr ((above_iff _ _).mp (ha.after j hj)), ?_⟩
  intro k hk
  change Passage.permanent 0 (above r (weakest F)) ≤ k
  by_contra! hh
  exact ha.previous.not_gt ((above_iff _ _).mpr ((hr _).mp (hk _ (by omega))))


variable {X Ω I : Type*} [MeasurableSpace X] {q : Measure X} [IsProbabilityMeasure q]
  {D : I → Basin q} {Xs : ℕ → Ω → X} {b : R → ℕ × Ω → ℝ} {β : R → ℝ}

/-- The active readers undergo a sample-size transition. Other
readers have already accumulated a diverging advantage at n. -/
structure Readers (D : I → Basin q) (R : Type) where
  base : R → I
  target : R → I
  charge : R → ℕ → ℝ
  width : R → ℕ → ℕ
  selected : Finset R
  active : selected.Nonempty
  common : ∀ i, (D (base i)).reference =ᵐ[q] (D (target i)).reference
  sweep : ∀ i ∈ selected, (D (base i)).Sweep (D (target i)) (charge i) (width i)
  ready : ∀ i ∉ selected, Tendsto (fun n => n * charge i n) atTop atTop ∧
    Tendsto (fun n => -(D (base i)).deficit (D (target i)) (charge i n) n) atTop atTop

namespace Readers

variable (L : Readers D R)

def paths (Xs : ℕ → Ω → X) (b : R → ℕ × Ω → ℝ) (x : ℕ × Ω) (i : R) :=
  (D (L.base i)).sweepPath (D (L.target i)) (b i x) Xs (L.charge i) x

/-- The two competing energies seen by each reader. -/
def prices (Xs : ℕ → Ω → X) (b : R → ℕ × Ω → ℝ) (x : ℕ × Ω) (i : R) (k : ℕ)
    (y : Bool) :=
  if y then (D (L.target i)).energy (b i x) Xs (x.1 + k, x.2)
  else (D (L.base i)).energy (b i x) Xs (x.1 + k, x.2) + (x.1 + k : ℕ) * L.charge i x.1

omit [Fintype R] [Nonempty R] [IsProbabilityMeasure q] in
theorem paths_eq (Xs : ℕ → Ω → X) (b : R → ℕ × Ω → ℝ) (x : ℕ × Ω) (i : R) (k : ℕ) :
    L.paths Xs b x i k =
      L.prices Xs b x i k false - L.prices Xs b x i k true := by
  simp only [paths, sweepPath, streamOdds, prices, Bool.false_eq_true, ↓reduceIte]
  ring

/-- The scale a and center z put all active dates in the same
units. The speed ratios and offsets may be reader-specific. -/
structure Clock where
  a : ℕ → ℝ
  z : ℕ → ℝ
  v : R → ℝ
  w : R → ℝ
  pos : ∀ᶠ n in atTop, 0 < a n
  ratio : ∀ i ∈ L.selected, Tendsto (fun n => a n / L.charge i n) atTop (𝓝 (v i))
  center : ∀ i ∈ L.selected, Tendsto (fun n => a n / L.charge i n *
    (D (L.base i)).deficit (D (L.target i)) (L.charge i n) n - z n) atTop (𝓝 (w i))

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  (hiid : IsIIDSample q Xs P) (hp : ∀ i, 0 < β i)
  (hm : ∀ i n, AEMeasurable (fun ω => b i (n, ω)) P)
  (hb : ∀ i, Tendsto (b i) (inProbability P) (𝓝 (β i)))

include hiid hp hb

omit [Nonempty R] [Fintype R] in
theorem concurrent [Finite R] (r : ℝ) :
    ∀ᶠ x in inProbability P, Concurrent L.selected (L.paths Xs b x) (fun i => L.width i x.1) r := by
  have hv (i) : ∀ᶠ x in inProbability P, b i x ∈ Icc (β i / 2) (2 * β i) :=
    (hb i).eventually (Icc_mem_nhds (half_lt_self (hp i)) (by linarith [hp i]))
  have he (i : R) : ∀ᶠ x in inProbability P,
      (i ∈ L.selected → Passage.Bracket r (L.paths Xs b x i) (L.width i x.1)) ∧
      (i ∉ L.selected → ∀ k, r < L.paths Xs b x i k) := by
    by_cases hi : i ∈ L.selected
    · filter_upwards [(L.sweep i hi).passage hiid (L.common i) (half_pos (hp i))
        (show β i / 2 ≤ 2 * β i by linarith [hp i]) |r| one_pos, hv i] with x hh hx
      exact ⟨fun _ => (hh _ hx r ⟨neg_abs_le _, le_abs_self _⟩).1,
        fun h => (h hi).elim⟩
    obtain ⟨hd, hw⟩ := L.ready i hi
    have hh := (D (L.base i)).no_return (D (L.target i)) hiid (L.common i)
      (half_pos (hp i)) (mul_pos two_pos (hp i)) (H := fun _ => 0)
      (.of_forall fun _ => Nat.zero_le _) hd (by simpa using hw) r
    filter_upwards [hh, hv i] with x hh' hx
    exact ⟨fun h => (hi h).elim, fun _ k => hh' k (Nat.zero_le _) _ hx⟩
  filter_upwards [eventually_all.mpr he] with x hx
  exact ⟨L.active, fun i => (hx i).1, fun i => (hx i).2⟩

/-- With high probability these are genuinely the first date of
recovery and the first date of permanent recovery, measured from n.
They refer to the actual conditional common partition. -/
theorem recovery (f : Θ → Bool) (hf : ∃ x y, f x ≠ f y) (r : ℝ) :
    ∀ᶠ x in inProbability P,
      let recovers (k : ℕ) := partAt Finset.univ
        (fun i => channel f (L.prices Xs b x i k)) (tolerance r) = (fun x => {y | f x = f y})
      let F := weakest (L.paths Xs b x)
      IsLeast {k | recovers k} ((Passage.arrival r).date F) ∧
      IsLeast {k | ∀ j ≥ k, recovers j} ((stable r).date F) :=
  (L.concurrent hiid hp hb r).mono fun x hx =>
    dates f hf (L.prices Xs b x) (L.paths_eq Xs b x) hx.bracket

omit hiid hp hb

namespace Clock

variable {L} (c : L.Clock)

/-- Date in common units. Both the arrival and the permanent
recovery selector can be substituted for t. -/
def time (Xs : ℕ → Ω → X) (b : R → ℕ × Ω → ℝ) (t : Passage.Choice r) (x : ℕ × Ω) :=
  t.date (weakest (L.paths Xs b x)) * c.a x.1 - c.z x.1

omit [IsProbabilityMeasure q] [IsProbabilityMeasure P] in
theorem measurable_time (hiid : IsIIDSample q Xs P)
    (hm : ∀ i n, AEMeasurable (fun ω => b i (n, ω)) P) (t : Passage.Choice r) (n : ℕ) :
    AEMeasurable (fun ω => c.time Xs b t (n, ω)) P := by
  have hf : AEMeasurable (fun ω => L.paths Xs b (n, ω)) P :=
    AEMeasurable.of_eval fun i => Passage.measurable_sweepPath _ _ hiid (hm i) n
  have hg : Measurable (fun k : ℕ => k * c.a n - c.z n) := measurable_of_countable _
  exact hg.comp_aemeasurable (t.measurable.comp_aemeasurable
    (measurable_weakest.comp_aemeasurable hf))

variable [Fintype I] (A : ∀ i, (D i).Atlas) {μ : Measure (ChartSpace A)} [IsProbabilityMeasure μ]

def shift (β : R → ℝ) (r : ℝ) (i : R) (y : ChartSpace A) :=
  r + (A (L.target i)).terminal (β i) (y (L.target i)) -
    (A (L.base i)).terminal (β i) (y (L.base i))

def prediction (β : R → ℝ) (r : ℝ) (i : R) (y : ChartSpace A) :=
  c.w i + c.v i * shift (L := L) A β r i y

/-- The last reader is selected by the field on the same stream.
No independence assumption or tie convention is needed. -/
def limit (β : R → ℝ) (r : ℝ) (y : ChartSpace A) :=
  L.selected.sup' L.active fun i => c.prediction A β r i y

omit [IsProbabilityMeasure q] [Fintype R] [Nonempty R] [Fintype I] in
private theorem continuous_shift (hp : ∀ i, 0 < β i) (r : ℝ) (i : R) :
    Continuous (shift (L := L) A β r i) := by
  have hc (v : I) : Continuous (fun y : ChartSpace A => (A v).terminal (β i) (y v)) :=
    ((A v).terminal_continuous (hp i)).comp (continuous_apply v)
  exact (continuous_const.add (hc (L.target i))).sub (hc (L.base i))

omit [IsProbabilityMeasure q] [Fintype R] [Nonempty R] [Fintype I] in
theorem continuous_limit (hp : ∀ i, 0 < β i) (r : ℝ) :
    Continuous (c.limit A β r) :=
  Continuous.finset_sup'_apply (f := c.prediction A β r) L.active fun i _ =>
    continuous_const.add (continuous_const.mul (continuous_shift (L := L) A hp r i))

variable {A} (g : ChartLaw A Xs P μ)
include hiid hp hm hb g

omit [Fintype R] [Nonempty R] in
private theorem converted (t : Passage.Choice r) (i : R) (hi : i ∈ L.selected) :
    Tendsto (fun x => t.date (L.paths Xs b x i) * c.a x.1 - c.z x.1 -
      c.prediction A β r i (fields A Xs x.1 x.2)) (inProbability P) (𝓝 0) := by
  let φ := shift (L := L) A β r i
  let Y (x : ℕ × Ω) := φ (fields A Xs x.1 x.2)
  have ht : Tight P Y := Tight.of_law (Z := φ)
    (g.limit.continuous_comp (g := φ) (continuous_shift (L := L) A hp r i))
  have he := Passage.field_error (L.sweep i hi) hiid (L.common i) (hp i) (hm i) (hb i)
    t (A (L.base i)) (A (L.target i))
  have hv : Tendsto (fun x => c.a x.1 / L.charge i x.1) (inProbability P) (𝓝 (c.v i)) :=
    (c.ratio i hi).comp horizon
  have h₁ := hv.mul he
  have h₂ := ht.mul_vanishing (show Tendsto
    (fun x => c.a x.1 / L.charge i x.1 - c.v i) (inProbability P) (𝓝 0) by
      simpa using hv.sub_const (c.v i))
  have h₃ := ((c.center i hi).comp (horizon (P := P))).sub_const (c.w i)
  have h := (h₁.add h₂).add h₃
  simp only [mul_zero, sub_self, add_zero] at h
  refine h.congr' ?_
  filter_upwards [horizon.eventually (L.sweep i hi).positive] with x hx
  simp only [comp_apply, Passage.location, prediction, Y, φ, shift, fields, paths]
  field_simp
  ring

theorem track (t : Passage.Choice r) :
    Tendsto (fun x => c.time Xs b t x - c.limit A β r (fields A Xs x.1 x.2))
      (inProbability P) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have he (u : Passage.Choice r) : ∀ᶠ x in inProbability P, ∀ i ∈ L.selected,
      |u.date (L.paths Xs b x i) * c.a x.1 - c.z x.1 -
        c.prediction A β r i (fields A Xs x.1 x.2)| < ε := by
    simp_rw [eventually_all]
    intro i hi
    simpa only [Real.dist_eq, sub_zero] using
      Metric.tendsto_nhds.mp (c.converted hiid hp hm hb g u i hi) ε hε
  filter_upwards [L.concurrent hiid hp hb r, horizon.eventually c.pos,
    he (Passage.arrival r), he (Passage.settlement r)] with x h hx hl hu
  rw [Real.dist_eq, sub_zero]
  exact h.locate hx.le _ hl hu t

/-- A joint limit at arbitrary finitely many tolerances. In particular
the exact first and permanent changes, at the same tolerance, have
a diagonal limiting law. -/
theorem law {J : Type*} [Finite J] {r : J → ℝ} (t : ∀ j, Passage.Choice (r j)) :
    TendstoInDistribution (fun n ω j => c.time Xs b (t j) (n, ω)) atTop
      (fun y j => c.limit A β (r j) y) (fun _ => P) μ := by
  let := Fintype.ofFinite J
  have hc : Continuous (fun y j => c.limit A β (r j) y) :=
    continuous_pi fun j => c.continuous_limit A hp _
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ (g.limit.continuous_comp hc) ?_
    (fun n => AEMeasurable.of_eval fun j => c.measurable_time hiid hm (t j) n)
  exact (tendsto_inProbability_iff (f := fun x j =>
    c.time Xs b (t j) x - c.limit A β (r j) (fields A Xs x.1 x.2)) (a := 0)).mp
    (tendsto_pi_nhds.mpr fun j => c.track hiid hp hm hb g (t j))

end Clock


include hiid in
/-- On almost every stream, at every sufficiently late starting date,
the shared learnable part of the *entire continuation* is exactly the
label. Every positive choice of starting temperatures works. -/
theorem learnable (f : Θ → Bool) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ∀ b : R → ℕ × Ω → ℝ, (∀ i, 0 < b i (n, ω)) →
      learnablePart Finset.univ (fun i k => channel f (L.prices Xs b (n, ω) i k)) =
        (fun x => {y | f x = f y}) := by
  have hd (i : R) : ∀ᶠ n in atTop, 0 < L.charge i n := by
    by_cases hi : i ∈ L.selected
    · exact (L.sweep i hi).positive
    filter_upwards [(L.ready i hi).1.eventually_gt_atTop 0] with n hn
    exact pos_of_mul_pos_right hn (Nat.cast_nonneg _)
  filter_upwards [ae_all_iff.mpr fun i =>
    (D (L.base i)).stream_diverges (D (L.target i)) hiid (L.common i)] with ω hw
  filter_upwards [eventually_all.mpr hd] with n hn b hb
  refine (of_views _ _ (fun _ : R => f) ?_).trans (fibers f)
  intro i _ x y
  let E := L.prices Xs b (n, ω) i
  have ht : Tendsto (fun k => E k false - E k true) atTop atTop := by
    have hh := hw i _ (hb i) _ (hn i)
    refine (hh.comp (tendsto_add_atTop_nat n)).congr fun k => ?_
    rw [← L.paths_eq]
    simp only [paths, sweepPath, comp_apply, Nat.add_comm]
  have hv : Tendsto (fun k => 1 - posterior (E k) false) atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1:ℝ))).sub
      (posterior_tendsto_zero (F := E) ht)
  change (¬ Tendsto (fun k => tvDist
    (if f x then posterior (E k) else ProbDist.dirac false)
    (if f y then posterior (E k) else ProbDist.dirac false)) atTop (𝓝 1)) ↔ _
  have h₀ : ¬ Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 1) :=
    fun h => zero_ne_one (tendsto_nhds_unique tendsto_const_nhds h)
  cases hx : f x <;> cases hy : f y <;>
    simp only [Bool.false_eq_true, ↓reduceIte, tvDist_self, Channel.tvDist_point, hv, h₀,
      Bool.true_eq_false, not_true_eq_false, not_false_eq_true]
  simp only [tvDist_symm _ (ProbDist.dirac false), Channel.tvDist_point, hv, not_true_eq_false]


section Design

/-- A smaller profile means more evidence is needed. The log
coefficient is minus the RLCT disadvantage of the target. -/
def difficulty (B C : Basin q) : Profile :=
  ⟨0, B.lam - C.lam, (B.m:ℝ) - C.m⟩

omit [IsProbabilityMeasure q] in
theorem difficulty_score (B C : Basin q) (n : ℕ) :
    (difficulty B C).score n = B.penalty n - C.penalty n := by
  unfold difficulty Profile.score penalty
  dsimp
  ring

/-- Small even relative to any nonzero multiplicity gap. -/
def cushion (n : ℕ) := √(log (log n))

theorem cushion_top : Tendsto cushion atTop atTop :=
  tendsto_sqrt_atTop.comp (tendsto_log_atTop.comp Profile.log_top)

private theorem room {p u : Profile} (h : p.Ahead u) :
    Tendsto (fun n => u.score n - p.score n - cushion n) atTop atTop ∧
    Tendsto (fun n => cushion n / (u.score n - p.score n)) atTop (𝓝 0) := by
  have he : ∃ a > (0:ℝ), ({p with logLogCoeff := p.logLogCoeff - a} : Profile).Ahead u := by
    rcases h with h | ⟨hl, h | ⟨hk, h⟩⟩
    · exact ⟨1, one_pos, .inl h⟩
    · exact ⟨1, one_pos, .inr ⟨hl, .inl h⟩⟩
    refine ⟨_, half_pos (sub_pos.mpr h), .inr ⟨hl, .inr ⟨hk, ?_⟩⟩⟩
    dsimp
    linarith
  obtain ⟨a, ha, h'⟩ := he
  have ht : Tendsto (fun n => (u.score n - p.score n) / cushion n) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ (cushion_top.const_mul_atTop ha)
    filter_upwards [h'.gap.eventually_gt_atTop 0, cushion_top.eventually_gt_atTop 0,
      (tendsto_log_atTop.comp Profile.log_top).eventually_gt_atTop 0] with n hn hp hl
    change 0 < log (log n) at hl
    rw [le_div_iff₀ hp, mul_assoc, ← sq, cushion, sq_sqrt hl.le]
    simp only [Profile.score] at hn ⊢
    linarith
  have ht' : Tendsto (fun n => cushion n / (u.score n - p.score n)) atTop (𝓝 0) :=
    ht.inv_tendsto_atTop.congr fun n => inv_div _ _
  refine ⟨Profile.gap_of_linear h.gap ?_ one_pos, ht'⟩
  have hw := (tendsto_const_nhds (x := (1:ℝ))).sub ht'
  rw [sub_zero] at hw
  refine hw.congr' ?_
  filter_upwards [h.gap.eventually_gt_atTop 0] with n hn
  rw [sub_div, div_self hn.ne']

omit [IsProbabilityMeasure q] [Fintype R] in
/-- A common choice of the clock and drift across the family.
Exactly the readers with the largest penalty difference participate in
the limiting maximum, including all ties of both coefficients. -/
theorem design [Finite R] (D : I → Basin q) (i j : R → I)
    (hr : ∀ k, (D (i k)).reference =ᵐ[q] (D (j k)).reference)
    (hc : ∃ k, (D (i k)).lam < (D (j k)).lam ∨
      (D (i k)).lam = (D (j k)).lam ∧ (D (j k)).m < (D (i k)).m) :
    ∃ L : Readers D R, L.base = i ∧ L.target = j ∧
      (∀ k, k ∈ L.selected ↔ Phase.Optimal (fun t => difficulty (D (i t)) (D (j t))) k) ∧
      ∃ c : L.Clock, c.z = cushion ∧ ∀ k, L.charge k = c.a ∧ c.v k = 1 ∧ c.w k = 0 := by
  classical
  let := Fintype.ofFinite R
  let p k := difficulty (D (i k)) (D (j k))
  obtain ⟨a, ha⟩ := exists_optimal p
  let S := Finset.univ.filter fun k => p k = p a
  have hS (k : R) : k ∈ S ↔ p k = p a := by simp [S]
  let B := D (i a)
  let C := D (j a)
  let o : Profile := ⟨0, 0, 0⟩
  have ho : (p a).Ahead o := by
    obtain ⟨k, hk⟩ := hc
    have hg := (Sweep.advantage _ _).mpr hk
    have he : (p k).Ahead o := by
      apply (Profile.gap_iff _ _).mp
      exact hg.congr fun n => by
        simp only [p, difficulty_score]
        simp [o, Profile.score]
    rcases ha.eq_or_ahead k with h | h
    · rwa [h]
    apply (Profile.gap_iff _ _).mp
    exact (h.gap.atTop_add_atTop he.gap).congr fun n => by ring
  have hw := (room ho).2
  have hh : ∀ n, o.score n - (p a).score n = C.penalty n - B.penalty n := by
    intro n
    simp only [p, difficulty_score]
    simp [o, Profile.score, B, C]
  simp_rw [hh] at hw
  have hs := Sweep.design B C ((Sweep.advantage B C).mp (ho.gap.congr hh)) cushion_top hw
  let d := Sweep.rate B C cushion
  let H := Sweep.length B C cushion
  have hd : ∀ᶠ n in atTop, B.deficit C (d n) n = cushion n := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    unfold d
    rw [deficit, Sweep.rate, mul_div_cancel₀ _ (by positivity :
      (n:ℝ) ≠ 0), sub_sub_cancel]
  have eq (k : R) (n : ℕ) :
      (D (i k)).deficit (D (j k)) (d n) n =
        B.deficit C (d n) n - ((p k).score n - (p a).score n) := by
    simp only [p, difficulty_score, B, C, deficit]
    ring
  have ha' (k) (hk : k ∈ S) : (D (i k)).Sweep (D (j k)) d H := by
    have he (n) : (D (i k)).deficit (D (j k)) (d n) n = B.deficit C (d n) n := by
      rw [eq, (hS k).mp hk, sub_self, sub_zero]
    refine ⟨hs.short, hs.fine, ?_, ?_⟩
    · simp_rw [he]; exact hs.early
    · simp_rw [he]; exact hs.late
  have hs' (k) (hk : k ∉ S) : Tendsto (fun n => -(D (i k)).deficit
      (D (j k)) (d n) n) atTop atTop := by
    have he := (ha.eq_or_ahead k).resolve_left (fun h => hk ((hS k).mpr h.symm))
    refine (room he).1.congr' ?_
    filter_upwards [hd] with n hn
    rw [eq, hn]
    ring
  let L : Readers D R := ⟨i, j, fun _ => d, fun _ => H, S, ⟨a, (hS a).mpr rfl⟩,
    hr, ha', fun k hk => ⟨hs.drift, hs' k hk⟩⟩
  refine ⟨L, rfl, rfl, fun k => ?_, ?_⟩
  · change k ∈ S ↔ Phase.Optimal p k
    rw [hS]
    exact ⟨fun he l => by rw [he]; exact ha l, fun hk => hk.eq_of_optimal ha⟩
  have hc' (k : R) (hk : k ∈ L.selected) :
      Tendsto (fun n => d n / L.charge k n *
        (D (L.base k)).deficit (D (L.target k)) (L.charge k n) n - cushion n)
        atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hd, hs.positive] with n hn hp
    change 0 = d n / d n * (D (i k)).deficit (D (j k)) (d n) n - cushion n
    rw [div_self hp.ne', one_mul, eq, (hS k).mp hk, hn, sub_self, sub_zero, sub_self]
  refine ⟨⟨d, cushion, fun _ => 1, fun _ => 0, hs.positive, ?_, hc'⟩,
    rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩
  intro k _
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hs.positive] with n hn
  exact (div_self hn.ne').symm

end Design

end Readers

end Rati.SLT.Phase.Basin.Shared

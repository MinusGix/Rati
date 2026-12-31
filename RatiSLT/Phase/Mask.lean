/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Phase.MarkedPanels
import RatiSLT.Phase.PanelWidths

/-!
# Splitting a report into a mark and a background value

Separate every novel symbol from the ordinary observation and complete
the missing background values with fresh baseline draws. This loses no
information. The resulting pair can be compared on the same space to
an experiment with independent mark and background panels.
-/

noncomputable section
namespace Rati.SLT.Phase.Panel.Mask

open Filter Topology MeasureTheory Real Set Function Rati.Learning Marks

variable {Ω Y Z I : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [Fintype Y] [Fintype Z] {p q : ProbDist Y ℝ} {m : ℕ}

/-- Position-preserving record of all marks. A missing mark means
an ordinary report. -/
def record (p q : ProbDist Y ℝ) : ProbDist (Option Y) ℝ where
  prob j := j.elim (1 - total (rare p q)) (rare p q)
  nonneg j := by
    cases j with
    | none => exact sub_nonneg.mpr (rare_le_one _ _)
    | some y => exact rare_nonneg p q y
  sum_eq_one := by rw [Fintype.sum_option]; exact sub_add_cancel _ _

/-- Replace novel reports with the baseline distribution. -/
def clear (p q : ProbDist Y ℝ) : ProbDist Y ℝ where
  prob y := ordinary p q y + total (rare p q) * p y
  nonneg y := add_nonneg (ite_nonneg le_rfl (q.nonneg y))
    (mul_nonneg (Finset.sum_nonneg fun i _ => rare_nonneg p q i) (p.nonneg _))
  sum_eq_one := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, p.sum_eq_one, mul_one, total,
      add_comm, ← Finset.sum_add_distrib]
    change (∑ y, (rare p q + ordinary p q) y) = 1
    rw [split, q.sum_eq_one]

@[simp] theorem clear_zero {y : Y} (h : p y = 0) : clear p q y = 0 := by
  simp [clear, ordinary, h]

theorem clear_diff (p q r : ProbDist Y ℝ) (he : rare p q = rare p r) :
    (clear p q).prob - (clear p r).prob = q.prob - r.prob := by
  have hh := split p q
  rw [he] at hh
  ext y
  simp only [clear, Pi.sub_apply, he, add_sub_add_right_eq_sub]
  have ha := congrFun hh y
  have hb := congrFun (split p r) y
  rw [← ha, ← hb, Pi.add_apply, Pi.add_apply, add_sub_add_left_eq_sub]

variable [DecidableEq Y]

def encode (p : ProbDist Y ℝ) : Channel Y (Option Y × Y) ℝ :=
  ⟨fun y => if p y = 0 then (ProbDist.dirac (some y)).prod p
    else ProbDist.dirac (none, y)⟩

def decode : Channel (Option Y × Y) Y ℝ :=
  Channel.ofDet fun z => z.1.getD z.2

@[simp] theorem encode_none (p q : ProbDist Y ℝ) (y : Y) :
    q.bind (encode p).kernel (none, y) = ordinary p q y := by
  rw [ProbDist.bind_apply, Finset.sum_eq_single y]
  · by_cases hy : p y = 0 <;> simp [ordinary, encode, hy]
  · intro z _ hz
    by_cases h : p z = 0 <;> simp [encode, Ne.symm hz, h]
  simp

@[simp] theorem encode_some (p q : ProbDist Y ℝ) (z y : Y) :
    q.bind (encode p).kernel (some z, y) = rare p q z * p y := by
  rw [ProbDist.bind_apply, Finset.sum_eq_single z]
  · by_cases hz : p z = 0 <;> simp [rare, encode, hz]
  · intro x _ hx
    by_cases h : p x = 0 <;> simp [encode, Ne.symm hx, h]
  simp

theorem exact_decoding (p q : ProbDist Y ℝ) :
    (q.bind (encode p).kernel).bind decode.kernel = q := by
  ext y
  rw [ProbDist.bind_apply, Fintype.sum_prod_type, Fintype.sum_option]
  simp only [encode_none, encode_some, decode, Channel.ofDet_apply,
    Option.getD_none, Option.getD_some, mul_ite, mul_one, mul_zero]
  simpa [← Finset.mul_sum, ProbDist.sum_eq_one, add_comm, Pi.add_apply] using
    congrFun (split p q) y

/-- Use the same stochastic channel independently at each position. -/
def parallel (K : Channel Y Z ℝ) (m : ℕ) : Channel (Fin m → Y) (Fin m → Z) ℝ :=
  ⟨fun w => ProbDist.pi fun i => K (w i)⟩

omit [DecidableEq Y] in
theorem parallel_bind (q : ProbDist Y ℝ) (K : Channel Y Z ℝ) (m : ℕ) :
    (q.iid m).bind (parallel K m).kernel = (q.bind K.kernel).iid m := by
  ext w
  simp only [ProbDist.bind_apply, ProbDist.iid_apply, parallel, ProbDist.pi_apply,
    ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i y => q y * K y (w i))).symm

def transform (D : Source P Y) (K : Channel Y Z ℝ) : Source P Z where
  row ω := (D.row ω).bind K.kernel
  measurable z := Finset.aemeasurable_fun_sum _ (fun i _ =>
    (D.measurable i).mul_const (K i z))

omit [DecidableEq Y] in
theorem transform_average (D : Source P Y) (K : Channel Y Z ℝ) :
    (transform D K).average = D.average.bind K.kernel := by
  ext z
  exact (D.average_expect (fun i => K i z)).symm

omit [DecidableEq Y] in
theorem product_average (D : Source P Y) (K : Channel Y Z ℝ) (m : ℕ) :
    (D.replicate m).average.bind (parallel K m).kernel = ((transform D K).replicate m).average := by
  rw [← transform_average]
  ext w
  exact integral_congr_ae (.of_forall fun ω => congrArg (fun q => q w)
    (parallel_bind (D.row ω) K m))

theorem recover (D : Source P Y) (p : ProbDist Y ℝ) (m : ℕ) :
    ((transform D (encode p)).replicate m).average.bind (parallel decode m).kernel =
      (D.replicate m).average := by
  rw [product_average]
  ext w
  change ∫ ω, (((D.row ω).bind (encode p).kernel).bind decode.kernel).iid m w ∂P = _
  simp_rw [exact_decoding]
  rfl

theorem tv_encode {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'} [IsProbabilityMeasure Q]
    (D : Source P Y) (E : Source Q Y) (p : ProbDist Y ℝ) (m : ℕ) :
    tvDist ((transform D (encode p)).replicate m).average
      ((transform E (encode p)).replicate m).average =
        tvDist (D.replicate m).average (E.replicate m).average := by
  refine le_antisymm ?_ ?_
  · rw [← product_average, ← product_average]
    exact tvDist_bind_le ..
  have he := tvDist_bind_le ((transform D (encode p)).replicate m).average
    ((transform E (encode p)).replicate m).average (parallel decode m)
  rwa [recover, recover] at he

section Independent

def marks (D : Source P Y) (p : ProbDist Y ℝ) : Source P (Option Y) where
  row ω := record p (D.row ω)
  measurable j := by
    have he (y) : AEMeasurable (fun ω => rare p (D.row ω) y) P := by
      by_cases hy : p y = 0
      · simpa only [rare, hy, ite_true] using D.measurable y
      simp only [rare, hy, ite_false]
      exact aemeasurable_const
    cases j with
    | none => exact aemeasurable_const.sub (Finset.aemeasurable_fun_sum _ (fun i _ => he i))
    | some y => exact he y

/-- An independent ordinary draw whether or not the position contains a mark. -/
def complete (D : Source P Y) (p r : ProbDist Y ℝ) : Source P (Option Y × Y) where
  row ω := ((marks D p).row ω).prod r
  measurable z := ((marks D p).measurable z.1).mul_const (r z.2)

def positions (m : ℕ) (Y : Type*) :=
  Equiv.arrowProdEquivProdArrow (Fin m) (fun _ => Option Y) (fun _ => Y)

omit [DecidableEq Y] in
theorem independent (D : Source P Y) (p r : ProbDist Y ℝ)
    (w : Fin m → Option Y × Y) :
    ((complete D p r).replicate m).average w =
      (((marks D p).replicate m).average.prod (r.iid m)) (positions m Y w) := by
  simp only [Source.average, Source.replicate, complete, ProbDist.iid_apply, ProbDist.prod_apply,
    Finset.prod_mul_distrib, integral_mul_const]
  rfl

omit [DecidableEq Y] in
theorem tv_prod {X : Type*} [Fintype X] (a : ProbDist X ℝ) (p q : ProbDist Y ℝ) :
    tvDist (a.prod p) (a.prod q) = tvDist p q := by
  have he (w : X) (y : Y) :
      |a.prod p (w, y) - a.prod q (w, y)| = a w * |p y - q y| := by
    rw [ProbDist.prod_apply, ProbDist.prod_apply, ← mul_sub, abs_mul, abs_of_nonneg (a.nonneg w)]
  rw [tvDist, tvDist, Fintype.sum_prod_type]
  simp only [he, ← Finset.mul_sum, ← Finset.sum_mul, a.sum_eq_one, one_mul]

omit [DecidableEq Y] in
theorem ancillary {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'} [IsProbabilityMeasure Q]
    (D : Source P Y) (E : Source Q Y) (p r t : ProbDist Y ℝ) (m : ℕ)
    (he : ((marks D p).replicate m).average = ((marks E p).replicate m).average) :
    tvDist ((complete D p r).replicate m).average ((complete E p t).replicate m).average =
      tvDist (r.iid m) (t.iid m) := by
  rw [← tv_prod ((marks E p).replicate m).average (r.iid m) (t.iid m), tvDist, tvDist,
    ← (positions m Y).sum_comp (fun w =>
      |((marks E p).replicate m).average.prod (r.iid m) w -
        ((marks E p).replicate m).average.prod (t.iid m) w|)]
  simp only [independent, he]

omit [DecidableEq Y] in
theorem same_law {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'} [IsProbabilityMeasure Q]
    (D : Source P Y) (E : Source Q Y) (p : ProbDist Y ℝ)
    (he : P.map (fun ω => rare p (D.row ω)) = Q.map (fun ω => rare p (E.row ω))) (m : ℕ) :
    ((marks D p).replicate m).average = ((marks E p).replicate m).average := by
  ext w
  let F (u : Y → ℝ) := ∏ i, (w i).elim (1 - total u) u
  have hc : Continuous F := by
    apply continuous_finsetProd
    intro i _
    cases w i with
    | none => exact continuous_const.sub continuous_total
    | some y => exact continuous_apply y
  have ha : AEMeasurable (fun ω => rare p (D.row ω)) P :=
    AEMeasurable.of_eval fun y => (marks D p).measurable (some y)
  have hb : AEMeasurable (fun ω => rare p (E.row ω)) Q :=
    AEMeasurable.of_eval fun y => (marks E p).measurable (some y)
  change ∫ ω, F (rare p (D.row ω)) ∂P = ∫ ω, F (rare p (E.row ω)) ∂Q
  rw [← integral_map ha hc.aestronglyMeasurable, ← integral_map hb hc.aestronglyMeasurable, he]

end Independent

/-! ## Garblings for arbitrary families of hypotheses -/

variable {S : I → Type*} [∀ i, MeasurableSpace (S i)]
  {M : ∀ i, Measure (S i)} [∀ i, IsProbabilityMeasure (M i)]

def splitPanel (D : ∀ i, Source (M i) Y) (p : ProbDist Y ℝ) (m : ℕ) :=
  family (fun i => transform (D i) (encode p)) m

def factor (D : ∀ i, Source (M i) Y) (p : ProbDist Y ℝ) (r : I → ProbDist Y ℝ) (m : ℕ) :=
  family (fun i => complete (D i) p (r i)) m

def productPanel (D : ∀ i, Source (M i) Y) (p : ProbDist Y ℝ) (r : I → ProbDist Y ℝ) (m : ℕ) :=
  (family (fun i => marks (D i) p) m).prod ((⟨r⟩ : Channel I Y ℝ).iid m)

theorem split_equiv (D : ∀ i, Source (M i) Y) (p : ProbDist Y ℝ) (m : ℕ) :
    (family D m).BlackwellDominates (splitPanel D p m) ∧
      (splitPanel D p m).BlackwellDominates (family D m) := by
  constructor
  · refine ⟨parallel (encode p) m, ?_⟩
    ext i w
    exact congrArg (fun q => q w) (product_average (D i) (encode p) m)
  refine ⟨parallel decode m, ?_⟩
  ext i w
  exact congrArg (fun q => q w) (recover (D i) p m)

omit [DecidableEq Y] in
theorem reindex {W : Type*} [Fintype W] {K : Channel I W ℝ} {L : Channel I Z ℝ}
    (e : W ≃ Z) (he : ∀ i w, K i w = L i (e w)) : K.BlackwellDominates L := by
  classical
  refine ⟨Channel.ofDet e, ?_⟩
  ext i z
  rw [Channel.comp_apply, ← e.symm.sum_comp]
  simp [Channel.ofDet_apply, he, mul_ite]

omit [DecidableEq Y] in
theorem factor_equiv (D : ∀ i, Source (M i) Y) (p : ProbDist Y ℝ)
    (r : I → ProbDist Y ℝ) (m : ℕ) :
    (factor D p r m).BlackwellDominates (productPanel D p r m) ∧
      (productPanel D p r m).BlackwellDominates (factor D p r m) := by
  refine ⟨reindex (positions m Y) (fun i w => independent (D i) p (r i) w),
    reindex (positions m Y).symm (fun i w => ?_)⟩
  have he := independent (D i) p (r i) ((positions m Y).symm w)
  rw [Equiv.apply_symm_apply] at he
  exact he.symm

omit [DecidableEq Y] in
/-- A factor common to every state can be discarded and privately
resampled. -/
theorem discard {K : Channel I Y ℝ} {L : Channel I Z ℝ} (a : ProbDist Y ℝ)
    (h : ∀ i, K i = a) : (K.prod L).BlackwellDominates L ∧ L.BlackwellDominates (K.prod L) := by
  classical
  constructor
  · refine ⟨Channel.ofDet Prod.snd, ?_⟩
    ext i z
    simp [Channel.comp_apply, Fintype.sum_prod_type, Channel.ofDet_apply, mul_ite,
      ← Finset.sum_mul, ProbDist.sum_eq_one]
  refine ⟨⟨fun z => a.prod (ProbDist.dirac z)⟩, ?_⟩
  ext i w
  simp [Channel.comp_apply, h, mul_comm]

omit [DecidableEq Y] in
theorem common [Nonempty I] (D : ∀ i, Source (M i) Y) (p : ProbDist Y ℝ)
    (r : I → ProbDist Y ℝ) (m : ℕ) (h : ∀ i j, ((marks (D i) p).replicate m).average =
      ((marks (D j) p).replicate m).average) :
    let K := (⟨r⟩ : Channel I Y ℝ).iid m
    (productPanel D p r m).BlackwellDominates K ∧ K.BlackwellDominates (productPanel D p r m) :=
  discard _ (fun i => h i (Classical.arbitrary I))

end Rati.SLT.Phase.Panel.Mask
